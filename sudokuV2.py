# Juego de Sudoku con interfaz gráfica hecha con tkinter.
# El jugador puede elegir nivel, usar cronómetro o timer,
# guardar/cargar partidas, deshacer/rehacer jugadas y ver un ranking de mejores tiempos.
# Incluye sistema de cuentas con autenticación por código de ingreso enviado al correo.

import tkinter as tk
from tkinter import messagebox
from collections import deque
import json
import pickle
from datetime import datetime
import random
import subprocess
import os
from fpdf import FPDF
import hashlib
import smtplib
import re
import sys
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart

# Cambiar el directorio de trabajo al directorio donde está el script,
# para que todos los archivos JSON/PKL/PDF se lean y escriban en ese lugar.
os.chdir(os.path.dirname(os.path.abspath(__file__)))


# CLASES: Partida, NodoABB, ABB 

class Partida:
    #Representa una partida completada, con jugador, tiempo, fecha y dificultad.

    def __init__(self, jugador, tiempo, fecha_hora, dificultad):
        self.jugador   = jugador
        self.tiempo    = tiempo       # entero: segundos jugados
        self.fecha_hora = fecha_hora  # str "YYYYMMDDTHHmmss"
        self.dificultad = dificultad

    def get_partida(self):
       #Retorna una cadena formateada: 'jugador | H:MM:SS | DD-MM-YYYY HH:MM:SS'.
        h = self.tiempo // 3600
        m = (self.tiempo % 3600) // 60
        s = self.tiempo % 60
        try:
            dt = datetime.strptime(self.fecha_hora, "%Y%m%dT%H%M%S")
            fecha_str = dt.strftime("%d-%m-%Y %H:%M:%S")
        except Exception:
            fecha_str = self.fecha_hora
        return f"{self.jugador} | {h}:{m:02d}:{s:02d} | {fecha_str}"


class NodoABB:
    #Nodo del árbol binario de búsqueda; almacena una Partida y punteros a hijos.

    def __init__(self, partida):
        self.partida    = partida   # objeto Partida
        self.izquierdo  = None
        self.derecho    = None


class ABB:
    #Árbol Binario de Búsqueda ordenado por tiempo de partida (menor = izquierda).

    def __init__(self):
        self.raiz = None

    def insertar_nodo(self, partida):
        #Inserta un objeto Partida en el árbol (recursivo). Ordena por tiempo.
        def _insertar(nodo, partida):
            if nodo is None:
                return NodoABB(partida)
            if partida.tiempo < nodo.partida.tiempo:
                nodo.izquierdo = _insertar(nodo.izquierdo, partida)
            else:
                nodo.derecho = _insertar(nodo.derecho, partida)
            return nodo
        self.raiz = _insertar(self.raiz, partida)

    def recorrer_arbol(self):
        #Recorrido en-orden (recursivo). Retorna lista de strings via get_partida().
        resultado = []
        def _recorrer(nodo):
            if nodo is None:
                return
            _recorrer(nodo.izquierdo)
            resultado.append(nodo.partida.get_partida())
            _recorrer(nodo.derecho)
        _recorrer(self.raiz)
        return resultado

    def obtener_partidas_ordenadas(self):
        #Recorrido en-orden (recursivo). Retorna lista de objetos Partida.
        resultado = []
        def _recorrer(nodo):
            if nodo is None:
                return
            _recorrer(nodo.izquierdo)
            resultado.append(nodo.partida)
            _recorrer(nodo.derecho)
        _recorrer(self.raiz)
        return resultado


# VARIABLES GLOBALES

tablero_actual = [[0 for _ in range(9)] for _ in range(9)]
casillas_fijas = [[False for _ in range(9)] for _ in range(9)]
pila_deshacer = deque()
pila_rehacer = deque()
elemento_seleccionado = None
tiempo_segundos = 0
timer_corriendo = False
fecha_inicio_partida = ""
juego_iniciado = False
juego_cargado = False
duracion_timer_inicial = 0
ventana_juego = None
lbl_horas = None
lbl_minutos = None
lbl_segundos = None
lbl_nivel = None
lbl_crono_titulo = None
frame_cronometro = None
frame_nivel_row = None
btn_iniciar = None
btn_iniciar_lbl = None
botones_tablero = [[None for _ in range(9)] for _ in range(9)]
botones_elementos = []
labels_elementos = []
lista_elementos_actuales = []
configuracion = {"nivel": "Fácil", "reloj": "Cronómetro", "top_x": 3, "elementos": "Números",
                 "elementos_personalizados": ["!", "@", "#", "$", "%", "&", "*", "+", "?"],
                 "timer_horas": 0, "timer_minutos": 0, "timer_segundos": 0,
                 "timer_facil_horas": 0, "timer_facil_minutos": 30, "timer_facil_segundos": 0,
                 "timer_intermedio_horas": 0, "timer_intermedio_minutos": 25, "timer_intermedio_segundos": 0,
                 "timer_dificil_horas": 0, "timer_dificil_minutos": 20, "timer_dificil_segundos": 0}

# Usuario que inició sesión (dict con id, correo, nombre, etc.)
usuario_activo = None

ARCHIVO_USUARIOS  = "usuarios.json"
ARCHIVO_BITACORA  = "sudoku2026_bitácora_jugadas.pkl"

CICLO_MULTINIVEL = ["Fácil", "Intermedio", "Difícil"]
modo_multinivel = False
nivel_multinivel_actual = "Fácil"

# Bosque: un ABB por nivel de dificultad
abb_facil       = ABB()
abb_intermedio  = ABB()
abb_dificil     = ABB()


# FUNCIÓN AUXILIAR PARA CREAR BOTONES

def crear_boton(parent, texto, bg, fg="white", ancho=12, alto=2, comando=None,
                relieve="flat", borde=2, fuente=("Arial", 9, "bold")):
    #Crea un botón como Frame+Label clicable; retorna (frame, label).#
    frame = tk.Frame(parent, bg=bg, relief=relieve, bd=borde, cursor="hand2")
    lbl = tk.Label(frame, text=texto, bg=bg, fg=fg, font=fuente,
                   width=ancho, height=alto, justify="center")
    lbl.pack(fill="both", expand=True)
    if comando:
        frame.bind("<Button-1>", lambda e: comando())
        lbl.bind("<Button-1>", lambda e: comando())
    return frame, lbl


# MAPEO NÚMEROS ↔ LETRAS

def mapear_valor_a_texto(valor):
    #Convierte un entero 1-9 al símbolo visual según el modo de elementos activo.
    if valor == 0:
        return ""
    modo = configuracion.get("elementos")
    if modo == "Letras":
        return chr(ord('A') + valor - 1)
    if modo == "Personalizados":
        elems = configuracion.get("elementos_personalizados", [])
        if 1 <= valor <= 9 and len(elems) == 9:
            return elems[valor - 1]
    return str(valor)

def mapear_texto_a_valor(texto):
    #Convierte un símbolo visual al entero 1-9 equivalente; retorna 0 si vacío.
    if not texto:
        return 0
    modo = configuracion.get("elementos")
    if modo == "Letras":
        return ord(texto.upper()) - ord('A') + 1
    if modo == "Personalizados":
        elems = configuracion.get("elementos_personalizados", [])
        if texto in elems:
            return elems.index(texto) + 1
        return 0
    return int(texto)


# VALIDACIÓN DE JUGADAS

def validar_fila(fila, columna, numero):
    #Retorna True si 'numero' no aparece ya en la misma fila.
    for c in range(9):
        if c != columna and tablero_actual[fila][c] == numero:
            return False
    return True

def validar_columna(fila, columna, numero):
    #Retorna True si 'numero' no aparece ya en la misma columna.
    for f in range(9):
        if f != fila and tablero_actual[f][columna] == numero:
            return False
    return True

def validar_cuadro(fila, columna, numero):
    #Retorna True si 'numero' no aparece ya en la subcuadrícula 3x3 correspondiente.
    inicio_f = (fila // 3) * 3
    inicio_c = (columna // 3) * 3
    for f in range(inicio_f, inicio_f + 3):
        for c in range(inicio_c, inicio_c + 3):
            if (f != fila or c != columna) and tablero_actual[f][c] == numero:
                return False
    return True

def comprobar_victoria():
    #Retorna True si el tablero está completo y todas las filas, columnas y cuadros son válidos.
    for f in range(9):
        for c in range(9):
            if tablero_actual[f][c] == 0:
                return False
    for i in range(9):
        fila_set = set()
        col_set = set()
        for j in range(9):
            val_f = tablero_actual[i][j]
            if val_f in fila_set:
                return False
            fila_set.add(val_f)
            val_c = tablero_actual[j][i]
            if val_c in col_set:
                return False
            col_set.add(val_c)
    for f_box in range(3):
        for c_box in range(3):
            box_set = set()
            for i in range(3):
                for j in range(3):
                    val = tablero_actual[f_box*3+i][c_box*3+j]
                    if val in box_set:
                        return False
                    box_set.add(val)
    return True


# INTERFAZ DEL TABLERO

def actualizar_interfaz_tablero():
    #Sincroniza el texto y color de cada botón del tablero con tablero_actual.
    for f in range(9):
        for c in range(9):
            valor = tablero_actual[f][c]
            if casillas_fijas[f][c]:
                botones_tablero[f][c].config(
                    text=mapear_valor_a_texto(valor), fg="black", bg="#E8E8E8")
            else:
                botones_tablero[f][c].config(
                    text=mapear_valor_a_texto(valor), fg="#0000CD", bg="white")
    actualizar_elementos_completos()

# GENERACIÓN AUTOMÁTICA DE PARTIDAS

ARCHIVO_HISTORIAL = "sudoku2026historial.json"
HISTORIAL_MAX = 50


def _es_valido_gen(tablero, fila, col, num):
    #Verifica si 'num' puede colocarse en (fila, col) sin violar las reglas del Sudoku.
    if num in tablero[fila]:
        return False
    for i in range(9):
        if tablero[i][col] == num:
            return False
    bf = (fila // 3) * 3
    bc = (col // 3) * 3
    for i in range(bf, bf + 3):
        for j in range(bc, bc + 3):
            if tablero[i][j] == num:
                return False
    return True


def _generar_solucion():
    #Rellena un tablero 9x9 completamente con backtracking aleatorio.
    tablero = [[0] * 9 for _ in range(9)]

    def llenar(pos):
        if pos == 81:
            return True
        fila, col = divmod(pos, 9)
        nums = list(range(1, 10))
        random.shuffle(nums)
        for num in nums:
            if _es_valido_gen(tablero, fila, col, num):
                tablero[fila][col] = num
                if llenar(pos + 1):
                    return True
                tablero[fila][col] = 0
        return False

    llenar(0)
    return tablero


def _contar_soluciones(tablero, max_sol=2):
    #Cuenta soluciones del tablero; se detiene al llegar a max_sol.
    count = [0]

    def resolver():
        if count[0] >= max_sol:
            return
        for i in range(9):
            for j in range(9):
                if tablero[i][j] == 0:
                    for num in range(1, 10):
                        if _es_valido_gen(tablero, i, j, num):
                            tablero[i][j] = num
                            resolver()
                            tablero[i][j] = 0
                            if count[0] >= max_sol:
                                return
                    return
        count[0] += 1

    resolver()
    return count[0]


def _crear_puzzle(solucion, celdas_a_eliminar):
    #Quita celdas de la solución completa garantizando solución única.
    puzzle = [fila[:] for fila in solucion]
    posiciones = list(range(81))
    random.shuffle(posiciones)
    eliminadas = 0
    for pos in posiciones:
        if eliminadas >= celdas_a_eliminar:
            break
        fila, col = divmod(pos, 9)
        respaldo = puzzle[fila][col]
        puzzle[fila][col] = 0
        copia = [r[:] for r in puzzle]
        if _contar_soluciones(copia) == 1:
            eliminadas += 1
        else:
            puzzle[fila][col] = respaldo
    return puzzle


def _hash_puzzle(puzzle):
    #Genera un MD5 del tablero para detectar puzzles repetidos en el historial.
    cadena = "".join(str(puzzle[i][j]) for i in range(9) for j in range(9))
    return hashlib.md5(cadena.encode()).hexdigest()


def _cargar_historial():
    #Carga el historial de hashes de puzzles generados; retorna dict vacío si no existe.
    try:
        with open(ARCHIVO_HISTORIAL, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {"Fácil": [], "Intermedio": [], "Difícil": []}


def _guardar_historial(historial):
    #Persiste el dict de historial de hashes en ARCHIVO_HISTORIAL.
    try:
        with open(ARCHIVO_HISTORIAL, "w", encoding="utf-8") as f:
            json.dump(historial, f, ensure_ascii=False)
    except Exception:
        pass


def _registrar_partida(nivel, h):
    #Agrega el hash 'h' al historial del nivel dado, manteniendo máximo HISTORIAL_MAX entradas.
    historial = _cargar_historial()
    if nivel not in historial:
        historial[nivel] = []
    historial[nivel].append(h)
    # Mantener solo los últimos HISTORIAL_MAX hashes por nivel
    if len(historial[nivel]) > HISTORIAL_MAX:
        historial[nivel] = historial[nivel][-HISTORIAL_MAX:]
    _guardar_historial(historial)


def generar_nueva_partida(nivel):
    #Genera un puzzle nuevo con solución única para el nivel dado y lo carga en la interfaz.
    global tablero_actual, casillas_fijas, pila_deshacer, pila_rehacer

    pila_deshacer.clear()
    pila_rehacer.clear()

    # Celdas vacías según dificultad (mayor número = más difícil)
    if nivel.lower() in ("fácil", "facil"):
        rango = (36, 44)   # quedan 37-45 pistas
    elif nivel.lower() in ("intermedio", "medio"):
        rango = (46, 52)   # quedan 29-35 pistas
    else:                  # Difícil
        rango = (53, 58)   # quedan 23-28 pistas

    celdas_a_eliminar = random.randint(*rango)
    hashes_recientes = set(_cargar_historial().get(nivel, []))

    puzzle = None
    candidato = None
    for _ in range(100):
        solucion = _generar_solucion()
        candidato = _crear_puzzle(solucion, celdas_a_eliminar)
        if _hash_puzzle(candidato) not in hashes_recientes:
            puzzle = candidato
            break

    # Si tras 100 intentos todos son repetidos (muy improbable), usar el último
    if puzzle is None:
        puzzle = candidato

    _registrar_partida(nivel, _hash_puzzle(puzzle))

    for f in range(9):
        for c in range(9):
            valor = puzzle[f][c]
            tablero_actual[f][c] = valor
            casillas_fijas[f][c] = (valor != 0)

    actualizar_interfaz_tablero()
    return True


# DESHACER / REHACER

def deshacer_jugada():
    #Revierte la última jugada del usuario usando pila_deshacer; mueve la entrada a pila_rehacer.
    if not juego_iniciado:
        messagebox.showwarning("Atención", "NO SE HA INICIADO EL JUEGO")
        return
    if pila_deshacer:
        fila, columna, elemento = pila_deshacer.pop()
        tablero_actual[fila][columna] = 0
        botones_tablero[fila][columna].config(text="", fg="#0000CD", bg="white")
        pila_rehacer.append((fila, columna, elemento))
        actualizar_elementos_completos()
    else:
        messagebox.showinfo("Deshacer", "NO HAY JUGADAS PARA DESHACER")

def rehacer_jugada():
    #Reaplicar la última jugada deshecha usando pila_rehacer; mueve la entrada a pila_deshacer.
    if not juego_iniciado:
        messagebox.showwarning("Atención", "NO SE HA INICIADO EL JUEGO")
        return
    if pila_rehacer:
        fila, columna, elemento = pila_rehacer.pop()
        tablero_actual[fila][columna] = elemento
        botones_tablero[fila][columna].config(
            text=mapear_valor_a_texto(elemento), fg="#0000CD", bg="white")
        pila_deshacer.append((fila, columna, elemento))
        actualizar_elementos_completos()
    else:
        messagebox.showinfo("Rehacer", "NO HAY JUGADAS PARA REHACER")


# CRONÓMETRO / TIMER

def actualizar_interfaz_reloj():
    #Recalcula horas/minutos/segundos desde tiempo_segundos y actualiza los labels del reloj.
    horas = tiempo_segundos // 3600
    minutos = (tiempo_segundos % 3600) // 60
    segundos = tiempo_segundos % 60
    lbl_horas.config(text=f"{horas:02d}")
    lbl_minutos.config(text=f"{minutos:02d}")
    lbl_segundos.config(text=f"{segundos:02d}")

def mostrar_ocultar_reloj():
    #Muestra u oculta el frame del reloj según la configuración; actualiza el título (Cronómetro/Timer).
    tipo = configuracion.get("reloj", "Cronómetro")
    frame_cronometro.pack_forget()
    frame_nivel_row.pack_forget()
    if tipo != "No usar reloj":
        frame_cronometro.pack(anchor="w", pady=(10, 0))
    frame_nivel_row.pack(anchor="w", pady=(5, 0))
    lbl_crono_titulo.config(text="Timer" if tipo == "Timer" else "Cronómetro")
    lbl_horas.config(bg="white")
    lbl_minutos.config(bg="white")
    lbl_segundos.config(bg="white")
    frame_cronometro.update_idletasks()

def actualizar_reloj():
    #Tick del reloj (llamado cada 1 s): incrementa cronómetro o decrementa timer; dispara fin si llega a cero.
    global tiempo_segundos, timer_corriendo
    if not timer_corriendo or ventana_juego is None:
        return
    if configuracion["reloj"] == "Timer":
        if tiempo_segundos > 0:
            tiempo_segundos -= 1
            actualizar_interfaz_reloj()
            if tiempo_segundos == 0:
                timer_corriendo = False
                continuar = messagebox.askyesno("TIEMPO EXPIRADO", "¿DESEA CONTINUAR EL MISMO JUEGO?")
                if continuar:
                    configuracion["reloj"] = "Cronómetro"
                    tiempo_segundos = 0
                    lbl_crono_titulo.config(text="Cronómetro")
                    timer_corriendo = True
                    actualizar_interfaz_reloj()
                    ventana_juego.after(1000, actualizar_reloj)
                else:
                    terminar_juego_forzado()
            else:
                ventana_juego.after(1000, actualizar_reloj)
    elif configuracion["reloj"] == "Cronómetro":
        tiempo_segundos += 1
        actualizar_interfaz_reloj()
        ventana_juego.after(1000, actualizar_reloj)

def _tiempo_timer_multinivel():
    #Devuelve (h, m, s) del timer configurado para el nivel multinivel actual.
    nivel = nivel_multinivel_actual
    if nivel == "Fácil":
        return (configuracion.get("timer_facil_horas", 0),
                configuracion.get("timer_facil_minutos", 30),
                configuracion.get("timer_facil_segundos", 0))
    if nivel == "Intermedio":
        return (configuracion.get("timer_intermedio_horas", 0),
                configuracion.get("timer_intermedio_minutos", 25),
                configuracion.get("timer_intermedio_segundos", 0))
    return (configuracion.get("timer_dificil_horas", 0),
            configuracion.get("timer_dificil_minutos", 20),
            configuracion.get("timer_dificil_segundos", 0))

def iniciar_cronometro():
    #Inicializa tiempo_segundos (0 para cronómetro, valor configurado para timer) y arranca el tick.
    global tiempo_segundos, timer_corriendo, duracion_timer_inicial
    if configuracion["reloj"] == "Timer":
        if modo_multinivel:
            h, m, s = _tiempo_timer_multinivel()
        else:
            h = configuracion.get("timer_horas", 0)
            m = configuracion.get("timer_minutos", 0)
            s = configuracion.get("timer_segundos", 0)
        tiempo_segundos = h * 3600 + m * 60 + s
        duracion_timer_inicial = tiempo_segundos
    else:
        tiempo_segundos = 0
        duracion_timer_inicial = 0
    timer_corriendo = True
    actualizar_interfaz_reloj()
    actualizar_reloj()

def iniciar_cronometro_cargado():
    #Reanuda el reloj de una partida cargada sin resetear tiempo_segundos.
    global timer_corriendo
    timer_corriendo = True
    actualizar_interfaz_reloj()
    actualizar_reloj()

def detener_reloj():
    #Pausa el reloj poniendo timer_corriendo en False; actualizar_reloj deja de reprogramarse.
    global timer_corriendo
    timer_corriendo = False


# MANEJO DE ARCHIVOS

def guardar_config_en_archivo():
    #Escribe el dict 'configuracion' en sudoku2026configuración.json.
    try:
        with open("sudoku2026configuración.json", "w", encoding="utf-8") as archivo:
            json.dump(configuracion, archivo, indent=4, ensure_ascii=False)
    except Exception as e:
        messagebox.showerror("Error", f"No se pudo guardar la configuración.\n{e}")

def guardar_configuracion():
    #Guarda la configuración en disco y notifica al usuario con un messagebox.#
    guardar_config_en_archivo()
    messagebox.showinfo("Configuración", "Configuración guardada correctamente.")

def cargar_configuracion():
    #Lee sudoku2026configuración.json al arrancar; si no existe, crea el archivo con los valores por defecto.
    global configuracion
    try:
        with open("sudoku2026configuración.json", "r", encoding="utf-8") as archivo:
            configuracion = json.load(archivo)
    except FileNotFoundError:
        guardar_config_en_archivo()

# El nombre del jugador se toma de usuario_activo, no de un campo de texto
def guardar_juego():
    #Serializa el estado completo de la partida activa en sudoku2026juegoactual.json, indexado por jugador y dificultad.
    if not juego_iniciado:
        messagebox.showwarning("Atención", "No hay un juego activo para guardar.")
        return

    jugador = usuario_activo["nombre"]
    dificultad = configuracion["nivel"]
    juegos_guardados = {}

    try:
        with open("sudoku2026juegoactual.json", "r", encoding="utf-8") as archivo:
            juegos_guardados = json.load(archivo)
    except Exception:
        juegos_guardados = {}

    if jugador not in juegos_guardados:
        juegos_guardados[jugador] = {}

    juegos_guardados[jugador][dificultad] = {
        "tiempo": tiempo_segundos,
        "reloj_tipo": configuracion["reloj"],
        "duracion_timer_inicial": duracion_timer_inicial,
        "elementos": configuracion["elementos"],
        "tablero": tablero_actual,
        "fijas": casillas_fijas,
        "pila_deshacer": list(pila_deshacer),
        "pila_rehacer": list(pila_rehacer),
        "modo_multinivel": modo_multinivel,
        "nivel_multinivel": nivel_multinivel_actual
    }

    try:
        with open("sudoku2026juegoactual.json", "w", encoding="utf-8") as archivo:
            json.dump(juegos_guardados, archivo, indent=4, ensure_ascii=False)
        messagebox.showinfo("Sudoku", "¡El juego se ha guardado correctamente!")
    except Exception as e:
        messagebox.showerror("Error", f"Hubo un problema al guardar: {e}")

def cargar_juego():
    #Restaura una partida guardada para el jugador y dificultad actuales; solo disponible antes de iniciar.
    global tiempo_segundos, timer_corriendo, tablero_actual, casillas_fijas
    global pila_deshacer, pila_rehacer, juego_cargado, duracion_timer_inicial
    global modo_multinivel, nivel_multinivel_actual

    if juego_iniciado:
        messagebox.showwarning("Atención",
            "El botón de cargar sólo se puede usar si la partida no ha iniciado.")
        return

    jugador = usuario_activo["nombre"]
    dificultad = configuracion["nivel"]

    try:
        with open("sudoku2026juegoactual.json", "r", encoding="utf-8") as archivo:
            juegos_guardados = json.load(archivo)
    except FileNotFoundError:
        messagebox.showerror("Error", "NO TIENE UN JUEGO GUARDADO CON ESTA DIFICULTAD")
        return

    if jugador not in juegos_guardados or dificultad not in juegos_guardados[jugador]:
        messagebox.showerror("Error", "NO TIENE UN JUEGO GUARDADO CON ESTA DIFICULTAD")
        return

    estado = juegos_guardados[jugador][dificultad]
    tablero = estado.get("tablero")
    fijas = estado.get("fijas")

    if not tablero or not fijas:
        messagebox.showerror("Error", "El archivo de guardado está dañado.")
        return

    tiempo_segundos = estado.get("tiempo", 0)
    duracion_timer_inicial = estado.get("duracion_timer_inicial", 0)
    configuracion["reloj"] = estado.get("reloj_tipo", "Cronómetro")
    configuracion["elementos"] = estado.get("elementos", "Números")
    tablero_actual = tablero
    casillas_fijas = fijas
    pila_deshacer = deque(estado.get("pila_deshacer", []))
    pila_rehacer = deque(estado.get("pila_rehacer", []))
    modo_multinivel = estado.get("modo_multinivel", False)
    nivel_multinivel_actual = estado.get("nivel_multinivel", "Fácil") or "Fácil"

    actualizar_panel_elementos()
    actualizar_interfaz_tablero()
    actualizar_interfaz_reloj()
    mostrar_ocultar_reloj()
    juego_cargado = True
    messagebox.showinfo("Sudoku",
        "Partida cargada con éxito. Presiona INICIAR JUEGO para continuar jugando.")

def guardar_bitacoras_pkl():
    #Serializa los tres ABB al archivo binario.#
    try:
        with open(ARCHIVO_BITACORA, "wb") as f:
            pickle.dump((abb_facil, abb_intermedio, abb_dificil), f)
    except Exception as e:
        print(f"Error al guardar bitácora: {e}")

def cargar_bitacoras_pkl():
    #Deserializa los tres ABB desde el archivo binario.
    global abb_facil, abb_intermedio, abb_dificil
    try:
        with open(ARCHIVO_BITACORA, "rb") as f:
            abb_facil, abb_intermedio, abb_dificil = pickle.load(f)
    except FileNotFoundError:
        pass
    except Exception as e:
        print(f"Error al cargar bitácora: {e}")

def guardar_bitacora():
    #Crea un objeto Partida con el tiempo jugado e inserta en el ABB del nivel correspondiente.
    if configuracion["reloj"] == "No usar reloj":
        return

    jugador = usuario_activo["nombre"]
    tiempo_jugado = (duracion_timer_inicial - tiempo_segundos
                     if configuracion["reloj"] == "Timer"
                     else tiempo_segundos)

    nivel_jugado = nivel_multinivel_actual if modo_multinivel else configuracion["nivel"]
    partida = Partida(jugador, tiempo_jugado, fecha_inicio_partida, nivel_jugado)

    if nivel_jugado == "Fácil":
        abb_facil.insertar_nodo(partida)
    elif nivel_jugado == "Intermedio":
        abb_intermedio.insertar_nodo(partida)
    else:
        abb_dificil.insertar_nodo(partida)

    guardar_bitacoras_pkl()


# GENERACIÓN DEL PDF TOP X

def formatear_segundos(segundos):
    #Convierte un total de segundos a la cadena 'H:MM:SS'.
    h = segundos // 3600
    m = (segundos % 3600) // 60
    s = segundos % 60
    return f"{h}:{m:02d}:{s:02d}"

def obtener_datos_top_x():
    #Retorna dict nivel → lista de objetos Partida ordenados por tiempo (ABB en-orden).
    return {
        "Fácil":      abb_facil.obtener_partidas_ordenadas(),
        "Intermedio": abb_intermedio.obtener_partidas_ordenadas(),
        "Difícil":    abb_dificil.obtener_partidas_ordenadas(),
    }

def generar_pdf_top_x():
    #Genera sudoku2026top.pdf con el ranking Top X de cada nivel usando fpdf; retorna True si tuvo éxito.
    datos = obtener_datos_top_x()
    limite = configuracion.get("top_x", 3)
    if limite == 0:
        limite = 999999

    pdf = FPDF()
    pdf.add_page()
    pdf.set_font("Times", "B", 16)
    pdf.set_text_color(178, 0, 0)
    pdf.cell(0, 10, "S U D O K U -  M E J O R E S  T I E M P O S", 0, 1, "C")
    pdf.ln(6)
    pdf.set_text_color(0, 0, 0)

    for nivel in ["Difícil", "Intermedio", "Fácil"]:
        pdf.set_font("Courier", "B", 12)
        pdf.cell(0, 8, f"NIVEL {nivel.upper()}:", 0, 1, "L")
        pdf.set_font("Courier", "B", 10)
        pdf.cell(10, 6, "#", 0, 0)
        pdf.cell(55, 6, "JUGADOR", 0, 0)
        pdf.cell(30, 6, "TIEMPO", 0, 0)
        pdf.cell(45, 6, "JUGADO EL", 0, 1)
        pdf.cell(0, 2, "-" * 88, 0, 1)
        pdf.set_font("Courier", size=10)
        mejores = datos.get(nivel, [])[:limite]
        if not mejores:
            pdf.cell(0, 6, "  Sin registros.", 0, 1)
        else:
            for idx, partida in enumerate(mejores):
                tiempo_str = formatear_segundos(partida.tiempo)
                try:
                    dt = datetime.strptime(partida.fecha_hora, "%Y%m%dT%H%M%S")
                    fecha_str = dt.strftime("%d-%m-%Y %H:%M:%S")
                except Exception:
                    fecha_str = partida.fecha_hora
                nombre = partida.jugador
                if len(nombre) > 30:
                    nombre = nombre[:27] + "..."
                pdf.cell(10, 6, f"{idx+1}-", 0, 0)
                pdf.cell(55, 6, nombre, 0, 0)
                pdf.cell(30, 6, tiempo_str, 0, 0)
                pdf.cell(45, 6, fecha_str, 0, 1)
        pdf.ln(8)

    pdf.set_y(-15)
    pdf.set_font("Arial", "I", 8)
    pdf.cell(0, 10, f"Página {pdf.page_no()}", 0, 0, "C")

    try:
        pdf.output("sudoku2026top.pdf")
        return True
    except Exception as e:
        print(f"Error generando PDF: {e}")
        return False

def mostrar_top_x():
    #Pausa el reloj, genera el PDF de ranking y lo reanuda al cerrar el messagebox.
    global timer_corriendo
    reloj_estaba_corriendo = timer_corriendo
    if reloj_estaba_corriendo:
        detener_reloj()
    exito = generar_pdf_top_x()
    if exito:
        messagebox.showinfo("Top X",
            "Se generó 'sudoku2026top.pdf'.\nPresiona Aceptar para continuar.")
    else:
        messagebox.showerror("Error",
            "No se pudo generar el reporte. Verifica que 'sudoku2026top.pdf' no esté abierto.")
    if reloj_estaba_corriendo:
        timer_corriendo = True
        actualizar_reloj()


# GESTIÓN DE USUARIOS

def cargar_usuarios():
    #Lee la lista de usuarios desde ARCHIVO_USUARIOS; retorna lista vacía si no existe.
    try:
        with open(ARCHIVO_USUARIOS, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return []

def guardar_usuarios(usuarios):
    #Persiste la lista de usuarios en ARCHIVO_USUARIOS como JSON con indentación.
    try:
        with open(ARCHIVO_USUARIOS, "w", encoding="utf-8") as f:
            json.dump(usuarios, f, indent=4, ensure_ascii=False)
    except Exception as e:
        messagebox.showerror("Error", f"No se pudo guardar el archivo de usuarios.\n{e}")

def buscar_por_correo(correo, usuarios):
    #Busca un usuario por correo (sin distinción de mayúsculas); retorna el dict o None.
    correo_lower = correo.strip().lower()
    for u in usuarios:
        if u["correo"].lower() == correo_lower:
            return u
    return None

def validar_formato_correo(correo):
    #Valida que el correo cumpla formato básico y no supere 100 caracteres.
    patron = r'^[a-zA-Z0-9._%+\-]+@[a-zA-Z0-9.\-]+\.[a-zA-Z]{2,}$'
    return bool(re.match(patron, correo.strip())) and len(correo.strip()) <= 100

def validar_nombre_usuario(nombre, usuarios, excluir_correo=None):
    #Valida longitud, caracteres y unicidad del nombre; retorna (True, '') o (False, mensaje).
    nombre = nombre.strip()
    if len(nombre) < 2:
        return False, "El nombre debe tener al menos 2 caracteres."
    if len(nombre) > 30:
        return False, "El nombre no puede tener más de 30 caracteres."
    if not re.match(r'^[a-zA-ZáéíóúÁÉÍÓÚüÜñÑ ]+$', nombre):
        return False, "El nombre solo puede contener letras y espacios."
    for u in usuarios:
        if excluir_correo and u["correo"].lower() == excluir_correo.strip().lower():
            continue
        if u["nombre"].lower() == nombre.lower():
            return False, "Ese nombre ya está en uso por otro jugador."
    return True, ""

def generar_codigo():
    #Genera un código de ingreso numérico de 6 dígitos como cadena.
    return str(random.randint(100000, 999999))

def hashear_codigo(codigo):
    #Retorna el SHA-256 del código para almacenarlo sin guardar el valor en claro.
    return hashlib.sha256(codigo.encode()).hexdigest()

def enviar_codigo_por_correo(correo_destino, codigo):
    #Envía el código por Gmail SMTP usando credenciales en sudoku2026smtp.json; retorna True si lo envió.
    try:
        with open("sudoku2026smtp.json", "r", encoding="utf-8") as f:
            smtp_cfg = json.load(f)
        sender = smtp_cfg.get("email", "")
        password = smtp_cfg.get("password", "")
        if not sender or not password:
            return False
    except Exception:
        return False

    try:
        msg = MIMEMultipart()
        msg["From"] = sender
        msg["To"] = correo_destino
        msg["Subject"] = "Sudoku 2026 — Tu código de ingreso"
        body = (
            f"Hola,\n\n"
            f"Tu código de ingreso para Sudoku 2026 es:\n\n"
            f"    {codigo}\n\n"
            f"Este código es de un solo uso.\n"
            f"Si no solicitaste este código, ignora este mensaje."
        )
        msg.attach(MIMEText(body, "plain", "utf-8"))
        with smtplib.SMTP_SSL("smtp.gmail.com", 465) as server:
            server.login(sender, password)
            server.sendmail(sender, correo_destino, msg.as_string())
        return True
    except Exception:
        return False


# VENTANA DE LOGIN

def mostrar_ventana_login():
    #Muestra el flujo de autenticación por fases: correo → (nuevo usuario) nombre → código de 6 dígitos.
    global usuario_activo

    login_win = tk.Toplevel(ventana)
    login_win.title("Iniciar Sesión — Sudoku 2026")
    login_win.resizable(False, True)
    login_win.configure(bg="white")
    login_win.grab_set()
    login_win.focus_set()

    def on_close_login():
        ventana.destroy()
    login_win.protocol("WM_DELETE_WINDOW", on_close_login)

    tk.Label(login_win, text=" N A O M Y' S  S U D O K U ",
             font=("Times New Roman", 16, "bold"),
             bg="#B20000", fg="white", relief="solid", bd=2,
             padx=15, pady=6).pack(pady=(20, 5))

    tk.Label(login_win, text="INICIAR SESIÓN",
             font=("Arial", 12, "bold"), bg="white", fg="#B20000").pack(pady=(5, 10))

    frame_body = tk.Frame(login_win, bg="white")
    frame_body.pack(padx=45, pady=(0, 5), fill="both")

    # Estado del proceso de login
    estado = {"fase": "correo", "correo_validado": ""}

    # Sección correo (siempre visible) 
    tk.Label(frame_body, text="Correo electrónico:",
             font=("Arial", 10, "bold"), bg="white", anchor="w").pack(fill="x", pady=(5, 2))
    entry_correo = tk.Entry(frame_body, font=("Arial", 11), width=36,
                             relief="solid", bd=1, justify="center")
    entry_correo.pack(pady=(0, 2))
    lbl_err_correo = tk.Label(frame_body, text="", fg="#CC0000", bg="white",
                               font=("Arial", 9), anchor="w")
    lbl_err_correo.pack(fill="x")

    # Sección nombre (solo para registro, oculta inicialmente)
    frame_nombre = tk.Frame(frame_body, bg="white")
    tk.Label(frame_nombre, text="Nombre de jugador:",
             font=("Arial", 10, "bold"), bg="white", anchor="w").pack(fill="x", pady=(8, 0))
    tk.Label(frame_nombre,
             text="Solo letras y espacios · 2 a 30 caracteres · debe ser único",
             font=("Arial", 8), bg="white", fg="#666666", anchor="w").pack(fill="x")
    entry_nombre = tk.Entry(frame_nombre, font=("Arial", 11), width=36,
                             relief="solid", bd=1, justify="center")
    entry_nombre.pack(pady=(4, 2))
    lbl_err_nombre = tk.Label(frame_nombre, text="", fg="#CC0000", bg="white",
                               font=("Arial", 9), anchor="w")
    lbl_err_nombre.pack(fill="x")

    # Sección código (oculta hasta tener correo validado) 
    frame_codigo = tk.Frame(frame_body, bg="white")
    tk.Label(frame_codigo, text="Código de ingreso (6 dígitos):",
             font=("Arial", 10, "bold"), bg="white", anchor="w").pack(fill="x", pady=(8, 0))
    lbl_codigo_hint = tk.Label(frame_codigo,
             text="Revisa tu correo electrónico.",
             font=("Arial", 8), bg="white", fg="#006600", anchor="w")
    lbl_codigo_hint.pack(fill="x")
    entry_codigo = tk.Entry(frame_codigo, font=("Arial", 16, "bold"), width=10,
                             relief="solid", bd=1, justify="center")
    entry_codigo.pack(pady=(4, 2))
    lbl_err_codigo = tk.Label(frame_codigo, text="", fg="#CC0000", bg="white",
                               font=("Arial", 9), anchor="w")
    lbl_err_codigo.pack(fill="x")

    # Funciones de cada fase 

    def _fase_correo():
        correo = entry_correo.get().strip()
        lbl_err_correo.config(text="")

        if not correo:
            lbl_err_correo.config(text="Ingresa tu correo electrónico.")
            return
        if not validar_formato_correo(correo):
            lbl_err_correo.config(
                text="Formato inválido. Ejemplo: usuario@dominio.com  (máx. 100 caracteres)")
            return

        usuarios = cargar_usuarios()
        usuario = buscar_por_correo(correo, usuarios)

        if usuario:
            # Usuario existente: generar nuevo código y enviarlo
            codigo = generar_codigo()
            usuario["código_ingreso"] = hashear_codigo(codigo)
            guardar_usuarios(usuarios)
            estado["correo_validado"] = correo

            enviado = enviar_codigo_por_correo(correo, codigo)
            if enviado:
                lbl_codigo_hint.config(text="Código enviado. Revisa tu correo electrónico.")
            else:
                messagebox.showinfo(
                    "Código de Ingreso",
                    f"No se pudo enviar el correo automáticamente.\n\n"
                    f"Tu código de ingreso es:\n\n        {codigo}\n\n"
                    f"Anótalo antes de cerrar este mensaje.")

            entry_correo.config(state="disabled")
            frame_codigo.pack(fill="x", before=btn_frame)
            login_win.update_idletasks()
            entry_codigo.focus_set()
            estado["fase"] = "codigo"
            btn_lbl.config(text="INGRESAR")

        else:
            # Correo no existe: ofrecer registro
            resp = messagebox.askyesno(
                "Nuevo Usuario",
                f"El correo '{correo}' no está registrado.\n"
                f"¿Deseas crear una cuenta nueva?")
            if resp:
                estado["correo_validado"] = correo
                frame_nombre.pack(fill="x", before=btn_frame)
                login_win.update_idletasks()
                entry_nombre.focus_set()
                estado["fase"] = "nombre_nuevo"
                btn_lbl.config(text="REGISTRAR")
            else:
                entry_correo.delete(0, tk.END)
                entry_correo.focus_set()

    def _fase_nombre_nuevo():
        nombre = entry_nombre.get().strip()
        lbl_err_nombre.config(text="")
        correo = estado["correo_validado"]

        usuarios = cargar_usuarios()
        ok, msg = validar_nombre_usuario(nombre, usuarios)
        if not ok:
            lbl_err_nombre.config(text=msg)
            return

        # Crear el nuevo usuario
        nuevo_id = max((u["id"] for u in usuarios), default=0) + 1
        codigo = generar_codigo()
        nuevo_usuario = {
            "id": nuevo_id,
            "correo": correo.lower(),
            "código_ingreso": hashear_codigo(codigo),
            "nombre": nombre,
            "fecha_creación": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        }
        usuarios.append(nuevo_usuario)
        guardar_usuarios(usuarios)

        enviado = enviar_codigo_por_correo(correo, codigo)
        if enviado:
            lbl_codigo_hint.config(
                text=f"¡Cuenta creada! Código enviado a {correo}.")
        else:
            messagebox.showinfo(
                "Cuenta Creada",
                f"¡Cuenta creada exitosamente para '{nombre}'!\n\n"
                f"No se pudo enviar el correo automáticamente.\n"
                f"Tu código de ingreso es:\n\n        {codigo}\n\n"
                f"Anótalo antes de cerrar este mensaje.")

        frame_nombre.pack_forget()
        frame_codigo.pack(fill="x", before=btn_frame)
        login_win.update_idletasks()
        entry_codigo.focus_set()
        estado["fase"] = "codigo"
        btn_lbl.config(text="INGRESAR")

    def _fase_codigo():
        global usuario_activo
        codigo_ingresado = entry_codigo.get().strip()
        lbl_err_codigo.config(text="")

        if len(codigo_ingresado) != 6 or not codigo_ingresado.isdigit():
            lbl_err_codigo.config(
                text="El código debe ser exactamente 6 dígitos numéricos.")
            return

        correo = estado["correo_validado"]
        usuarios = cargar_usuarios()
        usuario = buscar_por_correo(correo, usuarios)

        if not usuario:
            lbl_err_codigo.config(text="Error interno. Reinicia el programa.")
            return

        if hashear_codigo(codigo_ingresado) != usuario["código_ingreso"]:
            lbl_err_codigo.config(
                text="Código incorrecto. Verifica e intenta de nuevo.")
            entry_codigo.delete(0, tk.END)
            entry_codigo.focus_set()
            return

        # Login exitoso
        usuario_activo = usuario
        login_win.destroy()

    def accion():
        fase = estado["fase"]
        if fase == "correo":
            _fase_correo()
        elif fase == "nombre_nuevo":
            _fase_nombre_nuevo()
        elif fase == "codigo":
            _fase_codigo()

    # Tecla Enter activa el botón
    login_win.bind("<Return>", lambda e: accion())

    btn_frame, btn_lbl = crear_boton(frame_body, "CONTINUAR", "#B20000",
                                      ancho=16, alto=1, comando=accion)
    btn_frame.pack(pady=15)

    # Centrar ventana en pantalla
    login_win.update_idletasks()
    w = login_win.winfo_reqwidth() + 60
    h = login_win.winfo_reqheight() + 20
    sw = login_win.winfo_screenwidth()
    sh = login_win.winfo_screenheight()
    login_win.geometry(f"{w}x{h}+{(sw - w) // 2}+{(sh - h) // 2}")

    entry_correo.focus_set()
    ventana.wait_window(login_win)


# LÓGICA PRINCIPAL DEL JUEGO

_COLOR_ELEM_SEL      = "#A5D6A7"  # verde: elemento seleccionado
_COLOR_ELEM_COMPLETO = "#BDBDBD"  # gris: elemento ya colocado 9 veces

def actualizar_elementos_completos():
    #Actualiza el color del panel de elementos según completado/seleccionado/disponible.
    if not botones_elementos:
        return
    for i, v in enumerate(lista_elementos_actuales):
        num = mapear_texto_a_valor(v)
        conteo = sum(tablero_actual[f][c] == num for f in range(9) for c in range(9))
        if conteo == 9:
            bg = _COLOR_ELEM_COMPLETO
        elif v == elemento_seleccionado:
            bg = _COLOR_ELEM_SEL
        else:
            bg = "white"
        botones_elementos[i].config(bg=bg)
        labels_elementos[i].config(bg=bg)

def seleccionar_elemento(valor):
    global elemento_seleccionado
    elemento_seleccionado = valor
    actualizar_elementos_completos()

def casilla_presionada(fila, columna):
    #Coloca el elemento seleccionado en la casilla si la jugada es válida; resalta conflictos en rojo.
    global elemento_seleccionado

    if not juego_iniciado:
        messagebox.showwarning("Sudoku", "NO SE HA INICIADO EL JUEGO")
        return

    if casillas_fijas[fila][columna]:
        bg_fija = botones_tablero[fila][columna].cget("bg")
        botones_tablero[fila][columna].config(bg="red")
        ventana_juego.update_idletasks()
        messagebox.showerror("Error", "JUGADA NO ES VÁLIDA PORQUE ESTE ES UN ELEMENTO FIJO")
        botones_tablero[fila][columna].config(bg=bg_fija)
        return

    if elemento_seleccionado is None:
        messagebox.showwarning("Error", "FALTA SELECCIONAR UN ELEMENTO")
        return

    numero = mapear_texto_a_valor(elemento_seleccionado)
    conflicto_f, conflicto_c = -1, -1
    mensaje_error = ""

    if not validar_fila(fila, columna, numero):
        mensaje_error = "JUGADA NO ES VÁLIDA PORQUE EL ELEMENTO YA ESTÁ EN LA FILA"
        for c in range(9):
            if c != columna and tablero_actual[fila][c] == numero:
                conflicto_f, conflicto_c = fila, c
                break
    elif not validar_columna(fila, columna, numero):
        mensaje_error = "JUGADA NO ES VÁLIDA PORQUE EL ELEMENTO YA ESTÁ EN LA COLUMNA"
        for f in range(9):
            if f != fila and tablero_actual[f][columna] == numero:
                conflicto_f, conflicto_c = f, columna
                break
    elif not validar_cuadro(fila, columna, numero):
        mensaje_error = "JUGADA NO ES VÁLIDA PORQUE EL ELEMENTO YA ESTÁ EN LA CUADRÍCULA"
        inicio_f = (fila // 3) * 3
        inicio_c = (columna // 3) * 3
        for f in range(inicio_f, inicio_f + 3):
            for c in range(inicio_c, inicio_c + 3):
                if (f != fila or c != columna) and tablero_actual[f][c] == numero:
                    conflicto_f, conflicto_c = f, c
                    break

    if conflicto_f != -1:
        bg_a = botones_tablero[fila][columna].cget("bg")
        bg_b = botones_tablero[conflicto_f][conflicto_c].cget("bg")
        botones_tablero[fila][columna].config(bg="red")
        botones_tablero[conflicto_f][conflicto_c].config(bg="red")
        ventana_juego.update_idletasks()
        messagebox.showerror("Error", mensaje_error)
        botones_tablero[fila][columna].config(bg=bg_a)
        botones_tablero[conflicto_f][conflicto_c].config(bg=bg_b)
        return

    tablero_actual[fila][columna] = numero
    botones_tablero[fila][columna].config(
        text=mapear_valor_a_texto(numero), fg="#0000CD", bg="white")
    pila_deshacer.append((fila, columna, numero))
    pila_rehacer.clear()
    actualizar_elementos_completos()

    if comprobar_victoria():
        terminar_juego_victoria_automatica()

# El nombre del jugador viene del login, no de un campo de texto
def iniciar_juego():
    #Inicia o retoma una partida: genera el puzzle, registra la fecha de inicio y arranca el reloj.
    global timer_corriendo, tiempo_segundos, juego_iniciado, juego_cargado, fecha_inicio_partida
    global modo_multinivel, nivel_multinivel_actual

    if juego_iniciado:
        return

    nombre_jugador = usuario_activo["nombre"]

    if juego_cargado:
        fecha_inicio_partida = datetime.now().strftime("%Y%m%dT%H%M%S")
        juego_iniciado = True
        btn_iniciar_lbl.config(fg="#AAAAAA")
        juego_cargado = False
        if not timer_corriendo:
            messagebox.showinfo("Sudoku", f"¡Que disfrutes tu juego, {nombre_jugador}!")
            iniciar_cronometro_cargado()
        return

    # Inicializar modo multinivel (primera vez o nueva ronda)
    if configuracion["nivel"] == "Multinivel":
        if not modo_multinivel:
            modo_multinivel = True
            nivel_multinivel_actual = "Fácil"
        nivel_a_jugar = nivel_multinivel_actual
    else:
        modo_multinivel = False
        nivel_a_jugar = configuracion["nivel"]

    if configuracion["reloj"] == "Timer":
        if modo_multinivel:
            h, m, s = _tiempo_timer_multinivel()
        else:
            h = configuracion.get("timer_horas", 0)
            m = configuracion.get("timer_minutos", 0)
            s = configuracion.get("timer_segundos", 0)
        if h == 0 and m == 0 and s == 0:
            messagebox.showerror("Error",
                "Para usar el Timer, al menos uno de sus valores debe ser mayor a cero.")
            return

    fecha_inicio_partida = datetime.now().strftime("%Y%m%dT%H%M%S")
    juego_iniciado = True
    btn_iniciar_lbl.config(fg="#AAAAAA")

    if modo_multinivel and lbl_nivel is not None:
        lbl_nivel.config(text=f"Multinivel  ▶  {nivel_a_jugar}")

    if not generar_nueva_partida(nivel_a_jugar):
        juego_iniciado = False
        btn_iniciar_lbl.config(fg="#AAAAAA")
        return

    if not timer_corriendo:
        if modo_multinivel:
            messagebox.showinfo("Sudoku",
                f"¡Mucha suerte, {nombre_jugador}!\nNivel: {nivel_a_jugar}")
        else:
            messagebox.showinfo("Sudoku", f"¡Mucha suerte, {nombre_jugador}!")
        iniciar_cronometro()

def borrar_juego():
    #Limpia todas las casillas no fijas del tablero y las pilas de deshacer/rehacer, previa confirmación.
    if not juego_iniciado:
        messagebox.showwarning("Atención", "NO SE HA INICIADO EL JUEGO")
        return
    if not messagebox.askyesno("Borrar Juego", "¿ESTÁ SEGURO DE BORRAR EL JUEGO?"):
        return
    pila_deshacer.clear()
    pila_rehacer.clear()
    for f in range(9):
        for c in range(9):
            if not casillas_fijas[f][c]:
                tablero_actual[f][c] = 0
    actualizar_interfaz_tablero()

def terminar_juego():
    #Pide confirmación al usuario y, si acepta, llama a terminar_juego_forzado.
    if not juego_iniciado:
        messagebox.showwarning("Atención", "NO SE HA INICIADO EL JUEGO")
        return
    if not messagebox.askyesno("Terminar Juego", "¿ESTÁ SEGURO DE TERMINAR EL JUEGO?"):
        return
    terminar_juego_forzado()

def terminar_juego_victoria_automatica():
    #Se llama cuando el jugador completa el tablero: guarda bitácora, muestra resultado y avanza nivel si es multinivel.
    global juego_iniciado, tiempo_segundos, modo_multinivel, nivel_multinivel_actual
    detener_reloj()
    juego_iniciado = False

    jugador = usuario_activo["nombre"]
    guardar_bitacora()

    tiempo_jugado = (duracion_timer_inicial - tiempo_segundos
                     if configuracion["reloj"] == "Timer" else tiempo_segundos)
    h = tiempo_jugado // 3600
    m = (tiempo_jugado % 3600) // 60
    s = tiempo_jugado % 60

    if modo_multinivel:
        nivel_completado = nivel_multinivel_actual
        idx = CICLO_MULTINIVEL.index(nivel_completado)
        siguiente = CICLO_MULTINIVEL[(idx + 1) % len(CICLO_MULTINIVEL)]

        messagebox.showinfo("¡NIVEL COMPLETADO!",
            f"¡NIVEL {nivel_completado.upper()} COMPLETADO!\n"
            f"Excelente trabajo, {jugador}.\n"
            f"Tiempo: {h:02d}:{m:02d}:{s:02d}.\n\n"
            f"Siguiente nivel: {siguiente}")

        if messagebox.askyesno("Top X", f"¿Deseas ver el Top X del nivel {nivel_completado}?"):
            mostrar_top_x()

        # Avanzar al siguiente nivel
        nivel_multinivel_actual = siguiente
        if lbl_nivel is not None:
            lbl_nivel.config(text=f"Multinivel  ▶  {siguiente}  (presiona INICIAR)")

        # Limpiar tablero para el siguiente nivel (sin resetear modo_multinivel)
        tiempo_segundos = 0
        actualizar_interfaz_reloj()
        for f in range(9):
            for c in range(9):
                tablero_actual[f][c] = 0
                casillas_fijas[f][c] = False
                botones_tablero[f][c].config(text="", bg="white")
        pila_deshacer.clear()
        pila_rehacer.clear()
        btn_iniciar_lbl.config(fg="white")
    else:
        messagebox.showinfo("¡EXCELENTE!",
            f"¡JUEGO COMPLETADO!\nExcelente trabajo, {jugador}.\n"
            f"Has resuelto el Sudoku en {h:02d}:{m:02d}:{s:02d}.")
        terminar_juego_forzado()

def terminar_juego_forzado():
    #Resetea todo el estado del juego (reloj, tablero, pilas, modo multinivel) sin confirmación.
    global juego_iniciado, juego_cargado, timer_corriendo, tiempo_segundos
    global modo_multinivel, nivel_multinivel_actual
    timer_corriendo = False
    juego_iniciado = False
    juego_cargado = False
    tiempo_segundos = 0

    # Resetear estado multinivel
    if modo_multinivel:
        modo_multinivel = False
        nivel_multinivel_actual = "Fácil"

    actualizar_interfaz_reloj()
    btn_iniciar_lbl.config(fg="white")
    if lbl_nivel is not None:
        lbl_nivel.config(text=f"Dificultad: {configuracion.get('nivel', 'Fácil')}")
    for f in range(9):
        for c in range(9):
            tablero_actual[f][c] = 0
            casillas_fijas[f][c] = False
            botones_tablero[f][c].config(text="", bg="white")
    pila_deshacer.clear()
    pila_rehacer.clear()


# VENTANA DE CONFIGURACIÓN

def ventana_configuracion():
    #Abre la ventana modal de configuración (nivel, reloj, timer, elementos, top X); bloqueada durante el juego.
    if juego_iniciado:
        messagebox.showwarning("Atención",
            "No se puede cambiar la configuración durante una partida activa.")
        return

    ventana_conf = tk.Toplevel(ventana)
    ventana_conf.title("Configuración")
    ventana_conf.geometry("560x700")
    ventana_conf.configure(bg="white")
    ventana_conf.resizable(False, False)
    ventana_conf.grab_set()

    tk.Label(ventana_conf, text="CONFIGURACIÓN",
             font=("Times New Roman", 16, "bold"), bg="white", fg="#B20000").pack(pady=10)

    frame_body = tk.Frame(ventana_conf, bg="white")
    frame_body.pack(pady=5, padx=25, fill="both", expand=True)

    COLOR_SEL   = "#B20000"
    COLOR_NOSEL = "#AAAAAA"

    def hacer_grupo_botones(parent, opciones, valor_actual):
        seleccion = {"val": valor_actual}
        frame = tk.Frame(parent, bg="white")
        botones = {}
        def seleccionar(op):
            seleccion["val"] = op
            for o, b in botones.items():
                b.config(bg=COLOR_SEL if o == op else COLOR_NOSEL)
        for op in opciones:
            bg = COLOR_SEL if op == valor_actual else COLOR_NOSEL
            b = tk.Label(frame, text=op, bg=bg, fg="white",
                         font=("Arial", 9, "bold"), padx=8, pady=4,
                         relief="flat", cursor="hand2")
            b.pack(side="left", padx=3)
            b.bind("<Button-1>", lambda _e, o=op: seleccionar(o))
            botones[op] = b
        return frame, lambda: seleccion["val"]

    tk.Label(frame_body, text="Dificultad", font=("Arial", 10, "bold"),
             bg="white", fg="#B20000", anchor="w").pack(fill="x", pady=(6, 2))
    frm_nivel, get_nivel = hacer_grupo_botones(
        frame_body, ["Fácil", "Intermedio", "Difícil", "Multinivel"],
        configuracion.get("nivel", "Fácil"))
    frm_nivel.pack(anchor="w", pady=(0, 8))

    tk.Label(frame_body, text="Reloj", font=("Arial", 10, "bold"),
             bg="white", fg="#B20000", anchor="w").pack(fill="x", pady=(0, 2))
    frm_reloj, get_reloj = hacer_grupo_botones(
        frame_body, ["Cronómetro", "Timer", "No usar reloj"], configuracion.get("reloj", "Cronómetro"))
    frm_reloj.pack(anchor="w")

    # Timer para nivel único (Fácil / Intermedio / Difícil)
    frame_timer_inputs = tk.Frame(frame_body, bg="white")
    entry_h = entry_m = entry_s = None
    for _lbl_txt, _val_key, _ref in [
        ("Horas\n(0-4)", "timer_horas", "h"),
        ("Minutos\n(0-59)", "timer_minutos", "m"),
        ("Segundos\n(0-59)", "timer_segundos", "s")
    ]:
        col = tk.Frame(frame_timer_inputs, bg="white")
        col.pack(side="left", padx=6)
        tk.Label(col, text=_lbl_txt, bg="white", font=("Arial", 8, "bold"),
                 fg="#555555", justify="center").pack()
        e = tk.Entry(col, width=4, justify="center", font=("Arial", 10))
        e.insert(0, str(configuracion.get(_val_key, 0)))
        e.pack()
        if _ref == "h":
            entry_h = e
        elif _ref == "m":
            entry_m = e
        else:
            entry_s = e

    # Timer por nivel para Multinivel
    frame_timer_multi = tk.Frame(frame_body, bg="white")
    _HDRS = ["Nivel", "Horas\n(0-4)", "Minutos\n(0-59)", "Segundos\n(0-59)"]
    for _ci, _h in enumerate(_HDRS):
        tk.Label(frame_timer_multi, text=_h, font=("Arial", 8, "bold"),
                 fg="#555555", bg="white", justify="center").grid(
            row=0, column=_ci, padx=5, pady=(0, 2))
    _NIVELES_MULTI = [("Fácil", "timer_facil"),
                      ("Intermedio", "timer_intermedio"),
                      ("Difícil", "timer_dificil")]
    entries_multi_niveles = {}
    for _ri, (_nlbl, _pfx) in enumerate(_NIVELES_MULTI, 1):
        tk.Label(frame_timer_multi, text=_nlbl, font=("Arial", 8, "bold"),
                 fg="#333333", bg="white", anchor="w").grid(
            row=_ri, column=0, padx=(0, 8), pady=2, sticky="w")
        _row_e = []
        for _ci, _sfx in enumerate(["_horas", "_minutos", "_segundos"], 1):
            _e = tk.Entry(frame_timer_multi, width=4, justify="center", font=("Arial", 10))
            _e.insert(0, str(configuracion.get(f"{_pfx}{_sfx}", 0)))
            _e.grid(row=_ri, column=_ci, padx=3, pady=2)
            _row_e.append(_e)
        entries_multi_niveles[_nlbl] = _row_e

    def actualizar_timer_fields(*_):
        frame_timer_inputs.pack_forget()
        frame_timer_multi.pack_forget()
        if get_reloj() == "Timer":
            if get_nivel() == "Multinivel":
                frame_timer_multi.pack(anchor="w", pady=(4, 0))
            else:
                frame_timer_inputs.pack(anchor="w", pady=(4, 0))

    for widget in frm_reloj.winfo_children():
        widget.bind("<Button-1>", lambda _: frm_reloj.after(10, actualizar_timer_fields), add="+")
    for widget in frm_nivel.winfo_children():
        widget.bind("<Button-1>", lambda _: frm_nivel.after(10, actualizar_timer_fields), add="+")
    actualizar_timer_fields()

    # Elementos 
    tk.Label(frame_body, text="Elementos", font=("Arial", 10, "bold"),
             bg="white", fg="#B20000", anchor="w").pack(fill="x", pady=(6, 2))

    _DEFAULTS_PERS = ["!", "@", "#", "$", "%", "&", "*", "+", "?"]
    elem_seleccion = {"val": configuracion.get("elementos", "Números")}
    personalizados_actuales = list(
        configuracion.get("elementos_personalizados", _DEFAULTS_PERS))

    # Botones de tipo de elemento (radio-button style)
    frm_tipos_elem = tk.Frame(frame_body, bg="white")
    frm_tipos_elem.pack(anchor="w", pady=(0, 6))
    btn_tipos_elem = {}

    # Sección de entrada para Personalizados (oculta hasta que se seleccione)
    frame_pers = tk.Frame(frame_body, bg="white")

    tk.Label(frame_pers,
             text="Define tus 9 elementos (1-3 caracteres, sin espacios, todos distintos):",
             font=("Arial", 8), bg="white", fg="#555555", anchor="w").pack(anchor="w")

    frame_pers_grid = tk.Frame(frame_pers, bg="white")
    frame_pers_grid.pack(anchor="w", pady=(4, 2))

    def _validar_len_pers(texto):
        return len(texto) <= 3
    _vcmd_pers = ventana_conf.register(_validar_len_pers)

    entries_personalizados = []
    for _i, _v in enumerate(personalizados_actuales):
        _e = tk.Entry(frame_pers_grid, font=("Arial", 11, "bold"), width=4,
                      justify="center", relief="solid", bd=1,
                      validate="key", validatecommand=(_vcmd_pers, "%P"))
        _e.insert(0, _v)
        _e.grid(row=0, column=_i, padx=2, pady=2)
        entries_personalizados.append(_e)

    lbl_err_pers = tk.Label(frame_pers, text="", fg="#CC0000", bg="white",
                             font=("Arial", 9), anchor="w")
    lbl_err_pers.pack(anchor="w")

    def _mostrar_ocultar_pers():
        if elem_seleccion["val"] == "Personalizados":
            frame_pers.pack(anchor="w", fill="x", pady=(0, 6))
        else:
            frame_pers.pack_forget()

    def _seleccionar_tipo_elem(tipo):
        elem_seleccion["val"] = tipo
        for _t, _b in btn_tipos_elem.items():
            _b.config(bg=COLOR_SEL if _t == tipo else COLOR_NOSEL)
        _mostrar_ocultar_pers()

    for _tipo in ["Números", "Letras", "Personalizados"]:
        _bg_t = COLOR_SEL if _tipo == elem_seleccion["val"] else COLOR_NOSEL
        _b = tk.Label(frm_tipos_elem, text=_tipo, bg=_bg_t, fg="white",
                      font=("Arial", 9, "bold"), padx=8, pady=4,
                      relief="flat", cursor="hand2")
        _b.pack(side="left", padx=3)
        _b.bind("<Button-1>", lambda _ev, t=_tipo: _seleccionar_tipo_elem(t))
        btn_tipos_elem[_tipo] = _b

    def get_elem():
        return elem_seleccion["val"]

    _mostrar_ocultar_pers()

    tk.Label(frame_body, text="Cantidad de jugadas para Top X",
             font=("Arial", 10, "bold"), bg="white", fg="#B20000", anchor="w").pack(fill="x", pady=(0, 2))
    entry_top = tk.Entry(frame_body, width=5, justify="center",
                          font=("Arial", 11, "bold"), bg="#333333", fg="white",
                          insertbackground="white", relief="flat")
    entry_top.insert(0, str(configuracion.get("top_x", 3)))
    entry_top.pack(anchor="w", pady=(0, 10))

    def guardar_config_local():
        h, m, s = 0, 0, 0
        vals_multi = {}
        if get_reloj() == "Timer":
            if get_nivel() == "Multinivel":
                try:
                    for _nlbl, _row_e in entries_multi_niveles.items():
                        hv = int(_row_e[0].get().strip())
                        mv = int(_row_e[1].get().strip())
                        sv = int(_row_e[2].get().strip())
                        if not (0 <= hv <= 4) or not (0 <= mv <= 59) or not (0 <= sv <= 59):
                            raise ValueError(f"Nivel {_nlbl}: H(0-4), M(0-59), S(0-59).")
                        if hv == 0 and mv == 0 and sv == 0:
                            raise ValueError(
                                f"El tiempo del nivel {_nlbl} no puede ser cero.")
                        vals_multi[_nlbl] = (hv, mv, sv)
                except ValueError as _ex:
                    messagebox.showerror("Error", str(_ex))
                    return
            else:
                try:
                    h = int(entry_h.get().strip())
                    m = int(entry_m.get().strip())
                    s = int(entry_s.get().strip())
                    if not (0 <= h <= 4) or not (0 <= m <= 59) or not (0 <= s <= 59):
                        raise ValueError()
                    if h == 0 and m == 0 and s == 0:
                        raise ValueError()
                except ValueError:
                    messagebox.showerror("Error",
                        "Timer: H(0-4), M(0-59), S(0-59). Al menos uno debe ser mayor a cero.")
                    return
        try:
            tx = int(entry_top.get().strip())
            if not (0 <= tx <= 10):
                raise ValueError()
        except ValueError:
            messagebox.showerror("Error", "El Top X debe ser un entero entre 0 y 10.")
            return

        # Validar elementos personalizados antes de guardar
        if get_elem() == "Personalizados":
            elems = [e.get().strip() for e in entries_personalizados]
            lbl_err_pers.config(text="")
            for idx, elem in enumerate(elems):
                if not elem:
                    lbl_err_pers.config(text=f"El elemento {idx + 1} no puede estar vacío.")
                    return
                if len(elem) > 3:
                    lbl_err_pers.config(
                        text=f"Elemento {idx + 1}: máximo 3 caracteres (tiene {len(elem)}).")
                    return
                if any(c in elem for c in (" ", "\t")):
                    lbl_err_pers.config(text=f"Elemento {idx + 1}: no puede contener espacios.")
                    return
            if len(set(elems)) != 9:
                lbl_err_pers.config(text="Los 9 elementos deben ser distintos entre sí.")
                return
            configuracion["elementos_personalizados"] = elems

        configuracion["nivel"]          = get_nivel()
        configuracion["reloj"]          = get_reloj()
        configuracion["elementos"]      = get_elem()
        configuracion["top_x"]          = tx
        configuracion["timer_horas"]    = h
        configuracion["timer_minutos"]  = m
        configuracion["timer_segundos"] = s

        # Guardar timers por nivel (Multinivel)
        _CFG_PREFIJOS = {"Fácil": "timer_facil",
                         "Intermedio": "timer_intermedio",
                         "Difícil": "timer_dificil"}
        for _nlbl, (_hv, _mv, _sv) in vals_multi.items():
            _pfx = _CFG_PREFIJOS[_nlbl]
            configuracion[f"{_pfx}_horas"]    = _hv
            configuracion[f"{_pfx}_minutos"]  = _mv
            configuracion[f"{_pfx}_segundos"] = _sv

        guardar_configuracion()
        if ventana_juego is not None:
            lbl_nivel.config(text=f"Dificultad: {configuracion['nivel']}")
            mostrar_ocultar_reloj()
            actualizar_panel_elementos()
            actualizar_interfaz_tablero()
        ventana.update_idletasks()
        ventana_conf.destroy()

    frame_btn, _ = crear_boton(ventana_conf, "GUARDAR", "#03923C",
                                ancho=15, alto=2, comando=guardar_config_local)
    frame_btn.pack(pady=15)


# VENTANAS DE AYUDA

def mostrar_manual():
    #Abre el PDF del manual de usuario con el visor del sistema operativo.
    ruta_pdf = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "manual_de_usuario_sudokuV2.pdf")
    if not os.path.exists(ruta_pdf):
        messagebox.showerror("Error",
            "No se encontró el archivo 'manual_de_usuario_sudokuV2.pdf' en la carpeta del juego.")
        return
    subprocess.Popen(["open", ruta_pdf])

def mostrar_acerca_de():
    #Muestra un messagebox con la versión, fecha de creación y autor del juego.
    messagebox.showinfo("Acerca de",
        "SUDOKU\n\nVersión: 1.1\nFecha de Creación: Junio del 2026\n"
        "Autor: Naomy Soto")

def salir_programa():
    #Pide confirmación y destruye la ventana principal para cerrar la aplicación.
    if messagebox.askyesno("Salir", "¿Seguro que desea salir del programa?"):
        ventana.destroy()

def actualizar_panel_elementos():
    #Rellena el panel de elementos con los símbolos del modo activo y resetea la selección.
    global lista_elementos_actuales, elemento_seleccionado
    modo = configuracion.get("elementos")
    if modo == "Letras":
        lista_elementos_actuales = ["A", "B", "C", "D", "E", "F", "G", "H", "I"]
    elif modo == "Personalizados":
        lista_elementos_actuales = list(
            configuracion.get("elementos_personalizados",
                              ["!", "@", "#", "$", "%", "&", "*", "+", "?"]))
    else:
        lista_elementos_actuales = ["1", "2", "3", "4", "5", "6", "7", "8", "9"]
    for i, valor in enumerate(lista_elementos_actuales):
        labels_elementos[i].config(text=valor, bg="white")
        botones_elementos[i].config(bg="white")
        botones_elementos[i].bind("<Button-1>", lambda e, v=valor: seleccionar_elemento(v))
        labels_elementos[i].bind("<Button-1>", lambda e, v=valor: seleccionar_elemento(v))
    elemento_seleccionado = None
    actualizar_elementos_completos()


# VENTANA DE JUEGO

def abrir_juego():
    #Construye y muestra la ventana de juego con tablero, reloj, panel de elementos y botones de control.
    global ventana_juego, lbl_horas, lbl_minutos, lbl_segundos
    global botones_tablero, botones_elementos, labels_elementos, btn_iniciar, btn_iniciar_lbl
    global lbl_nivel, frame_cronometro, frame_nivel_row, lbl_crono_titulo
    global lista_elementos_actuales

    if ventana_juego is not None:
        ventana_juego.lift()
        return

    ventana.withdraw()
    ventana_juego = tk.Toplevel(ventana)
    ventana_juego.title("SUDOKU_2026")
    ventana_juego.resizable(True, True)
    ventana_juego.configure(bg="white")

    def on_close_juego():
        global ventana_juego
        terminar_juego_forzado()
        ventana_juego.destroy()
        ventana_juego = None
        ventana.deiconify()

    ventana_juego.protocol("WM_DELETE_WINDOW", on_close_juego)

    frame_titulo = tk.Frame(ventana_juego, bg="white")
    frame_titulo.pack(pady=(15, 8))
    tk.Label(frame_titulo, text=" S   U   D   O   K   U ",
             font=("Times New Roman", 24, "bold"),
             bg="#B20000", fg="white", relief="solid", bd=2, padx=10, pady=4).pack()

    frame_principal = tk.Frame(ventana_juego, bg="white")
    frame_principal.pack(fill="both", expand=True, padx=20, pady=(0, 10))
    frame_principal.columnconfigure(0, weight=0)
    frame_principal.columnconfigure(1, weight=1)

    # Columna izquierda: tablero + reloj + nivel
    frame_izquierdo = tk.Frame(frame_principal, bg="white")
    frame_izquierdo.grid(row=0, column=0, sticky="n", padx=(0, 25))

    frame_cuadricula = tk.Frame(frame_izquierdo, bg="#333333", bd=3, relief="solid")
    frame_cuadricula.pack(anchor="w")

    botones_tablero = [[None for _ in range(9)] for _ in range(9)]
    for fila in range(9):
        for columna in range(9):
            pad_izq = 4 if (columna % 3 == 0 and columna != 0) else 1
            pad_sup = 4 if (fila % 3 == 0 and fila != 0) else 1
            btn_casilla = tk.Label(frame_cuadricula, text="",
                                   font=("Arial", 15, "bold"), width=2, height=1,
                                   bg="white", fg="black", relief="flat")
            btn_casilla.bind("<Button-1>",
                             lambda e, f=fila, c=columna: casilla_presionada(f, c))
            btn_casilla.grid(row=fila, column=columna,
                             padx=(pad_izq, 0), pady=(pad_sup, 0), ipadx=6, ipady=6)
            botones_tablero[fila][columna] = btn_casilla

    frame_cronometro = tk.Frame(frame_izquierdo, bg="white")
    frame_cronometro.pack(anchor="w", pady=(14, 0))
    lbl_crono_titulo = tk.Label(frame_cronometro, text="Cronómetro",
                                 font=("Arial", 10, "bold"), bg="white")
    lbl_crono_titulo.pack(anchor="w")

    frame_tabla_crono = tk.Frame(frame_cronometro, bg="#444444", bd=1, relief="solid")
    frame_tabla_crono.pack(anchor="w")
    for i, txt in enumerate(["Horas", "Minutos", "Segundos"]):
        tk.Label(frame_tabla_crono, text=txt, font=("Arial", 9, "bold"),
                 bg="#FFFFFF", fg="#222222", width=8, relief="solid", bd=1,
                 padx=4, pady=2).grid(row=0, column=i, sticky="nsew")

    lbl_horas = tk.Label(frame_tabla_crono, text="00", font=("Arial", 16, "bold"),
                          bg="white", fg="#000000", width=8, height=1, relief="solid", bd=1)
    lbl_horas.grid(row=1, column=0, sticky="nsew", ipady=6)

    lbl_minutos = tk.Label(frame_tabla_crono, text="00", font=("Arial", 16, "bold"),
                            bg="white", fg="#000000", width=8, height=1, relief="solid", bd=1)
    lbl_minutos.grid(row=1, column=1, sticky="nsew", ipady=6)

    lbl_segundos = tk.Label(frame_tabla_crono, text="00", font=("Arial", 16, "bold"),
                             bg="white", fg="#000000", width=8, height=1, relief="solid", bd=1)
    lbl_segundos.grid(row=1, column=2, sticky="nsew", ipady=6)

    frame_nivel_row = tk.Frame(frame_izquierdo, bg="white")
    lbl_nivel = tk.Label(frame_nivel_row,
                          text=f"Dificultad: {configuracion.get('nivel', 'Fácil')}",
                          font=("Arial", 11, "bold"), bg="white", fg="#000000")
    lbl_nivel.pack(side="left")
    mostrar_ocultar_reloj()

    # Columna derecha: jugador (desde login) + elementos + botones
    frame_derecho = tk.Frame(frame_principal, bg="white")
    frame_derecho.grid(row=0, column=1, sticky="n")

    # Mostrar el nombre del usuario logueado (read-only, no editable)
    tk.Label(frame_derecho, text="JUGADOR",
             font=("Arial", 11, "bold"), bg="white").pack(pady=(0, 4))
    tk.Label(frame_derecho, text=usuario_activo["nombre"],
             font=("Arial", 11), width=28, relief="solid", bd=1,
             bg="#F5F5F5", fg="#333333").pack(pady=(0, 12))

    # Panel de elementos (cuadrícula 3x3)
    frame_panel_elementos = tk.Frame(frame_derecho, bg="white")
    frame_panel_elementos.pack(pady=(0, 14))
    botones_elementos = []
    labels_elementos = []
    lista_elementos_actuales = ["1", "2", "3", "4", "5", "6", "7", "8", "9"]

    for i, valor in enumerate(lista_elementos_actuales):
        frame_el, lbl_el = crear_boton(frame_panel_elementos, valor, "white",
                                        fg="black", ancho=3, alto=1,
                                        comando=lambda v=valor: seleccionar_elemento(v),
                                        relieve="solid", borde=1,
                                        fuente=("Arial", 14, "bold"))
        frame_el.grid(row=i // 3, column=i % 3, padx=10, pady=6)
        botones_elementos.append(frame_el)
        labels_elementos.append(lbl_el)
    actualizar_panel_elementos()

    # Botones del juego
    frame_botones = tk.Frame(frame_derecho, bg="white")
    frame_botones.pack(pady=(0, 8))

    btn_iniciar, btn_iniciar_lbl = crear_boton(frame_botones, "INICIAR\nJUEGO",
                                                "#FF007F", comando=iniciar_juego)
    btn_iniciar.grid(row=0, column=0, rowspan=2, padx=5, pady=4, sticky="ns")

    frame_btn, _ = crear_boton(frame_botones, "DESHACER\nJUGADA", "#00CED1",
                                comando=deshacer_jugada)
    frame_btn.grid(row=0, column=1, padx=5, pady=4)
    frame_btn, _ = crear_boton(frame_botones, "BORRAR\nJUEGO", "#5B8DB8",
                                comando=borrar_juego)
    frame_btn.grid(row=0, column=2, padx=5, pady=4)
    frame_btn, _ = crear_boton(frame_botones, "TOP\nX", "#FFD700", fg="black",
                                comando=mostrar_top_x)
    frame_btn.grid(row=0, column=3, padx=5, pady=4)
    frame_btn, _ = crear_boton(frame_botones, "REHACER\nJUGADA", "#00CED1",
                                comando=rehacer_jugada)
    frame_btn.grid(row=1, column=1, padx=5, pady=4)
    frame_btn, _ = crear_boton(frame_botones, "TERMINAR\nJUEGO", "#228B22",
                                comando=terminar_juego)
    frame_btn.grid(row=1, column=2, padx=5, pady=4)

    frame_archivos = tk.Frame(frame_derecho, bg="white")
    frame_archivos.pack(pady=(4, 0))

    frame_btn, _ = crear_boton(frame_archivos, "GUARDAR JUEGO", "white", fg="black",
                                ancho=14, alto=1, comando=guardar_juego,
                                relieve="solid", borde=1)
    frame_btn.pack(side="left", padx=8)
    frame_btn, _ = crear_boton(frame_archivos, "CARGAR JUEGO", "white", fg="black",
                                ancho=14, alto=1, comando=cargar_juego,
                                relieve="solid", borde=1)
    frame_btn.pack(side="left", padx=8)

    ventana_juego.update_idletasks()
    ventana_juego.minsize(ventana_juego.winfo_reqwidth() + 20,
                           ventana_juego.winfo_reqheight() + 20)


# MENÚ PRINCIPAL

cargar_configuracion()
cargar_bitacoras_pkl()
ventana = tk.Tk()
ventana.withdraw()  # Ocultar hasta que el login sea exitoso
ventana.title("SUDOKU_2026")
ventana.resizable(False, False)
ventana.configure(bg="white")

tk.Label(ventana, text=" N A O M Y' S  S U D O K U ",
         font=("Times New Roman", 22, "bold"),
         bg="#B20000", fg="white", relief="solid", bd=2,
         padx=20, pady=8).pack(pady=(30, 20))

frame_menu_botones = tk.Frame(ventana, bg="white")
frame_menu_botones.pack(pady=10, padx=60, fill="x")

for _texto, _cmd in [
    ("Jugar", abrir_juego),
    ("Configurar", ventana_configuracion),
    ("Ayuda", mostrar_manual),
    ("Acerca de", mostrar_acerca_de),
    ("Salir", salir_programa),
]:
    frame_btn, _ = crear_boton(frame_menu_botones, _texto, "white", fg="black",
                                ancho=20, alto=2, comando=_cmd,
                                relieve="solid", borde=1)
    frame_btn.pack(pady=4, fill="x")

ventana.protocol("WM_DELETE_WINDOW", salir_programa)
ventana.update_idletasks()

# Mostrar login antes del menú principal
mostrar_ventana_login()

# Solo llegar aquí si el login fue exitoso
if usuario_activo is not None:
    ventana.deiconify()
    ventana.mainloop()
