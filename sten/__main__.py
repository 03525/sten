"""LSB-based image steganography tool."""

import collections
import ctypes
import dataclasses
import itertools
import math
import os
import random
import string
import sys
import tkinter as tk
import tkinter.filedialog as fd
import tkinter.messagebox as mb
import traceback
import warnings
from contextlib import suppress
from tkinter import ttk
from tkinter.font import Font
from tkinter.scrolledtext import ScrolledText
from typing import ClassVar, NoReturn, Optional

import numpy as np
from PIL import Image
from PIL.Image import DecompressionBombError, DecompressionBombWarning
from numpy.typing import NDArray

import sten
from sten.config import Json
from sten.consts import *
from sten.crypto import ALPHABET, ciphers
from sten.data import Border, Color, FilePath, Hotkey, VEvent
from sten.icons import *
from sten.utils import nona, splitext


@dataclasses.dataclass
class Glob:
    """Global "control" variables for the internal module."""

    bb: ClassVar[tuple[tuple[int, int], ...]]
    limit: ClassVar[int]


@dataclasses.dataclass
class Picture:
    """Image properties of a previously opened picture file."""

    px: ClassVar[int]
    imgdata: ClassVar[NDArray]
    size: ClassVar[tuple[int, int]]
    mode: ClassVar[str]

    filename: ClassVar[str]
    extension: ClassVar[str]

    properties: ClassVar[tuple[str, ...]]


def get(event: tk.Event) -> Optional[str]:
    """Open a picture file."""
    retry = True
    while retry:
        file = fd.askopenfilename(
            filetypes=[("Picture Files", PICTURE_EXTENSIONS)],
            initialdir="~",
            title="Open File",
        )

        if not file:
            break

        filename, extension = splitext(file)

        if extension.casefold() not in PICTURE_EXTENSIONS:
            retry = mb.askretrycancel(
                message=f"Not a valid file extension: {extension}",
                detail=f"Valid file extensions: {PICTURE_EXTENSIONS_PRETTY}",
            )
            continue

        try:
            with Image.open(file) as image:
                px = math.prod(size := image.size)
                imgdata = image.get_flattened_data()
                mode = image.mode
        except (
                OSError, DecompressionBombError, DecompressionBombWarning
        ) as err:
            retry = mb.askretrycancel(message=str(err))
            continue

        if mode not in PICTURE_MODES:
            retry = mb.askretrycancel(
                message=f"File mode is not supported: {mode}",
                detail=f"Supported file modes: {PICTURE_MODES_PRETTY}",
            )
            continue

        if px < MIN_PIXELS:
            retry = mb.askretrycancel(
                message=f"Need minimum {MIN_PIXELS} pixels.",
                detail=f"Provided: {px} pixels",
            )
            continue

        # Important! After all error checks are passed, set attributes here!
        Picture.px = px
        Picture.imgdata = np.array(imgdata)
        Picture.size = (width, height) = size
        Picture.mode = mode

        Picture.filename = os.path.basename(filename)
        Picture.extension = extension

        capacity = (Picture.px * RGB) - len(SUFFIX)

        Picture.properties = (
            f"Capacity: {capacity} characters",
            f"Width: {width} pixels",
            f"Height: {height} pixels",
            f"Bit depth: {B * len(Picture.mode)} ({Picture.mode})",
        )

        Var_opened.set(file)
        Var_output.set("")

        button_show["state"] = tk.DISABLED

        return None

    return "break"  # No more event processing for virtual event "OPEN_FILE"


def showfile() -> None:
    """Show a previously created stego-object."""
    with suppress(AttributeError, OSError):
        os.startfile(Var_output.get())


def encode(event: tk.Event) -> None:
    """Create a stego-object."""
    name, key = combobox_ciphers.get(), entry_key.get()

    if (not key) and name:
        return

    message = tabs["message"].get("1.0", tk.END)[:-1]

    if not message:
        return

    if char := nona(message, ALPHABET):
        mb.showerror(
            message="Message contains a non-alphabet character.",
            detail=f"Character: {char}",
        )
        return

    cipher = ciphers[name](key, message)

    message = cipher.encrypt()

    if SUFFIX in message:
        if not mb.askokcancel(
                message="Some data will be lost!",
                detail="MESSAGE WILL CONTAIN THE SUFFIX",
                icon=mb.WARNING,
        ):
            return

    output = fd.asksaveasfilename(
        confirmoverwrite=True,
        defaultextension=Picture.extension,
        filetypes=[("Picture Files", PICTURE_EXTENSIONS)],
        title="Save As",
    )

    if not output:
        return

    _, extension = splitext(output)

    if extension.casefold() not in PICTURE_EXTENSIONS:
        mb.showerror(
            message=f"Not a valid file extension: {extension}",
            detail=f"Valid file extensions: {PICTURE_EXTENSIONS_PRETTY}",
        )
        return

    message += SUFFIX

    imgdata = Picture.imgdata.copy()

    # Character -> Bit
    bits = "".join(format(ord(c), f"0{B}b") for c in message)

    bits_length = len(bits)

    pixels = list(range(Picture.px))

    if seed := entry_prng.get():
        random.seed(seed)
        random.shuffle(pixels)

    i = 0

    for p, (c, b) in itertools.product(pixels, Glob.bb):
        if i >= bits_length:
            break

        val = format(imgdata[p][c], f"0{B}b")

        pack = val[:B - b] + (_ := bits[i:i + b]) + val[B - b + len(_):]

        # Bit -> File
        imgdata[p][c] = int(pack, 2)

        i += b

    shape = *Picture.size[::-1], Picture.imgdata.shape[1]

    array = imgdata.reshape(shape).astype(np.uint8)

    try:
        Image.fromarray(array).save(output)
    except OSError as err:
        mb.showerror(message=str(err))
        return

    Var_output.set(output)

    button_show["state"] = tk.NORMAL

    mb.showinfo(message="File is encoded!")


def decode(event: tk.Event) -> None:
    """Extract an embedded message from a stego-object."""
    name, key = combobox_ciphers.get(), entry_key.get()

    if (not key) and name:
        return

    cipher = ciphers[name](key)

    pixels = list(range(Picture.px))

    if seed := entry_prng.get():
        random.seed(seed)
        random.shuffle(pixels)

    if not cnf["BruteLSB"].get():
        possibilities = [Glob.bb]
    else:
        cartesian = itertools.product(range(B + 1), repeat=RGB)

        possibilities = [
            tuple(itertools.compress(enumerate(t), t)) for t in cartesian
        ]

    for bb in possibilities:
        bits, message = "", ""

        for p, (c, b) in itertools.product(pixels, bb):
            if message.endswith(SUFFIX):
                break  # No need to go any further

            # File -> Bit
            bits += format(Picture.imgdata[p][c], f"0{B}b")[-b:]

            if len(bits) >= B:
                # Bit -> Character
                message += chr(int(bits[:B], 2))
                bits = bits[B:]

        if message.endswith(SUFFIX):
            break
    else:
        mb.showwarning(message="No embedded message found.")
        return

    if nona(message, ALPHABET):
        mb.showerror(
            message="Message contains a non-alphabet character.",
            detail="ARE YOU SURE THIS MESSAGE WAS CREATED USING STEN?",
        )
        return

    message = message.removesuffix(SUFFIX)

    cipher.txt = message
    message = cipher.decrypt()

    tabs["decoded"]["state"] = tk.NORMAL
    tabs["decoded"].delete("1.0", tk.END)
    tabs["decoded"].insert("1.0", message)
    tabs["decoded"]["state"] = tk.DISABLED

    notebook_stego.select(tabs["decoded"])

    Var_output.set("")

    button_show["state"] = tk.DISABLED

    mb.showinfo(message="File is decoded!")


def preferences(event: tk.Event) -> None:
    """Show preferences."""
    toplevel = tk.Toplevel(root)

    toplevel.grab_set()  # Direct all events to this Toplevel

    toplevel.pack_propagate(True)

    toplevel.wm_attributes("-topmost", 1)

    toplevel.wm_title("Preferences")

    toplevel.wm_resizable(False, False)

    root.eval(f"tk::PlaceWindow {toplevel} center")

    tk.Checkbutton(
        toplevel,
        anchor=tk.W,
        text="Confirm before exiting the program",
        variable=cnf["ConfirmExit"],
    ).pack_configure(expand=True, fill=tk.BOTH, side=tk.TOP)
    tk.Checkbutton(
        toplevel,
        anchor=tk.W,
        text="Use brute force technique to decode",
        variable=cnf["BruteLSB"],
    ).pack_configure(expand=True, fill=tk.BOTH, side=tk.TOP)


def properties() -> None:
    """Show image properties."""
    mb.showinfo(message="\n".join(getattr(Picture, "properties", [])))


def close(*args) -> None:
    """Save preferences and destroy the main window."""
    if cnf["ConfirmExit"].get():
        if not mb.askokcancel(message="Are you sure you want to exit?"):
            return

    jason.dump({key: variable.get() for key, variable in cnf.items()})

    root.quit()  # Widgets can be accessed later


def manipulate(v_event: str) -> None:
    """Use a manipulation by triggering the given virtual event."""
    try:
        widget = root.focus_get()
    except KeyError:
        return

    if not widget:
        return

    widget.event_generate(v_event)


def focus(event: tk.Event) -> None:
    """Direct input focus to the widget."""
    event.widget.focus_set()


def popup(event: tk.Event) -> None:
    """Show context menu."""
    try:
        menu_edit.tk_popup(event.x_root, event.y_root)
    finally:
        menu_edit.grab_release()


def always() -> None:
    """Toggle "Always on Top" state."""
    topmost = root.wm_attributes()[root.wm_attributes().index("-topmost") + 1]
    root.wm_attributes("-topmost", 1 - topmost)


def transparent() -> None:
    """Toggle "Transparent" state."""
    alpha = root.wm_attributes()[root.wm_attributes().index("-alpha") + 1]
    root.wm_attributes("-alpha", 1.5 - alpha)


def activate(event: tk.Event) -> None:
    """When a file is opened, this method binds widgets to "F5" once."""
    root.bind(VEvent.OPEN_FILE, get)
    root.bind(VEvent.OPEN_FILE, f5, add="+")

    menu_edit.entryconfigure(MENU_ITEM_INDEX_UNDO, state=tk.NORMAL)
    menu_edit.entryconfigure(MENU_ITEM_INDEX_REDO, state=tk.NORMAL)
    menu_edit.entryconfigure(MENU_ITEM_INDEX_CUT, state=tk.NORMAL)
    menu_edit.entryconfigure(MENU_ITEM_INDEX_COPY, state=tk.NORMAL)
    menu_edit.entryconfigure(MENU_ITEM_INDEX_PASTE, state=tk.NORMAL)

    root.bind(VEvent.UNDO, f5)
    root.bind(VEvent.REDO, f5)
    root.bind(VEvent.CUT, f5)
    root.bind(VEvent.PASTE, f5)

    entry_prng["state"] = tk.NORMAL

    combobox_ciphers["state"] = "readonly"
    combobox_ciphers.bind("<<ComboboxSelected>>", f5)

    entry_key["state"] = tk.NORMAL
    entry_key.bind("<KeyRelease>", f5)

    notebook_stego.tab(tabs["message"], state=tk.NORMAL)
    notebook_stego.tab(tabs["decoded"], state=tk.NORMAL)

    notebook_stego.select(tabs["message"])

    tabs["message"]["state"] = tk.NORMAL
    tabs["message"]["bg"] = Color.WHITE
    tabs["message"].bind("<ButtonPress-3>", focus)
    tabs["message"].bind("<ButtonRelease-3>", popup)
    tabs["message"].bind("<KeyRelease>", f5)

    for scl in scales:
        scl["state"] = tk.NORMAL
        scl.bind("<ButtonRelease-1>", f5)  # Left mouse button release
        scl.bind("<ButtonRelease-2>", f5)  # Middle mouse button release
        scl.bind("<ButtonRelease-3>", f5)  # Right mouse button release
        scl.bind("<B1-Motion>", f5)
        scl.bind("<B2-Motion>", f5)
        scl.bind("<B3-Motion>", f5)


def f5(event) -> None:
    """The ultimate refresh function."""
    widget = event.widget

    name = combobox_ciphers.get()

    if widget is not combobox_ciphers:
        pass
    else:
        entry_key.delete("0", tk.END)
        entry_key["vcmd"] = nv[name]  # Update validate command

    message = tabs["message"].get("1.0", tk.END)[:-1]

    key = entry_key.get()

    # Activate/deactivate encode/decode features
    if (not key) and name:
        root.unbind(VEvent.ENCODE)
        root.unbind(VEvent.DECODE)
        menu_file.entryconfigure(MENU_ITEM_INDEX_ENCODE, state=tk.DISABLED)
        menu_file.entryconfigure(MENU_ITEM_INDEX_DECODE, state=tk.DISABLED)
        button_encode["state"] = tk.DISABLED
        button_decode["state"] = tk.DISABLED
    else:
        root.bind(VEvent.DECODE, decode)
        menu_file.entryconfigure(MENU_ITEM_INDEX_DECODE, state=tk.NORMAL)
        button_decode["state"] = tk.NORMAL
        if message:
            root.bind(VEvent.ENCODE, encode)
            menu_file.entryconfigure(MENU_ITEM_INDEX_ENCODE, state=tk.NORMAL)
            button_encode["state"] = tk.NORMAL
        else:
            root.unbind(VEvent.ENCODE)
            menu_file.entryconfigure(MENU_ITEM_INDEX_ENCODE, state=tk.DISABLED)
            button_encode["state"] = tk.DISABLED

    bb = {
        band: lsb
        for band, scl in enumerate(scales) if (lsb := int(scl.get())) != 0
    }

    if widget not in scales:
        pass
    else:
        if len(bb) != 0:
            # LSB warning?
            widget["fg"] = Color.BLACK if (widget.get() < 4) else Color.RED
        # Fix LSB
        else:
            widget["fg"] = Color.BLACK
            widget.set(1)
            bb = {scales.index(widget): 1}

    limit = ((Picture.px * sum(bb.values())) // B) - len(SUFFIX)

    if len(message) > limit:
        # Delete excess message
        tabs["message"].delete("1.0", tk.END)
        tabs["message"].insert("1.0", message[:limit])

    used = len(tabs["message"].get("1.0", tk.END)[:-1])

    left = limit - used

    frame_book["text"] = info.substitute(used=used, left=left, limit=limit)

    if event.char in [""]:
        pass
    else:
        if (widget is tabs["message"]) or (left == 0):
            # Scroll such that the character at "INSERT" index is visible
            tabs["message"].see(tabs["message"].index(tk.INSERT))

    Glob.bb = tuple(bb.items())

    Glob.limit = limit


def schedule(ms: int) -> None:
    """Periodic file existence check."""
    output = Var_output.get()

    button_show["state"] = tk.NORMAL if os.path.exists(output) else tk.DISABLED

    root.after(ms, schedule, ms)


###########
# Logging #
###########
def exception(*args) -> NoReturn:
    """Report callback exception."""
    if args[0] is not KeyboardInterrupt:
        mb.showerror(message="".join(traceback.format_exception(*args)))
    os._exit(-1)


sys.excepthook = exception

####################
# Windows Specific #
####################
with suppress(AttributeError):
    ctypes.windll.shcore.SetProcessDpiAwareness(2)
    ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("steg.sten")

########
# Root #
########
root = tk.Tk()

root.report_callback_exception = exception

root.pack_propagate(True)

root.wm_protocol("WM_DELETE_WINDOW", close)

root.wm_iconphoto(True, tk.PhotoImage(data=IMAGE_DATA_STEN))

root.wm_title("Sten")

SCREEN_W = root.winfo_screenwidth()
SCREEN_H = root.winfo_screenheight()

WINDOW_W = 1000
WINDOW_H = 550
WINDOW_W = SCREEN_W if (SCREEN_W < WINDOW_W) else WINDOW_W
WINDOW_H = SCREEN_H if (SCREEN_H < WINDOW_H) else WINDOW_H

CENTER_X = (SCREEN_W // 2) - (WINDOW_W // 2)
CENTER_Y = (SCREEN_H // 2) - (WINDOW_H // 2)

root.wm_resizable(True, True)

WINDOW_W_MIN = WINDOW_W // 2
WINDOW_H_MIN = WINDOW_H

root.wm_minsize(WINDOW_W_MIN, WINDOW_H_MIN)

geometry = string.Template("${w}x${h}-${x}-${y}")

GEOMETRY = geometry.substitute(w=WINDOW_W, h=WINDOW_H, x=CENTER_X, y=CENTER_Y)

root.wm_geometry(GEOMETRY)

font = Font(family="Consolas", size=9, weight="normal")

root.option_add("*Font", font)

style = ttk.Style()

style.configure(".", font=font)  # Ttk widgets only!

#################
# Configuration #
#################
jason = Json(FilePath.CONFIG)

cnf = collections.defaultdict(
    lambda: tk.BooleanVar(value=False), {
        str(k): tk.BooleanVar(value=bool(v)) for k, v in jason.load().items()
    }
)

########
# Menu #
########
menu = tk.Menu(root, tearoff=False)

root.configure(menu=menu)

##############
# Menu: File #
##############
menu_file = tk.Menu(menu, tearoff=False)

menu.add_cascade(label="File", menu=menu_file, state=tk.NORMAL, underline=0)

IMAGE_OPEN_FILE = tk.PhotoImage(data=IMAGE_DATA_OPEN_FILE)
IMAGE_SHOW_FILE = tk.PhotoImage(data=IMAGE_DATA_SHOW_FILE)
IMAGE_ENCODE = tk.PhotoImage(data=IMAGE_DATA_ENCODE)
IMAGE_DECODE = tk.PhotoImage(data=IMAGE_DATA_DECODE)
IMAGE_PREFERENCES = tk.PhotoImage(data=IMAGE_DATA_PREFERENCES)

root.event_add(VEvent.OPEN_FILE, *SEQUENCE_OPEN_FILE)
root.event_add(VEvent.ENCODE, *SEQUENCE_ENCODE)
root.event_add(VEvent.EXIT, *SEQUENCE_EXIT)
root.event_add(VEvent.DECODE, *SEQUENCE_DECODE)
root.event_add(VEvent.PREFERENCES, *SEQUENCE_PREFERENCES)

menu_file.add_command(
    accelerator=Hotkey.OPEN_FILE,
    command=lambda: root.event_generate(VEvent.OPEN_FILE),
    compound=tk.LEFT,
    image=IMAGE_OPEN_FILE,
    label="Open File",
    state=tk.NORMAL,
    underline=3,
)

root.bind(VEvent.OPEN_FILE, get)
root.bind(VEvent.OPEN_FILE, activate, add="+")
root.bind(VEvent.OPEN_FILE, f5, add="+")

menu_file.add_separator()

menu_file.add_command(
    accelerator=Hotkey.ENCODE,
    command=lambda: root.event_generate(VEvent.ENCODE),
    compound=tk.LEFT,
    image=IMAGE_ENCODE,
    label=(MENU_ITEM_INDEX_ENCODE := "Encode"),
    state=tk.DISABLED,
    underline=0,
)

menu_file.add_command(
    accelerator=Hotkey.DECODE,
    command=lambda: root.event_generate(VEvent.DECODE),
    compound=tk.LEFT,
    image=IMAGE_DECODE,
    label=(MENU_ITEM_INDEX_DECODE := "Decode"),
    state=tk.DISABLED,
    underline=0,
)

menu_file.add_separator()

menu_file.add_command(
    accelerator=Hotkey.PREFERENCES,
    command=lambda: root.event_generate(VEvent.PREFERENCES),
    compound=tk.LEFT,
    image=IMAGE_PREFERENCES,
    label="Preferences",
    state=tk.NORMAL,
    underline=0,
)

root.bind(VEvent.PREFERENCES, preferences)

menu_file.add_command(
    command=properties,
    label="Image Properties",
    state=tk.NORMAL,
    underline=7,
)

menu_file.add_separator()

menu_file.add_command(
    accelerator=Hotkey.EXIT,
    command=lambda: root.event_generate(VEvent.EXIT),
    label="Exit",
    state=tk.NORMAL,
    underline=1,
)

root.bind(VEvent.EXIT, close)

##############
# Menu: Edit #
##############
menu_edit = tk.Menu(menu, tearoff=False)

menu.add_cascade(label="Edit", menu=menu_edit, state=tk.NORMAL, underline=0)

IMAGE_UNDO = tk.PhotoImage(data=IMAGE_DATA_UNDO)
IMAGE_REDO = tk.PhotoImage(data=IMAGE_DATA_REDO)
IMAGE_CUT = tk.PhotoImage(data=IMAGE_DATA_CUT)
IMAGE_COPY = tk.PhotoImage(data=IMAGE_DATA_COPY)
IMAGE_PASTE = tk.PhotoImage(data=IMAGE_DATA_PASTE)

# Delete all the defaults...
root.event_delete(VEvent.UNDO)
root.event_delete(VEvent.REDO)
root.event_delete(VEvent.CUT)
root.event_delete(VEvent.COPY)
root.event_delete(VEvent.PASTE)

# ...then add new ones
root.event_add(VEvent.UNDO, *SEQUENCE_UNDO)
root.event_add(VEvent.REDO, *SEQUENCE_REDO)
root.event_add(VEvent.CUT, *SEQUENCE_CUT)
root.event_add(VEvent.COPY, *SEQUENCE_COPY)
root.event_add(VEvent.PASTE, *SEQUENCE_PASTE)

menu_edit.add_command(
    accelerator=Hotkey.UNDO,
    command=lambda: manipulate(VEvent.UNDO),
    compound=tk.LEFT,
    image=IMAGE_UNDO,
    label=(MENU_ITEM_INDEX_UNDO := "Undo"),
    state=tk.DISABLED,
    underline=0,
)

menu_edit.add_command(
    accelerator=Hotkey.REDO,
    command=lambda: manipulate(VEvent.REDO),
    compound=tk.LEFT,
    image=IMAGE_REDO,
    label=(MENU_ITEM_INDEX_REDO := "Redo"),
    state=tk.DISABLED,
    underline=0,
)

menu_edit.add_separator()

menu_edit.add_command(
    accelerator=Hotkey.CUT,
    command=lambda: manipulate(VEvent.CUT),
    compound=tk.LEFT,
    image=IMAGE_CUT,
    label=(MENU_ITEM_INDEX_CUT := "Cut"),
    state=tk.DISABLED,
    underline=2,
)

menu_edit.add_command(
    accelerator=Hotkey.COPY,
    command=lambda: manipulate(VEvent.COPY),
    compound=tk.LEFT,
    image=IMAGE_COPY,
    label=(MENU_ITEM_INDEX_COPY := "Copy"),
    state=tk.DISABLED,
    underline=0,
)

menu_edit.add_command(
    accelerator=Hotkey.PASTE,
    command=lambda: manipulate(VEvent.PASTE),
    compound=tk.LEFT,
    image=IMAGE_PASTE,
    label=(MENU_ITEM_INDEX_PASTE := "Paste"),
    state=tk.DISABLED,
    underline=0,
)

################
# Menu: Window #
################
menu_window = tk.Menu(menu, tearoff=False)

menu.add_cascade(label="Window", menu=menu_window, state=tk.NORMAL, underline=0)

IMAGE_RESET = tk.PhotoImage(data=IMAGE_DATA_RESET)

menu_window.add_checkbutton(
    command=always,
    label="Always on Top",
    state=tk.NORMAL,
    underline=7,
)

menu_window.add_checkbutton(
    command=transparent,
    label="Transparent",
    state=tk.NORMAL,
    underline=0,
)

menu_window.add_separator()

menu_window.add_command(
    command=lambda: root.wm_geometry(GEOMETRY),
    compound=tk.LEFT,
    image=IMAGE_RESET,
    label="Reset",
    state=tk.NORMAL,
    underline=0,
)

##############
# Menu: Help #
##############
menu_help = tk.Menu(menu, tearoff=False)

menu.add_cascade(label="Help", menu=menu_help, state=tk.NORMAL, underline=0)

IMAGE_ABOUT = tk.PhotoImage(data=IMAGE_DATA_ABOUT)

menu_help.add_command(
    command=lambda: mb.showinfo(message=sten.VERSION),
    compound=tk.LEFT,
    image=IMAGE_ABOUT,
    label="About",
    state=tk.NORMAL,
    underline=0,
)

#########
# Frame #
#########
frame = tk.Frame(
    root,
    bd=Border.NONE,
    bg=Color.BLACK,
    relief=tk.FLAT,
)

frame.grid_propagate(True)

frame.grid_rowconfigure(index=0, weight=0)
frame.grid_rowconfigure(index=1, weight=0)
frame.grid_rowconfigure(index=2, weight=0)
frame.grid_rowconfigure(index=3, weight=1)
frame.grid_columnconfigure(index=0, weight=0)
frame.grid_columnconfigure(index=1, weight=1)

frame.pack_configure(
    expand=True, fill=tk.BOTH, side=tk.TOP
)

################
# Frame: Stego #
################
frame_stego = tk.Frame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    relief=tk.RIDGE,
)

frame_stego.pack_propagate(True)

frame_stego.grid_configure(
    row=0, column=0, padx=PX, pady=PY, sticky=tk.NSEW
)

##################
# Button: Encode #
##################
button_encode = tk.Button(
    frame_stego,
    activebackground=Color.WHITE,
    anchor=tk.CENTER,
    bd=Border.WIDE,
    bg=Color.WHITE,
    command=lambda: root.event_generate(VEvent.ENCODE),
    compound=tk.LEFT,
    fg=Color.BLACK,
    image=IMAGE_ENCODE,
    relief=tk.FLAT,
    state=tk.DISABLED,
    takefocus=True,
    text="Encode",
)

button_encode.pack_configure(
    expand=True, fill=tk.BOTH, padx=PX, pady=PY, side=tk.LEFT
)

##################
# Button: Decode #
##################
button_decode = tk.Button(
    frame_stego,
    activebackground=Color.WHITE,
    anchor=tk.CENTER,
    bd=Border.WIDE,
    bg=Color.WHITE,
    command=lambda: root.event_generate(VEvent.DECODE),
    compound=tk.LEFT,
    fg=Color.BLACK,
    image=IMAGE_DECODE,
    relief=tk.FLAT,
    state=tk.DISABLED,
    takefocus=True,
    text="Decode",
)

button_decode.pack_configure(
    expand=True, fill=tk.BOTH, padx=PX, pady=PY, side=tk.LEFT
)

###############
# Frame: Info #
###############
frame_info = tk.Frame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    relief=tk.RIDGE,
)

frame_info.grid_propagate(True)

frame_info.grid_rowconfigure(index=0, weight=1)
frame_info.grid_rowconfigure(index=1, weight=1)
frame_info.grid_columnconfigure(index=0, weight=0)
frame_info.grid_columnconfigure(index=1, weight=1)
frame_info.grid_columnconfigure(index=2, weight=0)

frame_info.grid_configure(
    row=0, column=1, padx=PX, pady=PY, sticky=tk.NSEW
)

#######################
# Opened File Section #
#######################
tk.Label(
    frame_info,
    anchor=tk.CENTER,
    bd=Border.NONE,
    bg=Color.BLACK,
    fg=Color.WHITE,
    relief=tk.FLAT,
    state=tk.NORMAL,
    takefocus=False,
    text="Opened",
).grid_configure(row=0, column=0, padx=PX, pady=PY, sticky=tk.NSEW)

tk.Entry(
    frame_info,
    bd=Border.NONE,
    fg=Color.BLACK,
    readonlybackground=Color.BUTTON,
    relief=tk.FLAT,
    state="readonly",
    takefocus=False,
    textvariable=(Var_opened := tk.StringVar()),
).grid_configure(row=0, column=1, ipady=IY, padx=PX, pady=PY, sticky=tk.NSEW)

button_open = tk.Button(
    frame_info,
    activebackground=Color.WHITE,
    anchor=tk.CENTER,
    bd=Border.WIDE,
    bg=Color.WHITE,
    command=lambda: root.event_generate(VEvent.OPEN_FILE),
    compound=tk.LEFT,
    fg=Color.BLACK,
    image=IMAGE_OPEN_FILE,
    relief=tk.FLAT,
    state=tk.NORMAL,
    takefocus=True,
)

button_open.grid_configure(
    row=0, column=2, ipadx=IX, padx=PX, pady=PY, sticky=tk.NSEW
)

#######################
# Output File Section #
#######################
tk.Label(
    frame_info,
    anchor=tk.CENTER,
    bd=Border.NONE,
    bg=Color.BLACK,
    fg=Color.WHITE,
    relief=tk.FLAT,
    state=tk.NORMAL,
    takefocus=False,
    text="Output",
).grid_configure(row=1, column=0, padx=PX, pady=PY, sticky=tk.NSEW)

tk.Entry(
    frame_info,
    bd=Border.NONE,
    fg=Color.BLACK,
    readonlybackground=Color.BUTTON,
    relief=tk.FLAT,
    state="readonly",
    takefocus=False,
    textvariable=(Var_output := tk.StringVar()),
).grid_configure(row=1, column=1, ipady=IY, padx=PX, pady=PY, sticky=tk.NSEW)

button_show = tk.Button(
    frame_info,
    activebackground=Color.WHITE,
    anchor=tk.CENTER,
    bd=Border.WIDE,
    bg=Color.WHITE,
    command=showfile,
    compound=tk.LEFT,
    fg=Color.BLACK,
    image=IMAGE_SHOW_FILE,
    relief=tk.FLAT,
    state=tk.DISABLED,
    takefocus=True,
)

button_show.grid_configure(
    row=1, column=2, ipadx=IX, padx=PX, pady=PY, sticky=tk.NSEW
)

###############
# Frame: PRNG #
###############
frame_prng = tk.LabelFrame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    fg=Color.WHITE,
    labelanchor=tk.S,
    relief=tk.RIDGE,
    text="PRNG",
)

frame_prng.pack_propagate(True)

frame_prng.grid_configure(
    row=1, column=0, padx=PX, pady=PY, sticky=tk.NSEW
)

###############
# Entry: PRNG #
###############
entry_prng = tk.Entry(
    frame_prng,
    bd=Border.NONE,
    bg=Color.WHITE,
    disabledbackground=Color.BUTTON,
    fg=Color.BLACK,
    relief=tk.FLAT,
    show=ENTRY_SHOW_CHAR,
    state=tk.DISABLED,
    takefocus=True,
)

entry_prng.bind(VEvent.PASTE, lambda e: "break")

entry_prng.pack_configure(
    expand=True, fill=tk.BOTH, ipady=IY, padx=PX, pady=PY, side=tk.TOP
)

#################
# Frame: Crypto #
#################
frame_crypto = tk.LabelFrame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    fg=Color.WHITE,
    labelanchor=tk.S,
    relief=tk.RIDGE,
    text="Encryption",
)

frame_crypto.pack_propagate(True)

frame_crypto.grid_configure(
    row=2, column=0, padx=PX, pady=PY, sticky=tk.NSEW
)

#####################
# Combobox: Ciphers #
#####################
combobox_ciphers = ttk.Combobox(
    frame_crypto,
    background=Color.WHITE,
    foreground=Color.BLACK,
    state=tk.DISABLED,
    takefocus=True,
    values=tuple(ciphers),
)

combobox_ciphers.current(1)

combobox_ciphers.pack_configure(
    expand=True, fill=tk.BOTH, ipady=IY, padx=PX, pady=PY, side=tk.TOP
)

##############
# Entry: Key #
##############
nv = {
    name: (root.register(cipher.validate), *cipher.code)
    for name, cipher in ciphers.items()
}

entry_key = tk.Entry(
    frame_crypto,
    bd=Border.NONE,
    bg=Color.WHITE,
    disabledbackground=Color.BUTTON,
    fg=Color.BLACK,
    relief=tk.FLAT,
    show=ENTRY_SHOW_CHAR,
    state=tk.DISABLED,
    takefocus=True,
    validate="key",
    vcmd=nv[combobox_ciphers.get()],
)

entry_key.bind(VEvent.PASTE, lambda e: "break")

entry_key.pack_configure(
    expand=True, fill=tk.BOTH, ipady=IY, padx=PX, pady=PY, side=tk.TOP
)

##############
# Frame: LSB #
##############
frame_lsb = tk.LabelFrame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    fg=Color.WHITE,
    labelanchor=tk.S,
    relief=tk.RIDGE,
    text="LSB",
)

frame_lsb.pack_propagate(True)

frame_lsb.grid_configure(
    row=3, column=0, padx=PX, pady=PY, sticky=tk.NSEW
)

##############
# LSB Scales #
##############
scales = [
    tk.Scale(frame_lsb, fg=Color.BLACK, from_=B, to=0, troughcolor=color)
    for color in (Color.RED, Color.GREEN, Color.BLUE)
]

for scale in scales:
    scale.set(1)  # <-- Do not change the position of this line!

    scale.configure(
        bd=Border.THIN,
        relief=tk.FLAT,
        sliderlength=50,
        sliderrelief=tk.RAISED,
        state=tk.DISABLED,
        takefocus=True,
    )

    scale.pack_configure(
        expand=True, fill=tk.BOTH, padx=PX, pady=PY, side=tk.LEFT
    )

###################
# Frame: Notebook #
###################
mapping = {"used": 0, "left": 0, "limit": 0}

info = string.Template("${used}+${left}=${limit}")

frame_book = tk.LabelFrame(
    frame,
    bd=Border.THIN,
    bg=Color.BLACK,
    fg=Color.WHITE,
    labelanchor=tk.SE,
    relief=tk.RIDGE,
    text=info.substitute(mapping),
)

frame_book.pack_propagate(True)

frame_book.grid_configure(
    row=1, column=1, rowspan=3, padx=PX, pady=PY, sticky=tk.NSEW
)

###################
# Notebook: Stego #
###################
tabs = {}

notebook_stego = ttk.Notebook(
    frame_book,
    takefocus=True,
)

notebook_stego.pack_configure(
    expand=True, fill=tk.BOTH, padx=PX, pady=PY, side=tk.TOP
)

for title in ["message", "decoded"]:
    tab = ScrolledText(
        notebook_stego,
        bd=Border.NONE,
        bg=Color.BUTTON,
        fg=Color.BLACK,
        relief=tk.FLAT,
        state=tk.DISABLED,
        tabs=1,
        takefocus=False,
        undo=True,
        wrap="char",
    )

    tab.pack_configure(
        expand=True, fill=tk.BOTH, padx=PX, pady=PY, side=tk.TOP
    )

    notebook_stego.add(
        tab,
        state=tk.DISABLED,
        sticky=tk.NSEW,
        text=title.capitalize(),
    )

    tabs.update({title: tab})


def start() -> None:
    """Start the program."""
    root.mainloop()


def main() -> None:
    """Entry point."""
    warnings.simplefilter("error", DecompressionBombWarning)

    schedule(250)

    start()


if __name__ == "__main__":
    main()
