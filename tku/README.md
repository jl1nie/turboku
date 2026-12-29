# TurboKu (`tku`)

[日本語](../docs/ja/tku.md)

A screen for writing ku source, compiling it on the spot and running it. After Turbo Pascal, it has a menu at the top, an editing window in the middle, messages below, and a line of keys at the bottom. It is written in ku and runs on FUZIX.

```
   File   Edit   Search   Run   Compile   Options   Help              TurboKu
┌─ hello.ku ───────────────────────────────────────────────────────────────────┐
│use con                                                                       │
│                                                                              │
│fn twice(n: u16) -> u16 { return n + n }                                      │
│fn main() {                                                                   │
│    let a = twice("abc")                                                      │
│    print("{a}\n")                                                            │
│}                                                                             │
└─── 5:1 ──────────────────────────────────────────────────────────────────────┘
┌─ Messages ───────────────────────────────────────────────────────────────────┐
│ hello.ku:5: expected u16, found *u8                                          │
└──────────────────────────────────────────────────────────────────────────────┘
F1 Help  F2 Save  F3 Open  F8 Next  F9 Compile  F4 Run  F10 Menu  Alt+X Exit
```

(The window has 15 lines and the messages 3; it is shortened here.)

## Starting

```
tku [-L FOLDER] [FILE.ku]
```

`FOLDER` is where the compiler made by `ku kit` is, `/usr/lib/ku` if not given. To make the `tku` for FUZIX, run `ku build --size --no-inline` in this folder; it is then at `build/tku`.

At the start a window in the middle shows its name and version, what it is, and the author (JL1NIE). The first key removes it and also does what it normally does. About TurboKu in the Help menu shows the same window.

It can be tried in a terminal on a PC too (Linux and macOS, where there is `stty`). It imitates the calls of FUZIX and runs the same program. Only files inside the current folder, and inside the nearest folder that contains the dependencies in `ku.toml`, can be seen. The first time takes a few seconds because the compiler is prepared.

```
cargo run --release --bin tku hello.ku
```

## Projects

Started in a folder with a `ku.toml`, it works on the whole project.

- F9 compiles everything, including the dependencies in `ku.toml`, whichever file you are looking at. The result is `build/NAME`, and Ctrl+F9 runs it.
- If a mistake is in another file, even one in the folder of a dependency, that file is opened at the line. It is the same for a mistake in `ku.toml`.
- F3 starts from the `src` folder. Folders have a `/` at the end of the name; Enter goes in, `../` goes up.
- With a name in Primary file in the Options menu, that one file is compiled in place of the project. Empty it to go back.

`tku` itself can be compiled by pressing F9 in the `tku` folder.

## The instructions beside the text

F11 compiles and splits the window: the text is on the left, and on the right are the instructions that were made of it. Move the cursor on the left, and the right shows those of that line, in reverse. On a Mac, F11 may belong to the system ("Show Desktop"): `^K L` does the same.

```
┌─ a.ku ───────────────────────────────┐┌─ Instructions ───────────────────────┐
│fn twice(n: u16) -> u16 {             ││; a.ku:4                              │
│    return n + n                      ││0135  5  ldd   ,s                     │
│}                                     ││0137  6  addd  ,s                     │
└─── 4:1 ──────────────────────────────┘└──────────────────────────────────────┘
```

- Where no statement begins, it is the last one before it.
- After a change press F9: until then the lines are those of the last time.
- The number behind the address is how many cycles the instruction takes (`5/6`: 6 when it jumps). `jsr` is the call alone.
- With `-O2` some lines have no instructions of their own, as their work was put elsewhere or is not needed.
- Up to 360 statements of a file are found. What is shown is in `NAME.lst`, which `ku -S` writes.

## Stopping a program

F7 and F8 run the program one statement at a time. The line where it waits is shown in reverse, and with F11 the right side shows its instructions.

| Key | What it does |
|---|---|
| F8 | To the next statement of this function, or of the one that called it |
| F7 | To the next statement, also inside a function that is called |
| Ctrl+F8, `^K P` | The program stops at the line of the cursor. Again to take that away. There can be 8, and a `■` in the frame marks them |
| F4 | Without any of them, run as always. With one, run up to it, and go on from there |
| Alt+F5, F12 | What the program wrote until now |
| Ctrl+F2, `^K E` | End the program |

- F7 and F8 start the program when none waits. While the last compile left mistakes, they go to these instead.
- It is the same program that F4 and F9 make, at the level of the options menu. With "Fast to compile" the steps follow the text line by line. At the other levels the order may be another one, and a line whose work was put elsewhere is passed over.
- The library is not entered: its functions run through.
- It stops where a statement begins. That is once for the head of a `while`, before its first turn. On a line where nothing begins it cannot stop, and in a few others neither, such as a `return` with nothing else to do; `tku` says so.
- When a step reads keys, the screen stays that of `tku`, and what the program asks does not show. For such a part put a stop behind it and press F4.
- What you change while it waits counts from the next compile. F9 ends the program first.
- The values of variables cannot be seen yet.

## Keys

`^` is Ctrl. `^K B` is Ctrl+K, then B.

| Key | What it does |
|---|---|
| F9 | Save and compile. If there is a mistake, go to its line |
| F8, F7 | Next mistake, previous mistake. Opens another file if it is there. Without mistakes: one step, see above |
| F4, Ctrl+F9 | Run. If something changed, save and compile first. While it runs, Ctrl+C stops it |
| Alt+F5, F12 | What the program wrote (the last 1KB) |
| F2, F3 | Save, open |
| F6 | Back to the file you looked at before |
| F11, `^K L` | The instructions of the program beside the text. Again to go back |
| F5 | Hide the messages and enlarge the window. Again to go back |
| F10, Alt+first letter | Menu |
| F1 | List of keys |
| Alt+X | End |

| Move | Key |
|---|---|
| By one | Arrows, `^S` `^D` `^E` `^X` |
| By a word | `^A` `^F`, Ctrl+left and right |
| To the ends of the line | Home (the first character; again for the left edge), End, `^Q S` `^Q D` |
| By a screen | PgUp, PgDn, `^R` `^C` |
| Only the screen | `^W` `^Z` |
| To the top and bottom of the window | `^Q E` `^Q X` |
| To the start and end of the text | `^Q R` `^Q C`, Ctrl+Home, Ctrl+End |
| To a line number | `^Q G` |

| Edit | Key |
|---|---|
| Delete one character | BackSpace, Del, `^G` |
| Delete a word, a line, to the end of the line | `^T`, `^Y`, `^Q Y` |
| Correct the indentation (the whole block, or this line) | `^B` |
| Undo | `^U` |
| Switch between overwriting and inserting | Ins, `^V` |
| Find, again, replace | `^Q F`, `^L`, `^Q A` |
| Start and end of a block | `^K B` `^K K` |
| Copy, move, delete, hide the block | `^K C` `^K V` `^K Y` `^K H` |
| Read a block from a file, write it to one | `^K R` `^K W` |
| Save, save and end | `^K S` or `^K D`, `^K X` |

- Enter indents as much as the line before. If a `{`, `(` or `[` is still open, 4 deeper. A closing bracket typed at the start of a line moves to the depth of the line that opened it. Brackets in strings, characters and comments are not counted.
- `^B` corrects the current line to the depth decided by the brackets and goes on to the next. If a block is visible, all of it is corrected. It is meant for source copied from elsewhere. A whole source of 15KB takes 8.24 million cycles.
- Tab inserts spaces up to the next multiple of 4, and BackSpace within the indentation goes back 4 at a time.
- Undo remembers up to 1KB of changes. A larger deletion cannot be undone.
- To write a program of several files without a `ku.toml`, put the name of the file with `main` in Primary file in the Options menu. F9 then compiles that, whichever file you are looking at.

## Menus

| | Contents |
|---|---|
| File | New text, open, save, save under another name, previous file, end |
| Edit | Undo, indentation, blocks |
| Search | Find, replace, go to a line |
| Run | Compile and run, arguments to pass, the screen of the program |
| Compile | Compile, next mistake, previous mistake |
| Options | How to compile (`-O0`, `-O1`, `-O2`; `*` marks the current one), Primary file, size of the window, Save options |
| Help | List of keys |

Open one with Alt+first letter, and choose with the arrows and Enter, or with the first letter of an item. If several items have the same first letter, each press moves to the next.

The way to compile is `-O0` at first (it compiles fastest). Save options writes the way to compile, the Primary file and the arguments to `tku.cfg` in the folder where it was started, and they are used from the next time on.

## The terminal

- 80 columns and 24 lines of a VT100. No colours, only reverse. Long blanks are erased with `ESC [ n X` and not by writing spaces (the VT100 does not have it; the VT220, xterm and `nano6809` do). It also uses the commands that move part of the lines (`ESC [ top ; bottom r`, `ESC D`, `ESC M`).
- The lines of the frames are sent as the characters of code page 437 (`0xC4` `0xB3` `0xDA` `0xBF` `0xC0` `0xD9`).
- Arrows and function keys are received as the codes that xterm sends (`ESC [ A`; F9 is `ESC [ 2 0 ~`, Ctrl+F9 `ESC [ 2 0 ; 5 ~`, Alt+X `ESC x`). On a terminal that cannot send function keys with Ctrl or Alt, use F4, F12, `^K P` and `^K E`. 127 normally works as BackSpace, and as Del when `erase` in `stty` is `^H` (FUZIX's initial setting). 8 is always BackSpace. If an ESC comes alone and nothing follows for 0.1 seconds, it is taken as the Esc key.

## Size and speed

The program is about 36KB and its variables 7KB. A text of up to about 12KB is held in memory whole. Measured with a text of 20KB with 55 characters per line (without the time for reading and writing the disk):

| What | Cycles | Bytes sent to the terminal |
|---|---|---|
| Type one character | 17,000 | 45 |
| Enter | 44,000 | 193 |
| One line down | 14,000 | 36 |
| One screen down | 410,000 | 976 |
| Jump to the end | 720,000 | 1,137 |
| Jump from the end to the start and type one character | 320,000 | 100 |
| Jump from start to end in a text of 100KB | 8,980,000 | 1,137 |

The text is held in one piece with a gap where it is being edited. Only when editing somewhere far away does it take time to move the gap.

## Large files

Files that do not fit in memory can be opened and edited too (line numbers go up to 65,535). What is in memory is a part around the cursor, exchanged 8KB at a time as you get near its edge. The parts outside are kept in `tkuNUMBER.a` and `tkuNUMBER.b` in the folder where it was started, and deleted at the end. The part further on that has not been read yet is read from the original file.

- Saving writes a complete new file first and then puts it in the place of the original. The disk needs free space of about twice the size of the file.
- A block can be used only while all of it is in memory. When you move far away and part of it goes out, it is hidden.
- Only changes to the part in memory can be undone.
- While you are editing, no other program may change the original file.

To compile, `tku` starts `ku` as a separate program and receives what it writes through a pipe. The text stays in memory meanwhile.

## The parts

| File | Contents |
|---|---|
| `src/main.ku` | The keys typed, and what they do |
| `src/text.ku` | The text in memory, undo |
| `src/pages.ku` | The files of the text, and the parts that do not fit in memory |
| `src/files.ku` | The contents of folders, and file names |
| `src/indent.ku` | Indentation decided by brackets |
| `src/options.ku` | `tku.cfg` |
| `src/view.ku` | The editing window. Rewrites only what changed |
| `src/box.ku` | The boxes in the middle |
| `src/menu.ku` | The menus and the line of keys |
| `src/build.ku` | Compiling, running, messages |
| `term` `tty` `proc` `os` (`targets/fuzix`) | The terminal, other programs, files. From the standard library |

`tests/tku.rs` types keys and looks at the screen and the files. It also goes on typing keys chosen at random and checks that the text, the cursor and every line of the screen agree with what was calculated separately. `KU_TKU=FILE` tests a `tku` made in another way in the same manner.
