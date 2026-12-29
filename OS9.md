# Running on OS-9 Level 2

[日本語](docs/ja/OS9.md)

Way A below **is built and runs** (2026-12-28), on NitrOS-9 Level 2 for the Multicomp: `ku`, `tku` and the programs that ku makes, with the same executables as on FUZIX. The stand is `targets/os9/kur.s`. Section 6 has what was checked and how to make a disk, section 7 what does not work. Other machines, such as a CoCo 3, have not been tried.

## 1. The decision: two ways to do it

| | A. Run the FUZIX executables as they are | B. Produce ordinary OS-9 modules |
|---|---|---|
| How | A small module (the "stand" below) reads the executable to address `$0100` and translates the calls of FUZIX to those of OS-9 | The compiler produces position-independent code and variables counted from U |
| Compiler | Not changed | ku-gen, ku-gen2, ku-link, the generator of the Rust version, and the instructions of the parts all change |
| The files made | The same for both OSes | For OS-9 only |
| Speed of calculation | As on FUZIX | Slower. Each read or write of a variable takes a few cycles more, and U can no longer hold a variable |
| Size | The same | About 1KB more is expected for `ku-parse` (about 700 instructions use an address directly and about 300 use one as a value, and each gets about one byte longer). The loss of U comes on top |
| Memory | 56KB of data + 8KB for the stand (shared among processes) | The program part can be shared among processes |
| How much it feels like OS-9 | One stand module is needed for each name typed in the shell | Can be put in `CMDS` as it is |

**A was chosen and built.** Both ku and tku run without being made again, and every optimization works on both OSes. B is needed when programs made with ku are to be distributed without the stand. A is not wasted even then (the compiler itself can stay with A).

What follows is about A. B has not been built.

## 2. Why it works

1. **The data area starts at address 0.** In Level 2 every process has a space of 64KB. `F$Fork` and `F$Chain` first put the module in the highest free 8KB block, then take the data area from address 0 up. If the module is within 8KB, the data area can have 7 blocks, the 56KB from `$0000` to `$DFFF`.
2. **It is the same layout as FUZIX.** The 6809 version of FUZIX loads from `$0100` and uses up to `$E000`. Code that uses addresses directly runs correctly as it is.
3. **A process can receive `swi`.** OS-9's calls are `swi2`. Where `swi` goes can be set per process (`F$SSWI`, A=1), and once set, the kernel just jumps there and does nothing else. Programs in ku use `swi` for the calls of FUZIX.

```
$0000  the stand's variables and stack (256 bytes; ku programs do not use them)
$0100  the executable: instructions, variables, the area taken by brk
       ...
$DFFF  the stack, and above it the argument strings
$E000  the stand's module (3.6KB; blocks are 8KB)
$FE00  the area common to the kernel
```

- The stand's variables can be at `$0000` because ku does not use the direct page. If that changes, it has to be shared with the stand.
- The limit for the end of an executable is `$DC00`, the same as on FUZIX.
- One process uses 56KB of physical memory. Compiling from inside tku takes two of them, 112KB, plus the 8KB of the stand.

## 3. The stand module

A small position-independent module in assembly, 3.6KB.

- Its type is `Prgrm+Objct`, reentrant. The size of the data (`M$Mem`) is `$E000`, which includes the stack and the arguments.
- Values on entry: U is the start of the data area (0), DP is 0, X is the argument string, D its length, Y the end of the data area.

### Start-up

1. Move the stack to the page at `$0000`.
2. Decide what to run. If the module's name is `kur`, the first argument is the executable; otherwise it is the module's own name under `/dd/lib/ku/`.
3. Split the argument string (which ends in CR) at spaces, and build the same form as FUZIX (count, address table, environment) at the top of the stack. Words between `"` stay together.
4. Open the executable, check the `$80A8` at its start and the size, read it to `$0100` (its address goes into Y, for programs from GCC that move themselves), and fill the variables with 0.
5. Point `swi` at itself with `F$SSWI` and jump to `$0110`.

### Where things go

| What | Where |
|---|---|
| The modules `ku`, `tku` and `kur` (the same inside, only the names differ) | `/dd/CMDS` |
| Everything made by `ku kit`, the executable of `tku`, and `kur` once more, for the next section | `/dd/lib/ku` |

- The stand turns a name that starts with `/usr/` into one with `/dd/`, for as long as the call takes. OS-9 takes `./` and `..` as they are.
- A program you made yourself is a command of its own (next section). `kur hello arguments` runs it too. One from GCC for FUZIX runs, too, if the calls below are enough for it.

### A program and `kur` in one file

Under OS-9 `ku` and `tku` put `kur` in front of every program that they make. The file is one module of OS-9 with the name of the program, and needs nothing else: neither `kur` nor the compiler has to be on the disk where it runs.

- **Starting it:** the shell looks for commands in `/dd/CMDS`. `ku -o /dd/CMDS/hello hello.ku` puts it there, and `hello` starts it. Anywhere else the shell wants the whole name, `/d1/examples/hello`; `./hello` does not work.
- **The other form:** `ku -k`, or in `tku` Options, "One file with kur", makes the executable for FUZIX alone. FUZIX itself only takes this one.
- **How `ku` knows where it is:** by the file `kur` in the folder of the compiler. The disk for FUZIX does not have it, so `ku` makes there what it always made.
- **Memory:** `kur` copies the program from the module to `$0100`, so the speed is the same. The module takes blocks of 8KB from the top, and what is left for the program is less than with `kur`: 56KB up to a program of about 4KB, 48KB up to 12KB, 40KB up to 20KB. When the program and its variables do not fit, `ku` says so and makes the other form, which `kur` runs. A program that asks for memory while it runs can find less than with `kur NAME`.
- A program that starts others with `fork` and `execve` still needs `kur` in `/dd/CMDS`, for those.

`ku-link` makes the module: `kur` with another header, the program, the name, and the check over all of it (24 bits). `own.` in `kur` begins with 0 then, and says where the program is. `kur` and `tku` also run such a file; they skip the first part of it.

## 4. How the calls correspond

The stand answers these 23 calls: all that the standard library uses.

| FUZIX | OS-9 | What to watch |
|---|---|---|
| 0 `_exit` | `F$Exit` | |
| 1 `open` | `I$Open`, `I$Create` | To make a file anew, try `I$Create` first; on `E$CEF`, `I$Open` and set `SS.Size` to 0. For a folder, add `DIR.` to the mode |
| 2 `close` | `I$Close` | |
| 3 `rename` | None | Look up where the entry of the file is (`SS.Opt`), delete what has the new name, and write the new name into the folder. Only within one folder; otherwise error 18 |
| 6 `unlink` | `I$Delete` | |
| 7 `read` | `I$Read`, `I$ReadLn` | Section 5 |
| 8 `write` | `I$Write` | On a terminal in line mode, put a CR before each LF |
| 9 `lseek` | `I$Seek` | From the present position, use `SS.Pos`; from the end, `SS.Size` |
| 13 `chmod` | `SS.Attr` | |
| 15 `stat` | `SS.FD` | Rights, size, links and the time of the last change |
| 17 `dup`, 36 `dup2` | `I$Dup` | The stand has a table of numbers (16) |
| 18 `getpid` | `F$ID` | |
| 23 `execve` | None | The stand reads the next executable within the same process. `F$Chain` is not needed |
| 29 `ioctl` | `SS.Opt` | Section 5 |
| 30 `brk`, 31 `sbrk` | None | The stand counts, up to 512 bytes below the stack |
| 32 `fork` | `F$Fork` | Section 5 |
| 35 `signal` | `F$Icpt` | Section 5 |
| 40 `pipe` | `I$Open "/pipe"`, `I$Dup` | One path is used under two numbers |
| 42 `times` | `F$CpyMem`, `F$Time` | OS-9 does not count the time of each process, so the clock's time is given as the program's, and 0 as the system's. Its ticks of 1/50 s are only in the system's memory; without `F$CpyMem` there are whole seconds |
| 51 `mkdir` | `I$MakDir` | |
| 55 `waitpid` | `F$Wait` | The exit value comes in B. When ended by a signal its number comes in the same place, so the two cannot be told apart |

Only the common error numbers are translated: 216→2 (not there), 214→13 (not permitted), 218→17 (already there), 248→28 (full), 226→10 (no child). 211 (end of file) becomes "0 bytes were read".

### How the stand works inside

When it arrives at the destination of a `swi`, S points at the 12 bytes the `swi` pushed (CC, A, B, DP, X, Y, U, PC). Interrupts are off, and the contents of the other registers are not defined.

1. Set DP to 0 and allow interrupts. Change S to its own stack. The stack the kernel uses at every `swi2` then also stays within the page at `$0000`.
2. Look up the pushed D in a table as the number, and make the call with X and the remaining values above the return address.
3. Write the error number (0 if none) into the pushed D and the value into X, and return with `rti`.

## 5. What does not fit as it is

### `fork` and `execve`

OS-9 has no call that copies the present process. The compiler of ku only moves from stage to stage with `execve`, so it has no trouble. The trouble is with tku: after a `fork`, the child does `dup2` and `close`, and then `execve`.

Only this fixed pattern is supported, as follows. tku does not change.

1. At `fork`, save the stack to be returned to (about 128 bytes) and the table of numbers, and answer "you are the child" (return 0).
2. The `dup2`, `close` and `signal` that follow change only the copy of the table.
3. When `execve` comes, swap paths 0, 1 and 2 as the table says, start a stand (`kur`) with `F$Fork`, and swap them back. Restore the stack and the table and return the number of the child, as the continuation of the `fork`.
4. The `_exit` after a failed `execve` is treated as if there had been a child that ended with that value.

`F$Fork` gives the child only paths 0, 1 and 2 of the parent. The swapping relies on the lowest free number being used (`I$Dup`).

The debugger of tku gives its child a pipe as 3 as well. The stand then passes that one as path 2, and says so to the next stand with a 1 in place of the first 0 of the words. For the program there, 3 is path 2, and 2 is another number for path 1. So its error output goes where its output goes; with tku that is one pipe anyway.

For `ku-debug`, `kur` has one more call, 243: `swi3` goes to X from now on (`F$SSWI`, A=3). FUZIX does not have it and says 38, and `ku-debug` then writes the vector at `$FFF2` itself.

### The terminal

- **Reading one character at a time (while editing in tku):** when `ioctl` says "leave line mode", set everything from `PD.UPC` on in the 32 bytes of `SS.Opt` to 0: echo, automatic line feed, stopping at each page, interrupt characters and so on. Keep the original values and write them back at "return to line mode".
- **Reading with a wait of 0.1 seconds:** `I$Read` does not return until it has as many as were asked for. Look with `SS.Ready` how many have arrived; if none, `F$Sleep` 2 ticks at a time (with 1 it does not wait at all) for about 0.2 seconds in all. If there are some, read just that many.
- **In line mode:** read with `I$ReadLn` and replace the CR at the end by LF.
- Whether it is a terminal is shown by the first byte of `SS.Opt` (0 terminal, 1 disk, 2 pipe).
- Line-drawing characters and function keys need a driver that passes 8 bits unchanged.

### Pipes

- When all writers have closed it, the reader gets `E$EOF`. This matches how tku reads.
- `I$Read` waits on a pipe, too, until it has as many as were asked for or there are no writers left. tku reads 64 bytes at a time, so the output of a program would not appear on the screen until 64 bytes had gathered. `SS.Ready` of a pipe does not give the count, so the stand reads from a pipe one byte at a time and returns it.

### Ctrl+C

When the interrupt character arrives, a terminal sends a signal to **the process that used the terminal last**. The output of a program run from tku goes through a pipe and tku writes to the screen, so the signal may come to tku and not to the program. If the stand has been told by `signal` to ignore it and a child is running, it passes it on to the child with `F$Send`.

When a signal arrives, a waiting `I$Read` or `F$Sleep` also returns early. The stand makes the same call again.

### Line ends in files

In OS-9 texts, lines end in CR. The sources of ku have LF. `ku-lex` skips CR as a space, so a text with only CR looks like a single line.

Only for files whose name ends in `.ku` or `.toml`, the stand changes CR to LF when reading and LF to CR when writing. One character replaces one, so neither lengths nor positions change. OS-9's `list` and other editors can read them as they are. Files brought from FUZIX, with lines ending in LF, can be read too.

### Folders

A folder in OS-9 is a sequence of 32-byte records: 29 bytes of name (the last character has its top bit set) and 3 of location. In FUZIX it is 2 bytes of number and 30 of name, 32 as well. The stand rearranges each record.

## 6. What was checked, and how to make a disk

`ku os9 FOLDER` writes the three modules. `demo/os9.sh` puts them with the compiler, tku, the sources, the examples and the race on a disk of NitrOS-9; its first lines say what it needs. The disk is between 80 and 96 MiB of the card, and FUZIX behind that, so one card can have both. At the prompt of CamelForth, `NITROS9` or `FUZIX` chooses.

| On `/d1` | |
|---|---|
| `examples` | `tku hello.ku`, or `ku -O2 hello.ku` and `/d1/examples/hello`. `reversi` and `chip8` are in `/dd/CMDS` too, ready to play |
| `race/race.sh` | compiles the six programs and lets them run against those from GCC |
| `selfhost` | the compiler compiles itself and tku, and compares |

- On the real NitrOS-9 in the emulator of rs6809: the compiler compiles itself and tku at `-O2`, and all 11 files are the same, byte for byte, as those made on FUZIX. In tku: typing, saving, the list of files, F9 and Ctrl+F9. `tests/os9.rs` goes through the calls of the standard library when `KU_OS9` and `KU_RS6809` are set.
- On the board (Tang Nano 20K): tku; `selfhost`, where the compiler compiled itself and tku and all 11 files came out the same, byte for byte (2026-12-28); and the race: C 36.6 s, ku 18.4 s. On FUZIX it was 34.0 s and 16.2 s, but there it is the time of the processor in the program; here it is all of the time that goes by, with the loading.

Two things in the system were needed, which `scripts/build-level2-disk.py` of rs6809 puts right:

- `SS.Ready` of the serial driver never saw a key, because the driver takes no interrupt here and it looked only at the buffer.
- `F$CpyMem` was missing in the kernel for the 6809.

### With a RAM disk

More than half of the time of `ku -O0` goes into reading the card. When the machine has a RAM disk, put a copy of `/dd/lib/ku` on it, for example as `/r0/ku` (about 290KB), and tell where it is: `tku -L /r0/ku`, `ku -L /r0/ku FILE.ku`. In a model of the board F9 for the sieve then takes 4.1 s in place of 6.2 s, and 3.2 s when the source is on the RAM disk too; what is only there is gone after a reset. This was not tried on the board. NitrOS-9 has a driver for the CoCo 3 (`rammer`); the disk made here has none, and for the model its two places that switch the memory were changed for the Multicomp.

## 7. What does not work, and what another machine needs

- **Ctrl+C does not stop a program that computes.** The driver of the Multicomp looks at the keys only when somebody reads.
- `rename` into another folder, and a `fork` that is not followed by `execve`.
- **The block at `$E000` must be free for a module.** On some machines the kernel uses the top block and does not give it to processes. The data area is then 48KB, and the present `ku-parse` does not fit even when made with `-O2`.
- 128KB or more of free memory, to compile from inside tku.
- A driver for the terminal that passes 8-bit characters and ESC unchanged and returns a count for `SS.Ready`, and a terminal that knows the sequences of a VT100.
- `/pipe`, and the `pipeman` that handles it.

## 8. Files that were read

| What was checked | File of NitrOS-9 |
|---|---|
| Where `swi` goes, and the stack at the jump | `level1/modules/kernel/fsswi.asm`, `level2/modules/kernel/krn.asm` |
| The order of placing module and data area, values on entry | `level1/modules/kernel/fchain.asm`, `ffork.asm`, `fmem.asm`, `level2/modules/kernel/ffreehb.asm` |
| Waiting, exit values, signals | `fwait.asm`, `fsleep.asm`, `ficpt.asm` |
| The end of a pipe, and how much is read | `level1/modules/pipeman.asm` |
| Writing to a terminal, and the process that used it last | `level1/modules/scf.asm`, `defs/scf.d` |
| `SS.Opt` and `I$Dup` | `level1/modules/ioman.asm` |
| Numbers | `defs/os9.d` |

The expected sizes for A and B come from disassembling a `ku-parse` made with the Rust version, not with `-O2` (35.5KB), and counting the instructions that use addresses.

## 9. BASIC09 and ku

`examples/reversi.ku` and `examples/reversi.b09` do the same search: the computer plays a whole game of reversi against itself, looking 2 moves ahead. Both make the same moves, look at 2,070 positions and end 48 to 16.

| | Time | Against BASIC09 |
|---|---|---|
| BASIC09 | 51 s | 1 |
| `ku` (`-O0`) | 2.3 s | 22 times as fast |
| `ku -O2` | 1.7 s | 30 times as fast |

Measured on the FPGA board: BASIC09 on 2026-12-28 and `-O2` of version 0.1.0 on 2026-12-29 under NitrOS-9, `-O0` on 2026-12-28 under FUZIX, where `-O2` takes the same 1.7 s. A 6809 at 2 MHz takes longer for all three. BASIC09's clock has whole seconds. In the model of the board BASIC09 took 54 s, also after `pack`. Its version has the turning of the stones inside the search, as a call costs much there; that of ku calls a function and checks its indexes.

```
OS9:chd /d1/examples
OS9:ku -O2 reversi.ku
OS9:kur reversi 2 60
OS9:basic09 #24k
B:load reversi.b09
B:run reversi(2,60)
```

`kur reversi` without numbers is the game.
