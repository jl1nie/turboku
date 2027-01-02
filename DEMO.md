# Demo: a 6809 compiles its own compiler

[日本語](docs/ja/DEMO.md)

A script for FUZIX on the Tang Nano 20K ([nano6809](https://github.com/jl1nie/nano6809)): use `ku` and TurboKu, and at the end compile the compiler itself. Follow it from the top, or do only the scenes you like.

What the screen shows here was checked by running the same disk in the `rs6809` emulator, on the real FUZIX kernel. On the board it starts from both microSD and USB, and `ku` and `tku` run. The self-compilation of scene 5 gave the same for all 9 programs with `-O0` there as well (27 December 2026).

## What you need

- A Tang Nano 20K that has been written, and its app `nano6809`, called `tn20k-gui` before (newer than the evening of 26 December 2026; earlier ones do not send function keys)
- A FUZIX disk with `ku` on it, `fuzix6809-turboku.img`. How to make it is [at the end](#making-the-disk). The release of nano6809 (v0.1.3 or later) has one ready, `fuzix6809-system.img`

| On the disk | |
|---|---|
| `/usr/bin/ku` `/usr/bin/tku` | The compiler, and TurboKu |
| `/usr/lib/ku` | The stages of the compiler (`ku-lex` and so on) and the standard library |
| `/usr/src/ku/examples` | Examples |
| `/usr/src/ku/tku` | The source of TurboKu |
| `/usr/src/ku/self` | The source of the compiler, all written in ku |
| `/usr/src/ku/selfhost.sh` | Compiles the compiler twice and compares |
| `/usr/src/ku/race` | The race against C |

## 0. Start

In `nano6809`, open the settings with the cog, choose **Board**, and the disk with **Add an image…**; then **Close** and **Boot**. (In `tn20k-gui` up to v0.1.4: **Add...** and **Boot**.) At `login:` type `root`. There is no password.

## 1. Compile from the command line

```
# cd /usr/src/ku/examples
# ku hello.ku
688 bytes, memory up to 03B0
# ./hello
Hello, 6809!
gcd(1071, 462) = 21
the first l in hello: at 2
area of Rect(6, 7) = 42
area of Circle(5) = 75
# ku -O2 hello.ku
635 bytes, memory up to 037B
```

**Worth noticing**: all of this happens on the 6809. The compiler does not fit in 64KB, so it is split into 13 programs that take each other's place in turn.

| Usage | |
|---|---|
| `ku FILE.ku` | Compile. The program gets the name without `.ku` |
| `ku` | In a folder with a `ku.toml`, compile the project. The result goes to `build/` |
| `-O0` `-O1` `-O2` | Compiles fast (the default), in between, makes fast programs |
| `-o NAME` | The name of the result |
| `-R` | Do not stop when an index is out of range |
| `-t multicomp` | Makes a program that needs no system, `NAME.bin`: it is put at `$1000` and started there, with the ROM off |
| `-S` | Write the instructions too, with the lines of the source, to `NAME.lst` |

## 2. Edit and run in TurboKu

```
# tku hello.ku
```

1. A window with its name appears. Any key removes it.
2. **F9** compiles. The window below says `688 bytes ...`.
3. **F4** runs. Any key goes back to the editor.
4. Change `return gcd(b, a % b)` on line 5 to `return gcd(b, true)` and press **F9**. It says `hello.ku:5: expected u16, found bool`, and the cursor jumps to that line.
5. Change it back and press **F9** again.
6. **Alt+X** ends it.

| Key | |
|---|---|
| F2 / F3 | Save / open |
| F9 / F4 | Compile / run |
| F8 | To the next mistake |
| F10 or Alt+first letter | Menu |
| F1 | List of keys |

## 3. Compile TurboKu in TurboKu

```
# cd /usr/src/ku/tku
# tku
```

This folder has a `ku.toml`, so the whole project is what it works on.

1. Open `src/box.ku` with **F3**, and look for `an editor` with `^Q F`.
2. Change that text to any other of at most the same length (for example `made on this very machine`).
3. **F9**. When it says `41774 bytes ...` (it varies a little with the text), `build/tku` has been made.
4. End with **Alt+X** and run what was made.

```
# build/tku
```

**Worth noticing**: the window at the start shows the text you just wrote. The editor has made a new version of itself.

## 4. Compile only what changed

```
# ku -O2
29860 bytes, memory up to 8597
# ku -O2
193 of 193 functions are as before
29860 bytes, memory up to 8597
```

Change the text in `src/box.ku` once more and run `ku -O2`: it says `192 of 193 functions are as before`.

**Worth noticing**: from the second time on, only the functions that changed are compiled. The result does not differ by a single byte from compiling everything from the start.

## 5. The compiler compiles itself

```
# cd /usr/src/ku
# time sh selfhost.sh
=== 1: made by /usr/lib/ku
ku-lex (self/lex)
...
=== 2: made by /usr/src/ku/new1
...
=== are they the same?
ku
Files are identical
ku-lex
Files are identical
...
```

1. The compiler on the disk compiles all 13 programs and puts them in `new1`.
2. **The compiler just made** compiles the same source again into `new2`.
3. The two are compared. If all 13 say `Files are identical`, it has worked.

**Worth noticing**: the compiler that was on the disk at first was made by the Rust version on a PC. `new2` was made only by a compiler that was itself made on the 6809. Since it is the same as `new1`, the PC is no longer needed.

The new compiler can be used as it is.

```
# cd examples
# /usr/src/ku/new2/ku -L /usr/src/ku/new1 -o h2 hello.ku
# ./h2
```

It compiles with `-O2`. `sh selfhost.sh -O1` does the same in less time. With `-O0` it does not work any more: the parts made that way are too large to compile themselves.

## 6. Race against C

Six pairs of the same calculation in ku and in C. The C was compiled on a PC with GCC 4.6.4 `-O2`, the compiler used to build FUZIX itself (GCC cannot run in the 6809's 64KB). The ku is **compiled on the spot by the 6809**.

```
# cd /usr/src/ku/race
# sh race.sh
```

It compiles the six and the program that runs the race (also in ku), then runs them pair by pair and compares them with bars. It also checks that the two answers are the same.

| | Board: GCC `-O2` | Board: ku `-O2` | Times as fast | 1MHz: GCC `-O2` | 1MHz: ku `-O2` | Times as fast |
|---|---|---|---|---|---|---|
| `sieve` of primes, 10 times (the BYTE benchmark) | 2.3 | **1.4** | 1.7 | 16.2 | **8.9** | 1.8 |
| `queens`, all solutions for 8 queens, 5 times | 1.0 | **0.8** | 1.2 | 6.3 | **4.7** | 1.3 |
| `life`, 32×32, 40 generations | 2.9 | **2.3** | 1.3 | 18.5 | **15.2** | 1.2 |
| `sort`, Shell sort of 2,000, 5 times | 5.7 | **3.6** | 1.6 | 35.2 | **22.3** | 1.6 |
| `crc`, CRC-32 of 16KB (32-bit arithmetic) | 3.0 | **2.0** | 1.5 | 19.1 | **13.8** | 1.4 |
| `mandel`, the Mandelbrot set (fixed point) | 19.1 | **6.0** | 3.2 | 131.2 | **39.8** | 3.3 |
| Total | 34.0 | **16.2** | 2.1 | 226.5 | **104.8** | 2.2 |

In seconds. This is the time of the program itself (`user`), measured on the real FUZIX in both cases. "Board" is a Tang Nano 20K started from a microSD card (2026-12-27), with the v0.1.3 image but a newer compiler (`df55bca`); with that of v0.1.3 itself `queens` takes 1.0 seconds. "1MHz" is the same image in the emulator, converted to 1MHz. The board is about 6 to 7 times as fast. Times come in steps of 0.1 seconds, so the ratio for the short `queens` is rough.

With GCC at `-O3`, `queens` alone takes 3.0 seconds at 1MHz and is faster than ku, because the recursion is inlined several levels deep. In the other five ku is faster even against `-O3`.

**Worth noticing**: compare `mandel` by eye. The same picture comes down from the top at different speeds.

```
# time ./c/mandel
# time ./mandel
```

## How long it takes

On the Tang Nano 20K, running from microSD. Only the two marked "measured" were measured. The others are estimates from the speed seen when compiling `tku` (about 6.1 million cycles per second for calculation, about 4.6 million for the work of FUZIX) and the amounts of calculation in the table below.

| | `-O0` | `-O1` | `-O2` |
|---|---|---|---|
| Compile `tku` | **1 min 12 s** (measured) | about 1 min 40 s | about 3 min 30 s; from the second time about 1 min 50 s |
| Compile the 9 programs of `ku` (once; before there was a `ku-borrow`) | about 8.5 min | about 11 min | about 19 min |
| `selfhost.sh` (twice, and comparing) | **16 min 55 s** (measured, when it was still possible) | about 22 min | about 38 min |

(The measurements are of the version before cleaning up at the end of scopes, and reading and writing files through the standard library, came in. The present version calculates about 10% more.)

The measurement of `selfhost.sh` was `real 16:55.0`, `user 8:13.4`, `sys 8:20.3`. Run it with `time` to measure. `user` is calculation, `sys` is the work of FUZIX, and the rest of `real` is waiting, for the disk and so on.

Amounts of calculation counted in the emulator (including the work of FUZIX, in millions of cycles), and disk reads and writes (512-byte sectors):

| | Cycles | Read | Written |
|---|---|---|---|
| `ku hello.ku` | 23 | 420 | 86 |
| `ku` (`self/link`) | 58 | 669 | 153 |
| `ku` (`tku`) | 379 | 2,644 | 775 |
| `ku -O2` (`tku`, first time) | 1,182 | 3,551 | 1,016 |
| `sh selfhost.sh -O0` (at that time) | 5,829 | 39,840 | 10,665 |
| `sh selfhost.sh -O1` | 7,791 | 44,686 | 11,837 |
| `sh selfhost.sh -O2` | 14,423 | 52,262 | 13,622 |

If you are in a hurry, compile only the smallest stage in place of scene 5.

```
# cd /usr/src/ku/self/link
# time ku
8805 bytes, memory up to 3E15
```

## Ending

```
# reboot
```

When `CamelForth` appears, press **Stop**. What you wrote stays on the disk. To start over, copy the original image again.

## Making the disk

Do this on Linux or WSL. How to make `ucp` and `fsck` is in section 1 of [FUZIX.md](FUZIX.md).

```
cargo build --release
sh demo/disk.sh fuzix6809-system.img ../fuzix6809-source/Standalone fuzix6809-turboku.img
```

To include the race against C, build FUZIX with `fuzix6809/build.sh` of `nano6809`, run `sh demo/race/c/build.sh FUZIX_SOURCE race-c`, and add `race-c` at the end of the `disk.sh` command.

The original image is not changed. `ku` and the sources use about 0.9MB, and 4.6MB are free.
