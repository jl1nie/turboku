# TurboKu

[日本語](docs/ja/README.md)

![TurboKu on FUZIX, on the Tang Nano 20K board](docs/tku.jpg)

**What if the 6809 had had its own Turbo Pascal?**

TurboKu brings the feel of Turbo Pascal, the one we all envied, to the 6809, with a modern programming language that is compiled on the machine itself and can compile its own compiler.

Back in the day I was in love with the Motorola 6809. I built my own single-board computers around it, just for fun. Then Turbo Pascal came out for CP/M. That was Z80 territory, but it was so good to work in that my 6809 boards ended up gathering dust.

TurboKu is my apology to them. In Japan we have *kuyō*, a memorial service held even for worn-out tools, to thank them for their work. This is mine for the 6809: the environment I wish it had had. Write a program, hit **F9** to compile, **F4** to run. Made a mistake? The cursor is already sitting on the line. And all of it happens on the 6809 itself, in 64KB.

- **The whole toolchain lives on the machine.** The editor and the compiler run on a 6809 (in an FPGA) under FUZIX, a small UNIX-like OS, or under NitrOS-9 Level 2. No cross-compiling and no PC in the loop.
- **It compiles itself.** Both are written in their own language, `ku`. The 6809 rebuilt its entire compiler from source, used the result to rebuild it again, and got the same thing down to the last byte, all in 17 minutes.
- **Native code, and it's quick.** No interpreter, no P-code. Across six old favourites (the BYTE sieve, eight queens, Life, Shell sort, CRC-32 and Mandelbrot), ku took 16.2 seconds on the board. The same programs in C, built with GCC 4.6.4 `-O2`, took 34.0 ([RESULTS.md](RESULTS.md)).
- **Modern language, vintage footprint.** Type inference, `enum` and `match`, no null pointers, bounds-checked arrays, and files that close themselves. No garbage collector and no runtime to drag along: you only pay for what you use, and `hello.ku` compiles to 635 bytes with `-O2`.

```
fn gcd(a: u16, b: u16) -> u16 {
    if b == 0 { return a }
    return gcd(b, a % b)
}
fn main() {
    print("gcd(1071, 462) = {gcd(1071, 462)}\n")
}
```

## Try it

**On a 6809.** You need a Tang Nano 20K, a small FPGA board. The [nano6809 releases](https://github.com/jl1nie/nano6809/releases) turn it into a 6809 machine and include a FUZIX disk with TurboKu already installed. Log in as `root`, then:

```
# cd /usr/src/ku/examples
# tku hello.ku
```

[DEMO.md](DEMO.md) is a guided tour, from your first F9 to the compiler compiling itself.

**With a FUZIX or NitrOS-9 Level 2 of your own.** The [releases](https://github.com/jl1nie/turboku/releases) here have the compiler and TurboKu for both, to copy onto your disk.

**No board?** With Rust installed on Linux or macOS, the very same 6809 program runs in your terminal, on an emulated CPU:

```
cargo run --release --bin tku hello.ku
```

**Under OS-9, or on a CoCo?** Under NitrOS-9 Level 2 on the Multicomp, yes: the same executables as on FUZIX run there, the compiler and TurboKu too ([OS9.md](OS9.md)). A CoCo 3 has not been tried.

## About the project

`ku` is a small, type-inferred language that compiles straight to machine code. The name and the syntax may still change. It targets the 6809 today, and a 68000 version is planned.

There are two compilers. One is written in Rust and runs on a PC; its only dependency is the [rs6809](https://github.com/jl1nie/rs6809) emulator. The other is written in ku and runs on the 6809 itself.

```
cargo install --path .                    # install the ku command
ku new hello && cd hello && ku run        # make a project and run it in rs6809
ku test                                   # the tests of the project
ku build                                  # make an executable in build/
ku new tool --target fuzix                # a project for FUZIX

ku run examples/hello.ku                  # run a single file
ku list examples/hello.ku                 # see the code it makes
ku run --target fuzix examples/copy.ku -- FROM TO    # run it with the calls of FUZIX imitated
ku build examples/hello.ku -o hello.bin --org 1000

# run the compiler written in ku in an environment that imitates the calls of FUZIX
ku kit k
ku run --max 9000000000 k/ku -- -O2 -L k -o hello examples/hello.ku
ku run hello

cargo run --release --bin tku hello.ku    # try TurboKu in this terminal

cargo test --release --test rules         # the rules of the language one by one (tests/rules)
KU_COMPARE=1000 KU_SEED=5000 cargo test --release --test compare    # more programs made by chance, from seed 5000 on
cargo run --release --bin bench           # measure the comparison programs
cargo run --release --bin stages 0 1 2    # speed of the compiler written in ku, per level of optimization
cargo run --release --bin dis FILE        # disassemble an executable for FUZIX
```

`--size` favours small code over fast code, `--plain` skips the search for the best register placement, `--no-inline` does not inline functions, and `--no-range-checks` leaves out the range checks on indexes (normally, only indexes that could actually be out of range are checked). To use it without installing, replace `ku` with `cargo run --release --`.

- [SPEC.md](SPEC.md): start here for the specification; an index of its chapters
  - [LANGUAGE.md](LANGUAGE.md): the rules of the language
  - [ABI-6809.md](ABI-6809.md): sizes, layout, passing and agreements with the OS on the 6809
  - [M68K.md](M68K.md): what is ready for the 68020 and 68040 under NetBSD (no code from ku yet), with [ABI-M68K.md](ABI-M68K.md), the agreement with NetBSD and C
  - [LIBRARY.md](LIBRARY.md): the functions of the standard library
  - [IMPLEMENTATION.md](IMPLEMENTATION.md): how the compilers are made, limits, measurements
  - [DESIGN.md](DESIGN.md): why things were decided, candidates, open questions
  - [CONFORMANCE.md](CONFORMANCE.md): the specification both compilers keep, and its tests
- [TESTING.md](TESTING.md): how the compilers are checked, how to run it, and how far it goes
- [BUGS.md](BUGS.md): the bugs found in the compilers, what found them, and which are still there
- [proofs/](proofs): proofs in Lean of four of the rules for memory to be safe
- [RESULTS.md](RESULTS.md): comparison with C compilers
- [examples/](examples): examples. `notes` is a project with a dependency (`ring`), `words` has tokens and a name table, `slope` works out derivatives with trees in an arena, `copy.ku` copies a file on FUZIX. For the screen of FUZIX and NitrOS-9: `reversi.ku` plays against you (`reversi.b09` is its search in BASIC09, compared in [OS9.md](OS9.md)), and `chip8.ku` runs CHIP-8 programs, with a small game in it
- [self/](self): the compiler written in ku (chapter 22 of [IMPLEMENTATION.md](IMPLEMENTATION.md)). It runs on FUZIX and can compile itself. `ku kit FOLDER` puts everything it needs in one folder
- [FUZIX.md](FUZIX.md): steps for trying `ku` and `tku` on FUZIX on the board
- [DEMO.md](DEMO.md): a demo in which the compiler compiles itself on FUZIX, and how long it takes
- [tku/](tku): TurboKu, a screen for writing, compiling and running source. How to use it is in [tku/README.md](tku/README.md)
- [OPTIMIZE.md](OPTIMIZE.md): the plan for optimizing the stage of `-O2` (ku-gen2)
- [OS9.md](OS9.md): running on OS-9 Level 2
- [lib/](lib): the standard library (`fmt` `str` `mem` `arena` `names`), listed in [LIBRARY.md](LIBRARY.md)
- [targets/](targets): start-up code, console and files per environment: `multicomp` (no OS) and `fuzix`
- [bench/](bench): the comparison programs

| File | Job |
|---|---|
| `src/lexer.rs` `parser.rs` `ast.rs` | Tokens and syntax, with one token of lookahead |
| `src/modules.rs` `project.rs` | Resolving `use`; `ku.toml` and the ku command |
| `src/sema.rs` | Type inference, checks, translation to the intermediate representation |
| `src/moves.rs` `borrow.rs` | Checks on owned values, and on views such as slices |
| `src/inline.rs` | Inlining of small functions and closures |
| `src/opt.rs` | Optimization of the intermediate representation |
| `src/codegen.rs` `peephole.rs` | Code generation for the 6809 |
| `src/asm.rs` `link.rs` `runtime.rs` | Translation to machine code, placement, multiplication and division |
| `src/run.rs` | Running in rs6809 |
| `src/fuzix.rs` `screen.rs` | An environment that imitates the calls of FUZIX and a terminal |
| `src/interp.rs` `text.rs` | An interpreter and an assembler for tests and comparisons |
