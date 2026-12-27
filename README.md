# TurboKu

[日本語](docs/ja/README.md)

![TurboKu on FUZIX, on the Tang Nano 20K board](docs/tku.jpg)

**What if the 6809 had had its own Turbo Pascal?**

Back in the day I loved the 6809, and built single-board computers around it to play with. Then came Turbo Pascal on CP/M. It ran on the other processor, the Z80, and it was so convenient that my 6809 boards were left to gather dust.

TurboKu is my way of making it up to them. (In Japan we hold a *kuyō*, a memorial service, even for old tools that served us well. This is one.) It is the thing I would have wanted then: write a program, press **F9** to compile it, **F4** to run it, and if there is a mistake, the cursor is on the line. All of it on the 6809 itself, in 64KB.

- **An editor and a compiler that live on the machine.** They run on FUZIX, a UNIX-like system, on a 6809 in an FPGA. No PC is involved once the disk is made.
- **It compiles itself.** The editor and the compiler are written in their own language, `ku`. On the board, the 6809 rebuilt its whole compiler twice in 17 minutes, and the two came out identical to the byte.
- **Real machine code, and fast.** No interpreter, no P-code. Over six classic benchmarks (the BYTE sieve, eight queens, Life, a Shell sort, CRC-32, Mandelbrot) the programs take half the time of the same ones in C from GCC 4.6.4 `-O2`: 16.4 seconds against 34.0 on the board ([RESULTS.md](RESULTS.md)).
- **A language from today, at the size of then.** Type inference, `enum` and `match`, no `null`, files that close themselves, array indexes that are checked. No garbage collector and no runtime system: a program has only what it uses, and `hello.ku` is 630 bytes.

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

**On a 6809.** The [releases of rs6809-fpga](https://github.com/jl1nie/rs6809-fpga/releases) have a FUZIX disk with TurboKu on it, for the Tang Nano 20K FPGA board. Log in as `root`, then:

```
# cd /usr/src/ku/examples
# tku hello.ku
```

[DEMO.md](DEMO.md) is a tour, from the first F9 to the compiler compiling itself.

**On a PC,** with Rust installed (Linux or macOS for the editor), the same TurboKu runs in your terminal on an emulated 6809:

```
cargo run --release --bin tku hello.ku
```

## About the project

`ku` (the name and the syntax are provisional) is a small language with type inference that is compiled directly to machine code. The target now is the 6809; a version for the 68000 is to come.

There are two compilers: one written in Rust (it depends only on [rs6809](https://github.com/jl1nie/rs6809)), and one written in ku itself that runs on a 6809 with 64KB of memory.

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

cargo test --release                      # tests of the compilers, random tests
cargo test --release --test rules         # the rules of the language one by one (tests/rules)
cargo run --release --bin bench           # measure the comparison programs
cargo run --release --bin stages 0 1 2    # speed of the compiler written in ku, per level of optimization
cargo run --release --bin dis FILE        # disassemble an executable for FUZIX
```

`--size` prefers small to fast, `--plain` does not search for placements, `--no-inline` does not inline functions, and `--no-range-checks` leaves out the range checks on indexes (normally only the indexes that might fail are checked). To use it without installing, replace `ku` with `cargo run --release --`.

- [SPEC.md](SPEC.md): the way into the specification, and an index of its chapters
  - [LANGUAGE.md](LANGUAGE.md): the rules of the language
  - [ABI-6809.md](ABI-6809.md): sizes, layout, passing and agreements with the OS on the 6809
  - [LIBRARY.md](LIBRARY.md): the functions of the standard library
  - [IMPLEMENTATION.md](IMPLEMENTATION.md): how the compilers are made, limits, measurements
  - [DESIGN.md](DESIGN.md): why things were decided, candidates, open questions
  - [CONFORMANCE.md](CONFORMANCE.md): the specification both compilers keep, and its tests
- [RESULTS.md](RESULTS.md): comparison with C compilers
- [examples/](examples): examples. `notes` is a project with a dependency (`ring`), `words` has tokens and a name table, `copy.ku` copies a file on FUZIX
- [self/](self): the compiler written in ku (chapter 22 of [IMPLEMENTATION.md](IMPLEMENTATION.md)). It runs on FUZIX and can compile itself. `ku kit FOLDER` puts everything it needs in one folder
- [FUZIX.md](FUZIX.md): steps for trying `ku` and `tku` on FUZIX on the board
- [DEMO.md](DEMO.md): a demo in which the compiler compiles itself on FUZIX, and how long it takes
- [tku/](tku): TurboKu, a screen for writing, compiling and running source. How to use it is in [tku/README.md](tku/README.md)
- [OPTIMIZE.md](OPTIMIZE.md): the plan for optimizing the stage of `-O2` (ku-gen2)
- [OS9.md](OS9.md): a design for running on OS-9 Level 2 (nothing built yet)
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
