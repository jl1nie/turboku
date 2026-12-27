# TurboKu

[日本語](docs/ja/README.md)

![TurboKu on FUZIX, on the Tang Nano 20K board](docs/tku.jpg)

A small language with type inference, `ku` (the name and the syntax are provisional), that is compiled directly to machine code for 8-bit and 16-bit CPUs, and its prototype compilers. The target now is the 6809; a version for the 68000 is to come. There is also an editor in the style of Turbo Pascal, `tku`, written in ku.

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
