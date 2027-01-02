# The two compilers are the same

[日本語](docs/ja/CONFORMANCE.md)

There are two compilers, one written in Rust (`src/`) and one written in ku (`self/`). The programs they accept, the answers those give, and the lines of mistakes must be the same. If what they guarantee about safety differs, one of them is wrong and is fixed.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

## The rules, and where they are checked

`tests/rules/` has examples for each rule of `LANGUAGE.md` (how they are written is in `tests/rules/README.md`). The answers were decided from the rules, not copied from the output of a compiler.

```
cargo test --release --test rules                         # examples of the rules, Rust version, 4 settings
cargo test --release --test selfhost what_the_spec_says   # examples of the rules, ku version, -O0 -O1 -O2
```

## 22. What may differ

Only the following may differ.

| Difference | Why |
|---|---|
| The texts of mistakes | The ku version has less memory for texts, so they are short. The line and the kind are the same, but for the next row |
| For a mistake in an expression that goes over several lines, another line of that expression may be named | There is no memory to keep the line of each part |
| Only the Rust version gives the note about large copies (chapter 9 of `IMPLEMENTATION.md`) | It is not a mistake |
| Up to 216 types in one function, 65,535 bytes of tokens in one source file (about 60KB of source), how deep expressions nest, running out of memory | To fit in 64KB. Beyond that it says why and stops; it never makes something wrong |
| Up to 8 integers in one function whose size is only decided after a part behind them was used, as in `let w = (0, a[..])` with `w.1` | There is no memory to remember more. With more it says "too many at once"; write the type of one (chapter 22 of `IMPLEMENTATION.md`) |
| These ends of a `for` are an error: `65536` for a `u16`; `-32768..32768` with `.rev()`, or where nothing says that it is `i16` | The numbers need more than 16 bits there |
| The instructions in the result | They are searched for differently. The answers are the same |
| `extern fn` is only `os.sys` and the `catch` used by the compiler itself | The ku version has no assembler |
| The ku version has no `interrupt fn`, `atomic var` and `atomic { }` yet (chapter 29) | They are in the Rust version first |
| Only the Rust version refuses this, with a `[]mut` inside of `p`: `if let A(ref mut p, ref mut q) = o { if let Some(ref mut n) = p { q = 5` and then a use of `n` | A mistake of the Rust version, not fixed yet: it takes the two parts for one place. It refuses too much, so memory stays right. Set `q` before the inner `if let` |

### How it is checked

This is what concerns both versions. What is checked altogether, how to run it and how far it goes is in [TESTING.md](TESTING.md).

- Random programs and the examples are turned into trees by the early stages of the Rust version and compiled by the later stages in ku, and the results of running them are compared (`tests/stages.rs`).
- They are also compiled from source entirely by the stages in ku and compared, and with `-O1` and with `-O2` they compile themselves twice to check that the result is the same. It is run as a single command too (`tests/selfhost.rs`).
- Whole programs made by chance are compared with an interpreter that follows `LANGUAGE.md` and uses neither compiler (`tests/compare.rs`).
- The examples for each rule are compiled and run with both versions. The answers were decided from `LANGUAGE.md`, not copied from the output of one version. Which example goes with which rule is in `tests/rules/` (how they are written is in `tests/rules/README.md`).
- Reads and writes of devices are checked by the order seen by a device placed in the imitated environment (`tests/common/device.rs`).
- The stages of the compiler are `unsafe`, so touching memory outside what was allocated would normally go unnoticed. For the tests, stages are made that leave a gap at each allocation and stop on the spot when a gap is touched (`tests/common/fences.ku`). The examples of the rules and the random programs are compiled with these.
- This comparison found one mistake in the Rust version: when copying a struct, `st[f()] = st[g()]` worked out the address again for every two bytes. It was fixed and added to the tests.

## 7. Order of evaluation

`tests/left_to_right.ku` checks about 80 expressions in both implementations with all settings.

Statements in the middle of an expression are an error in both, on the line where the block begins (`tests/rules/07-blocks.txt`). Both see it from the way the block is written, before any type is known.

## 14. Closures

- **FUZIX**: the address is fixed, so they work as they are. The output of the example `closures.ku` was checked to be the same as without an OS.

## 17. Inlining

Random programs were compiled with 5 settings, among them no inlining, inlining where it pays, and inlining everything possible, and the results were checked to be the same (about 2,000 programs in all, in 4 kinds of random tests). Along the way one mistake was found, where the result of a 32-bit addition was not kept in its variable, and fixed.

## 18. Collections and iterators

Random programs mixing slices, lists, iterators, `min` and others were compared with the results of the same calculation in Rust (520 programs, 5 settings). There are also about 55 examples of single features and about 15 of wrong use.

## 20. The calls of FUZIX

`ku run` and `ku test` run programs in an environment that imitates the calls of FUZIX. The check of the header, the stack at start-up, passing through `swi`, and the numbers and errors were taken from the source of FUZIX.

- It also stops on mistakes that would be hard to notice on the real machine: reads and writes outside the program, and use of places that nobody sets to 0. After every instruction it destroys the 12 bytes below the stack as well (to check that an interrupt may come at any time), and it stops when the stack comes nearer than that to the end of the memory in use, however a program was made.
- **Not the same yet:** only the Rust version puts the check of the stack (`LANGUAGE.md`, 19) into programs. Those of the ku version still write over their variables.
- For `ku run`, files are only those inside the current folder. `..`, and links that lead outside, give "not permitted".
- For `ku test`, files exist only in memory and each test starts with none.
- What is imitated is what the functions in the tables of chapter 20 of `LIBRARY.md` use. Calling any other number with `sys` stops, saying that it cannot be imitated.

It was checked on the real FUZIX too (the Multicomp09 version from `nano6809`), running in the `rs6809` emulator. `ku` compiled itself twice each with `-O0` (which it has become too large for since), `-O1` and `-O2`, and both times gave the same. How to do it is in [DEMO.md](DEMO.md). On the board (Tang Nano 20K), too, `ku` and `tku` run, and compiling itself with `-O0` gave the same 9 files both times (16 minutes 55 seconds).

## 23. Expressions that return failure, and text with values in it

Random sets of functions that return failures to each other, and `print` and `format` with various types and widths, were compared with the results of the same calculation in Rust: 3 settings for the Rust version, 3 levels for the one written in ku (`tests/options.rs`, `tests/selfhost.rs`). There are 37 kinds of wrong use, and both versions point at the same line.

## 25. The edges of integers

`edges_of_integers` in `tests/selfhost.rs` works out values at the edges of the 6 types in 3 ways (passed to a function, in variables whose value is visible, and as constants) and compares them with answers obtained separately, in both implementations with all settings.

## 26. Checking views

`tests/borrow.rs` has right and wrong examples. `tests/rules/26-moves.txt` has those for rule 6, that a `[]mut` is not copied: each way to make a second one, each way to lend it, and the same in a struct, an `Option`, an array, a list, a global variable and a node.

## 27. Range checks

`tests/ranges.rs` and `tests/selfhost.rs` have tables of examples that stop, and of examples whose checks disappear. In addition, random programs are run side by side with ones where all checks were left in, to check that they do the same. `tests/common/touch.rs` has all ways to use an element, each with an index outside, and `tests/compare.rs` makes small functions full of indexes and knows by itself which numbers lead outside ([TESTING.md](TESTING.md)).

## 28. Nodes

`tests/common/nodes.rs` has programs with trees and lists of nodes, and about 45 examples of wrong use. Both versions run them (`tests/nodes.rs`, `trees_with_nodes` and `mistakes_with_nodes` in `tests/selfhost.rs`), and both point at the same line. `tests/common/marks.rs` does the same for a `Shared` whose memory went, with about 30 programs that are right and 35 that are wrong (`tests/marks.rs`, `marks_of_arenas`); there both use the same words, too. While that was written, some 6,000 programs made at random went through both, and all differences were taken out.

## 29. Interrupts

`tests/rules/29-interrupts.txt` has the rules one by one. `tests/interrupts.rs` lets interrupts come in the emulator. Small programs that share something with them get one at each place where one can come, once each, and then again and again; what belongs together is never seen half written, no step is lost, and what has an owner is closed once. Some 520 examples from `tests/rules`, which know nothing of interrupts, have to write the same while a function that uses all registers comes again and again.
