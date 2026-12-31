# How the compilers are checked

[日本語](docs/ja/TESTING.md)

What the compilers of ku are checked with, and how far that goes. Who uses ku can see how much to rely on them; who changes a compiler can see what to run.

What both compilers have to agree on, and the examples for each rule, are in [CONFORMANCE.md](CONFORMANCE.md).

## All at a glance

| Check | What it finds | What it does not find |
|---|---|---|
| [Tests for what was changed](#which-tests-to-run) | Something that worked and no longer does | Mistakes in what no test writes |
| [Two compilers side by side](#two-compilers-side-by-side) | Mistakes of one of them | Where both are wrong in the same way |
| [Programs made by chance](#programs-made-by-chance) | Mistakes in combinations nobody thinks of | Mistakes in what the generator never writes |
| [The table of range checks](#the-table-of-range-checks) | A range check that was forgotten | Ways that are not in the table, and checks taken away wrongly |
| [Compiling itself](#compiling-itself) | Mistakes that show in large, real programs | Mistakes that come out the same every time |
| [Before and after a change](#before-and-after-a-change) | What changed and was not meant to; larger, slower, less free memory | Mistakes that were there before |
| [Limits and free memory](#limits-and-free-memory) | Wrong code when memory runs out | Ways to be too large other than the 15 that are tried |
| [Events and machine](#events-and-machine) | The rules of safety look at something else than the machine does, or at another moment | Calls that the machine makes for itself; raw pointers |
| [Proofs in Lean](#proofs-in-lean) | Holes in the rules themselves | A compiler that does not follow the rules |

None of them is enough alone. Of the mistakes with range checks, for example, some were found by the proofs and some by programs made by chance.

## What is needed

Most of the tests need only Git and Rust: no 6809 board, and no image of an OS.

```
git clone https://github.com/jl1nie/turboku
cd turboku
cargo test --release --test rules    # when this passes, after about a minute, all is there
```

| To check | Needed | Where from |
|---|---|---|
| Most tests, both compilers side by side, compiling itself | Git, Rust 1.95 or later | [rustup.rs](https://rustup.rs) |
| What the 6809 does (the tests above use it) | The emulator [rs6809](https://github.com/jl1nie/rs6809) | Nothing to do: Cargo gets a fixed version from GitHub with the first build |
| Running on the real FUZIX | A disk image and the source of FUZIX, a C compiler, make | The releases of [nano6809](https://github.com/jl1nie/nano6809); the last chapter of [DEMO.md](DEMO.md) tells how |
| Running on the real NitrOS-9 | The source of rs6809, a ROM to start from and a disk with the OS, Python 3.12 or later and others | The README of rs6809; chapter 6 of [OS9.md](OS9.md) tells how |
| Running on the board | A Tang Nano 20K | [DEMO.md](DEMO.md) |
| The proofs | Lean 4.37.1 | [elan](https://github.com/leanprover/elan) gets this version; see [proofs/README.md](proofs/README.md) |

The ROM and the disk of NitrOS-9 are not in this repository, as it is not clear that they may be passed on. Get them from where they come from, as the README of rs6809 says. With `KU_OS9` set to the disk that was made and `KU_RS6809` to the folder of rs6809, `cargo test --release --test os9` uses the real NitrOS-9 too. Without them that one test ends without doing anything.

This was tried on Linux on x86-64. It takes about 200 MB of disk besides Rust itself.

## Which tests to run

**Run only those that have to do with what was changed. All of them are run for a release, and only then.** They take 20 to 30 minutes on 4 cores, and the ones that have nothing to do with a change tell nothing about it.

| What was changed | What to run (behind `cargo test --release`) |
|---|---|
| Only documents | Nothing |
| The checks of types and views, the text of mistakes | `--test rules`, `--test selfhost what_the_spec_says`, `--test selfhost mistakes`, `--test compare verdicts` |
| Range checks | `--test ranges`, `--test selfhost ranges`, `--test compare indexes`, `no_way_to_an_element` |
| `src/safe/trace.rs`, or how `src/sema.rs` makes code from the tree | `--test moments` too |
| The optimizations and the code of the Rust version | `--test programs`, `--test fuzz`, `--test order`, `--test compare answers` |
| A stage of the ku version (`self/`) | `--test selfhost compiles_itself`, `--test selfhost what_is_too_large`, `--test selfhost the_stack`, `--test selfhost random`, `--test stages`, `--test compare` |
| The library (`lib/`) | `--test collections`, `--test chains`, `--test nodes`, `--test marks`, `--test selfhost library` |
| How FUZIX is reached, `src/fuzix.rs` | `--test fuzix`, `--test os9`, `--test samples` |
| `tku` | `--test tku` |
| Only tests | Those tests |
| A release | Everything (`cargo test --release`) |

- When several lines apply, run them together. With a new feature of the language, also run the tests of that feature (`--test options` and so on)
- When it is not clear how far a change reaches, find out first what it changed, by [compiling the same sources before and after it](#before-and-after-a-change)
- When several changes go into `main` one after the other, it is enough to run the tests once with all of them together

Nothing runs them by itself (there is no CI), so whoever makes a change does. When a part of a name is given, look at the number behind `passed` too. With a wrong name none is run, and that counts as a success. It has happened: a test that was no longer there was asked for, and it took a while to see that nothing had been checked.

## Two compilers side by side

There are two compilers, one written in Rust and one in ku. They were made separately, so the same mistake is seldom in both. The same program is compiled by both, and these are compared:

- whether it does the same, with different options of the Rust version and with `-O0`, `-O1` and `-O2` of the ku version
- whether both stop at once at an index that is outside
- whether both refuse a wrong program at the same line

This is done with examples written one by one (`tests/rules/` and others) and with programs made by chance, as below.

**Found this way:** the ku version could take the first value of a global `g` for the width in `print("{g:5}")`. In the Rust version, `t[k..{ k = 2 ...; 4 }]` began at the `k` from after the change.

**Limits:** where both are wrong in the same way, nothing is seen. In `t[i + { i = 3; 1 }]`, where a variable changes within the expression, both left the range check out. So answers are also decided without a compiler: for the examples of the rules from `LANGUAGE.md`, for programs made by chance by working them out in Rust or with an interpreter.

## Programs made by chance

Programs are made from random numbers and compared with the right answer. The same seed always gives the same program, so what was found can be found again at any time.

### Whole programs

`tests/compare.rs` makes whole programs with types, functions, loops, `match`, closures, owned types and nodes. The right answer comes from an interpreter that follows `LANGUAGE.md` alone (`tests/common/meaning.rs`) and uses neither compiler. For `arrays_that_went`, whether there is a way on which an array is used that is gone is also worked out without a compiler (`tests/common/held.rs`). There are five tests.

| Test | What it checks |
|---|---|
| `answers` | Whether every setting gives the right answer |
| `indexes` | Small functions full of indexes are worked out with 300 sets of numbers each; with those that lead outside, the program has to stop right there |
| `verdicts` | Whether both compilers refuse a program that was broken a little at the same line |
| `nodes_that_went` | Whether both say the same about programs with marks of an arena and `Shared`, in which memory is given back on the way |
| `arrays_that_went` | Whether both refuse programs that use an array of a block, through a slice, when it is gone |

```
cargo test --release --test compare                                        # the usual 210 programs, about a minute
KU_COMPARE=1000 KU_SEED=5000 cargo test --release --test compare           # 1,000 of each, from seed 5000 on
KU_KEEP=found KU_COMPARE=1000 KU_SEED=5000 cargo test --release --test compare indexes    # keep what is found in found/
KU_FILE="a.ku b.ku" cargo test --release --test compare a_file -- --ignored --nocapture   # run files of yours with every setting
```

A program that shows a difference is cut down to a few lines, as long as the same difference is there. `KU_THREADS` says how many run at a time (3 if not given), and `KU_WITH="--plain,ku -O0"` which settings are used. 1,000 of each take about half an hour.

Differences that nobody has resolved yet are listed in `KNOWN` in `tests/compare.rs`, with the reason. They are counted and do not fail the test. When one is fixed, take it out.

**Found this way:** `g[i] += 1` on a 32-bit element had no range check in the Rust version and wrote behind the array (in v0.2.0 too). The ku version could stop by itself at a function with a parameter of an owned type.

### One feature at a time

Expressions, 32-bit integers, iterators, owned types, failing and others have generators of their own. These variables say how many programs there are; `KU_SEED` gives the first seed for all of them.

| What | Rust version | ku version (`--test selfhost`) |
|---|---|---|
| Expressions and statements | `KU_FUZZ` (`fuzz`) | `KU_SELF` |
| Order of evaluation | `KU_ORDER` (`order`) | |
| Range checks, against a program with all checks left in | `KU_RANGES` (`ranges`) | `KU_RANGES` |
| 32-bit integers | `KU_LONG` (`long`) | `KU_LONG` |
| Lists, iterators, closures | `KU_LISTS`, `KU_CHAINS`, `KU_CLOSURES` | the same |
| Cleaning up of owned types | `KU_DROPS` (`drops`) | `KU_LIVES` |
| Failing, values in strings | `KU_FAILS`, `KU_TEXTS` (`options`) | the same |

**Limits:** only mistakes in what the generator writes are found. One that goes outside an array with `x / (32767 - y)` was not seen in several thousand programs, as none had this form. Once it was added, 2 of about 1,000 programs showed it. After a mistake it helps more to add its form to the generator than to run more programs.

## The table of range checks

`tests/common/touch.rs` puts together all ways to use an element, without chance.

- 16 types of elements (integers, `bool`, `enum`, `Option`, structs, slices, arrays and others)
- 14 places that hold elements (globals, locals, slices, lists, fields, parameters, arrays of arrays and others)
- What can be done with that type (read, write, `+=` and all the other operators, `replace`, `match`, `for`, taking a part and others)

That gives 224 programs with about 10,000 ways. Each is run with an index outside and one inside: outside it always has to stop, inside it has to reach the end.

```
cargo test --release no_way_to_an_element                 # Rust and ku version, one setting each in turn
KU_TOUCH=1 cargo test --release no_way_to_an_element      # with every setting; takes long
```

**Why it was made:** when the mistake with `g[i] += 1` above was fixed, it was to show whether a check had been forgotten elsewhere too. None had.

**Limits:** the table shows checks that were *forgotten*. Checks that were *taken away*, because an index was wrongly thought to be inside, are looked for by the examples in `tests/ranges.rs` and by `indexes` above.

## Compiling itself

The ku version of the compiler is written in ku, so it can compile itself. `compiles_itself` (`tests/selfhost.rs`) checks two things.

1. The ku version compiles itself, and what comes out does it once more. All files of the first and of the second set are the same, byte for byte. This is done with `-O1` and with `-O2`
2. The compiler made that way makes the same executables as the ku version that the Rust version has made. All programs of the compiler and `tku` are compiled with `-O0` and `-O2` for this

```
cargo test --release --test selfhost compiles_itself
```

The compiler is also the largest ku program there is, so mistakes that do not show in small examples may show here. The same was checked on FUZIX and on the real board (chapter 20 of [CONFORMANCE.md](CONFORMANCE.md)).

**Limits:** nothing is learned about what the sources of the compiler do not write.

## Before and after a change

After a change of the compilers, the version from before and the present one compile the same sources, and what comes out is compared. One command shows all of this.

```
KU_BEFORE=main cargo test --release --test before -- --ignored --nocapture    # against main, about 4 minutes on 4 cores
```

| What it shows | What to look for |
|---|---|
| Whether the executables are the same | After a change that has nothing to do with the code that is made, not a byte differs. If one does, the change reaches further than was thought |
| The size of the compiler | The bytes of each stage, and how many more or less |
| The cycles it takes to compile | For each stage, and how many more or less |
| The free memory of each stage | The bytes left when it was shortest, and what was being compiled then |
| How much goes into one function | How many still compile, for 24 ways of writing |

This is done with the Rust version and with the ku version. They compile the compiler itself, `tku` and the examples from before, with other settings such as `-O0` and `--plain` too. The sources from before are taken from Git into `target/before` and built there. `KU_BEFORE` can be a branch, a tag or a commit, and is `main` when nothing is said.

It fails when a stage has less than 4,096 bytes left and less than before, and when less goes into a function than the number that is set for it. Executables that differ are only shown, because after some changes, as to the optimizations, they should.

## Limits and free memory

The ku version works within 64KB, so a program can be too large for it. Then it has to stop and say why. It must not make wrong code.

`what_is_too_large_is_told` makes programs large in 15 ways: terms, parentheses in parentheses, loops in loops, variables of owned types and others. It looks for the largest size that still compiles, and then tries one below it, that size, one above it, and more up to five times as large. Each has to run correctly or stop with a reason. The test also fails when the largest size gets smaller than a number that is set for it.

`compiles_itself` also measures the free memory while the compiler compiles itself.

| What | At least | Why |
|---|---|---|
| Each stage | 4,096 bytes | The compiler will grow. This tells before there is no room left |
| The first half of `ku-borrow`, while it makes the trees | 256 bytes | It takes over the memory of `ku-parse`, so what is free is what lies between its own end and that. `ku-decl` puts that memory far enough behind both stages, and it hardly depends on the program |

The stages of the ku version call themselves as they go through expressions and blocks, and when these are nested deeply the stack could grow over other data. So every function that comes back to itself has to look on the way whether there is enough of it left. `the_stack_is_asked_for` follows all calls in the machine code and checks two things:

- that there is no way back to the same function without looking
- that from one look to the next there is no more on the stack than the number that is set for the stage

What was found and is not fixed yet is listed in `KNOWN` in that test. Where calls through function values lead is not looked at.

That no stage touches memory outside of what it got is checked with a special set that leaves gaps (chapter 22 of [CONFORMANCE.md](CONFORMANCE.md)).

```
cargo test --release --test selfhost what_is_too_large_is_told
cargo test --release --test selfhost compiles_itself -- --nocapture    # also shows what each stage has free
cargo test --release --test selfhost the_stack -- --nocapture          # also shows the deepest way
```

**Found this way:** when the check of `Shared` was added, one level of nesting less could be compiled, and this test told. The stages now use less stack there, and the limit is what it was.

## Events and machine

The rules of safety (`src/safe/`) look at a row of events, and the proofs are about those. The machine code comes from the same tree on another way (`src/sema.rs`). `tests/moments.rs` compares the two, statement by statement: the calls cut a statement into pieces, and what the machine reads in a piece has to be read there by an event too (`src/safe/order.rs`). It tells four things: something is read too early, too late, or never, and an element of a list is looked up before a call and used behind it while no event holds it. The library, the examples, the compilers written in ku, the examples of the rules and programs made by chance are gone over.

**Limits:** only the order around calls is seen, not that of two reads without a call between them. Where a store goes is not compared. What is not in step yet is in `tests/common/moments.txt`; it is expected to be told, so the test fails once it is mended, and then the example goes to `tests/rules`.

## Proofs in Lean

Those of the safety rules that are easy to get wrong were checked with Lean, a proof assistant. There is a model of a small language for each, and a proof that a program that passes the check does not break, whatever it does.

| What | What was proved |
|---|---|
| Names for what is in an `enum` (chapters 6 and 26) | It does not become another variant while the name is used |
| `Shared` after memory was given back (chapter 28) | Within the ways of writing that are allowed for, no node that is gone is used |
| How long slices live (chapter 26) | No array or struct that is gone is used through a slice |
| When a range check goes away (chapter 27) | A check that was left out would not have failed |

**What was proved is a copy of the rules, not the compiler.** The models were written by hand, and there is no proof that they are the same as the compilers. If a compiler forgets to apply a rule, the proof does not tell.

Some things are not in the models.

- That of the range checks has no `u8` and `i8`, no bit operations, no `for`, no `match` and nothing of what is known of parameters
- That of `Shared` does not cover a node of memory that is given back later being put into a node from before. The check in the compilers can miss that too (chapter 28 of `LANGUAGE.md`)
- None has the machine code, the optimizations, the library or files with `unsafe`

These were checked by running examples.

**Found this way:** in the arithmetic that decides about range checks, 32767 stood both for "no upper end known" and for "32767 or more". Writing it down in Lean meant deciding which it was, and that showed the mistake. It also showed one in the first idea for fixing it. The places where a compiler forgot a rule about how long slices live, and the other kinds of mistakes, were found while preparing the proofs, by reading the rules sentence by sentence and running examples that might break them. No hole was found by a proof that got stuck.

The sources for Lean and their examples are in [proofs/](proofs). `cd proofs && lake build` checks all of it in less than a minute, and fails when a proof has a gap (`sorry`) or rests on an added axiom. [proofs/README.md](proofs/README.md) says what is proved, how far it goes and what to do when a rule changes.

## When a mistake is fixed

1. Cut the program that shows it down to a few lines
2. Add that example to the tests, and first see it fail with the compiler as it was. What concerns a rule goes into `tests/rules/`, where both compilers run it
3. Fix both compilers. Never make the test follow the output of one
4. Look for the same form of mistake elsewhere. Where all ways can be listed, try all of them, as the table of range checks does
5. Run the programs made by chance with other seeds than usual. If the generator does not write this form, add it
6. See that no right program is refused; that happens easily when a check for safety is added. The compiler itself, `tku` and the examples have to compile
7. Compare with the version from before, and see that nothing changed that was not meant to ([Before and after a change](#before-and-after-a-change))
8. Let the tests for what was changed pass ([Which tests to run](#which-tests-to-run))

## What is not checked

- Where both compilers and whoever read the rules have understood them wrongly in the same way
- Where the real machine differs from the emulator. What was tried on the real one is in chapter 20 of [CONFORMANCE.md](CONFORMANCE.md)
- Whether files with `unsafe` keep their promises. That is up to who writes them
- Programs that run out of stack. Nothing looks for that at run time
