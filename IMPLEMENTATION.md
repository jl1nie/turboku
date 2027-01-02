# How the compilers are made, and measurements

[日本語](docs/ja/IMPLEMENTATION.md)

How the compilers are made now, what is fast and what is costly. Nothing here is a promise; it changes. Unless stated otherwise, the numbers are cycles measured in the `rs6809` emulator, for the version at the time of writing.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

## 6. match

A `match` on consecutive values jumps through a table of addresses.

## 7. What keeping the order of evaluation costs

The compiler saves an earlier value in a variable only when a call comes later and the earlier value "might change". What might change is a global variable, anything behind a pointer, and a variable whose address was taken or that was captured from outside. Everything else compiles to the same instructions as before. The speed of the 23 comparison programs did not change; the stages of the compiler and `tku` grew by about 1%. If the order does not matter and the side with the call can be written on the left (`f() + p.n`), nothing has to be saved.

## 9. Speed of passing

Cycles measured in the prototype (including the work of caller and receiver):

| Size of the struct | By value | By `*T` |
|---|---|---|
| 2 bytes | 46 | 37 |
| 4 bytes | 73 | 38 |
| 8 bytes | 96 | 38 |

Returning a 4-byte struct takes 64 cycles, no different from the 64 for passing a `*T` and having it filled in. So **returning by value is fine, and for passing a reference is better**.

| Ways to return a value that may fail | Cycles | Bytes, returning + receiving side |
|---|---|---|
| A plain `u16` (0 taken as failure) | 33 | 1 + 14 |
| `Option<u8>` | 39 | 10 + 13 |
| `Option<u16>` | 46 | 12 + 13 |
| Write through a pointer and return `bool` (the C way) | 63 | 12 + 19 |
| Return a 5-byte struct | 100 | 25 + 21 |

`Option<u16>` is 3 bytes with its tag and does not fit in D. Split between B and X, it is faster than the usual way in C.

### A note about large copies (Rust version only)

Passing by value is the default, so large copies are easy to miss. **A function that takes a struct, tuple, enum or array of more than 4 bytes by value and only reads it gets a note.** Compilation goes on.

```
note: main.ku:9: each call copies the 6 bytes of 's', which is only read; 's: &S' lends it
```

There is no note where the copy is of use: when the value received is changed, stored, returned or passed on by value, or its address is taken. Owned types are never copied anyway.

## 10. Where the differences between environments are

The parts of code generation that depend on the environment are gathered in four places: addresses of variables, addresses of strings, the address tables of `match`, and the output format. The start-up code and the console are in files per environment (chapter 16). Two are supported, `multicomp` and `fuzix`; both make a single block at a fixed address.

## 11. Self-hosting

The present compiler is about 14,000 lines of Rust and does not fit as it is. The search for the best placement and the optimizations that look far ahead are the large parts, so on the board it is **one pass without a search**. The language does not get in the way: inference stays within a function and the grammar needs one token of lookahead.

**Done (2026-12-26).** The compiler written in ku compiles itself in an environment that imitates the calls of FUZIX, and the result makes the same thing again. What is in it, its size, and the grammar still missing are in chapter 22.

## 13. Speed of cleaning up

**Speed and size are the same as writing `close` yourself.** When a value is given away on only one side of a branch, rule 6 says the variable cannot be used after the branches meet, so it is cleaned up at the end of the other side. A flag to remember at run time "is it still held?" is therefore almost never needed. The exception is a loop that has both a way out that gives the value away and does `break`, and a way to end by itself; only then is a one-byte flag used.

Giving away an owned struct of 8 bytes takes 103 cycles including the taking apart by the receiver; copying it would take 132.

## 14. Speed of function pointers and closures

Cycles for a whole loop that adds 16 `u8`:

| Written as | Cycles | Difference per element |
|---|---|---|
| Directly in the loop | 284 | |
| A direct call of a function | 726 | 0 |
| A function pointer | 739 | +1 |
| An ordinary function lent to `&fn` | 792 | +4 |
| A closure | 798 | +5 |

These are with inlining (chapter 17) turned off. The ways of calling differ little; the call itself is what costs, about 28 cycles per element. With inlining, the closure row becomes 284 cycles, the same as the loop by hand.

## 15. Speed of 32-bit integers

| Operation (between global variables, including reads and writes) | Cycles |
|---|---|
| 16-bit addition (for comparison) | 21 |
| Addition | 46 |
| `c += 1` | 37 |
| Compare and branch | 51 |
| Shift by 8 bits | 62 |
| Shift by 3 bits | 140 |
| 16 × 16 → 32 multiplication | 205 |
| 32 × 32 multiplication | 551 |
| 32 ÷ 32 division | 2,875 |

Division is the plain method of subtracting one bit at a time and could be made faster.

Programs that do not use it are not affected. The 22 comparison programs made earlier had exactly the same cycles and sizes as before 32 bits came in.

## 16. The ku command

```
ku new hello      # makes hello/ku.toml and hello/src/main.ku
ku run            # compile and run on the spot
ku run -- a b     # pass arguments (when for FUZIX)
ku test           # run all tests
ku build          # write to build/
```

`ku new hello --target fuzix` makes one for FUZIX. A single file works too, as in `ku run FILE`; choose the environment with `--target fuzix` (`multicomp` if not written). `use` looks in the same folder and in the files of the environment.

The only settings file is `ku.toml`, with three items.

```
name = "hello"
target = "multicomp"

[deps]
ring = "../ring"
```

- **Dependencies are local folders only.** Such a folder is itself a project with a `ku.toml`, and the files in its `src` can be used with `use ring`. Nothing is fetched from a network. Circles among dependencies, and dependencies for a different target, are errors.
- The order of search is your own `src`, the `src` of the dependencies, then the files of the environment. If two projects have a file of the same name, it is an error; neither is chosen quietly. Only the files of the environment (such as `con.ku`) can be replaced by putting a file of the same name in place.
- A test is written `fn test_name() -> bool`. Tests are gathered from the files used by `main.ku` and from the `tests` folder and run one by one on a fresh machine. For one that returns `false`, the text it wrote is shown.
- Only functions, variables and strings that can be reached from `main` go into the result. Unused library functions and tests do not add to the size.

### Files per environment

What depends on the environment is in `targets/NAME/`. There are `multicomp` and `fuzix` now.

| File | Contents |
|---|---|
| `start.s` | Up to the call of `main`, and after it ends |
| `panic.s` | Writes the text of a `panic` and stops |
| `con.ku` | `putc` `getc` `write` (a slice) `putn` `puthex`. Only this file knows the address of the ACIA, or standard output |
| `os.ku` `os.s` | Files and exit (`fuzix` only; chapter 20) |

A program that uses only `con` runs on both without being rewritten. Three examples are checked to give the same output.

## 17. Inlining

A small function is put in place of its call. When a closure written on the spot is passed, the function it is passed to, such as `each`, is put in place as well. The meaning of the program and the way it is written do not change.

```
var sum = 0
each(&text, 6, |c| { sum += u16(c) })
```

This becomes the following loop with `sum` in a register. Neither the closure nor `each` remains.

```
main.1: addb  ,y+
        adca  #0
        cmpy  #text+6
        bne   main.1
```

### How it is decided

**Try it, and use it if it pays.** Both the inlined form and the calling form are compiled, and the totals of estimated cycles and bytes are compared. For a function used in one place only, the disappearance of the original counts as a gain.

After putting it in place, the following is tidied up.

- Known arguments are put into expressions, and loops with a known count are turned into counting form.
- When the target of a function pointer is known, it becomes a direct call, and inlining that is tried in turn.
- Variables that were lent, and fields of structs whose address is not taken, go back to being ordinary variables.
- Variables not in use at the same time share a place and a register.

A function that calls itself is not inlined. A function that returns in a complicated way and has to leave from the middle is inlined only when used as `return f(x)`.

### Speed and size

Small measurements (cycles; the size is of the caller only, without the function passed to or the closure):

| | Without inlining | With |
|---|---|---|
| Add 16, with a closure | 798 | 284 (the loop by hand is also 284) |
| Add 16, passing a named function | 739 | 467 |
| Pass an 8-byte struct by value and use it | 96 | 24 |
| Give away an owned value and take it apart | 103 | 14 |

Whole examples:

| Example | Without | With | `--size` |
|---|---|---|---|
| closures | 6,363 cycles, 457 bytes | 4,122, 401 | 4,592, 356 |
| notes (two projects) | 4,020, 508 | 3,134, 456 | 3,478, 439 |
| hello | 6,143, 423 | 5,657, 467 | 6,031, 406 |
| files | 2,918, 381 | 2,183, 425 | 2,714, 377 |

Of the 23 comparison programs only 3 gained, because the others are written as one function to begin with. `clamp` became 35% faster, `calls16` 25% and `memops` 7%; `clamp` grew by 50 bytes and `calls16` by 22.

### Is a setting for size needed?

**No new setting is added.** The existing `--size` applies to the decision about inlining as it is. All four examples became smaller with `--size` than without inlining. `--no-inline`, which never inlines, stays for comparing and for following one function at a time when debugging.

### When running on the board

Inlining is a separate stage between checking and code generation (`src/inline.rs`), and **without it the same program gives the same result**. If there is no memory to remember function bodies, it can be left out entirely.

It also goes together with "compiling one file at a time" of chapter 16. Then only functions in the same file can be inlined. To inline across files, the bodies of small functions would have to be written into the public part as well. That would pay if a function like `each` is in another file.

## 18. Speed of collections and iterators

Cycles for adding 16 elements (or counting to 16 and adding):

| Written as | With inlining | Without |
|---|---|---|
| `for` directly over an array | 284 | 417 |
| `sum(&buf)`, passed as a slice | 295 | 548 |
| `sum(&list)`, passing a list | 518 | 552 |
| An iterator (`for i in Count(0, 16)`) | 404 | 1,244 |
| The same as a `while` by hand | 359 | 359 |
| `push` and then `pop` | 70 | 106 |

Rows 2 and 3 differ only in whether `sum` was inlined. That is decided per place, in balance with the size.

The compiler's own source uses chains wherever nothing is lost by it. About 80 of its loops go over a list with `follow`: they are the same instructions as the `while let` they replaced, a little fewer where a second variable went away. `count` and `find` are used where they are not larger. All 13 programs together became 36 bytes smaller, and compiling them takes 0.03% fewer cycles. What was tried and taken back: `if xs.any(...) { return }` is 10 to 20 bytes larger than by hand, because the result goes into a variable first, and handing a closure to a function that visits the parts of a tree made `ku-opt` 1.8% slower.

Iterators are fast because, after `next` is inlined, the round trip of "making a `Some` and at once telling it apart" is removed. No `Option` remains, and it becomes an ordinary loop that uses no addresses.

### An iterator that walks a list

The next value is read not when returning but when asked again. If the body of the loop links `x.next` to something else, the walk follows the new link.

```
pub struct EachSt { at: Option<*St>, on: bool } next next_st
pub fn sts(l: Option<*St>) -> EachSt { return EachSt(l, false) }
fn next_st(w: &mut EachSt) -> Option<*St> {
    if w.on && let Some(x) = w.at { w.at = x.next }
    w.on = true
    return w.at
}
```

`on` is a mark that only tells the first time apart, and it does not remain in the result. After inlining, both compilers do the following four in order, and it becomes the same instructions as a `while let` by hand.

1. `a && let Some(x) = b` becomes an `if` inside an `if`, without remembering the answer as 0 or 1. When `b` has an owner, the front end makes these `if`s itself, with a mark (`FAIL`) wherever a part does not hold. The mark makes no code; the check of owners takes what holds there as the start of the `else`.
2. If a loop starts with `if on { ... }` and `on = true`, and `on` is false before the loop, `{ ... }` moves to the end of the turn. `continue` passes through it as well.
3. After `v = u`, if `u` does not change until `v` is no longer needed, they become one variable. The ku version also joins them when `u` is no longer needed.
4. In a loop that leaves when `v` is `None`, if the body does not change `v`, it is not tested again at the end of the turn.

`first.follow(|x| x.next)` needs none of these four: both front ends make the `while let` at once. The `Option` is copied into a variable, the test of it is the condition of the loop, and what the closure works out stands at the end of the body. When the body has a `continue`, that goes into the step of the loop instead. Behind a `filter`, a `bool` says whether the turn got as far as the links, so that what the filter leaves out does not move them on.

In the compiler these stand in the file that defines the list (`for s in tree.sts(l)`). A stage that uses the file but not the iterator still has its names in the table while it is compiled, about 15 bytes for each type and 11 for each function; nothing of it is in the result.

Reading the next value ahead and holding it is slower, because one more variable is needed all through the body.

The ku version decides whether to inline a small function by the size of its tree. Reads and writes of a struct lent with `&mut` become ordinary variables when inlined and shrink, so that much is subtracted before comparing. A function that is called in one place only goes there, unless that place is in one that is copied to several.

## 19. The size of assert

- Each `assert` adds, besides the condition, about 10 bytes and the string that names the place.

### What the check of the stack costs

`src/stack.rs` works on the finished instructions, after all optimization, so what each function has on the stack is counted exactly.

1. It follows all ways through each function and notes the most on the stack, and how much there is at each call. A call of a function that is a value may go to every function whose address is used for anything but a call.
2. Of the functions that come back to each other, it takes one after the other out until no round is left: first those that call themselves, then those that most ways go through. These are the ones that look. A jump with nothing on the stack (`tail`) is a loop and needs nothing.
3. For each of them it adds up the most that is used until the next one looks. For `main` the same is compared with the memory there is. Only if arguments and environment of FUZIX may leave too little does `main` look once.

| | Without | With |
|---|---|---|
| Programs without such functions (`sieve`, `crc`, `life`, `mandel`, `sort`, `chip8`) | | The same, byte for byte |
| `hello` (has a `gcd` that calls itself) | 621 bytes | 700 bytes: 9 for the check, 70 for the text and `panic` |
| `queens` | 4,555,043 cycles | 4,637,323 (+1.8%) |
| `fib(22)`, which does nearly nothing but call | 2,867,876 cycles | 3,326,380 (+16%) |
| The stages of the compiler in ku, made by the Rust version | 344,269 bytes | 347,000 (+0.8%) |
| These, compiling `sieve` with `-O0` | 3.94 million cycles | 3.97 million (+0.8%) |

If every function looked, the stages would be 7.8% larger and 12% slower.

## 22. The compiler written in ku

It is in `self/`. To fit in 64KB with room to spare it is split into small programs (stages) that run one after another. Once compiled with the Rust version, it can rebuild itself from then on.

```
ku [-O0 | -O1 | -O2] [-R] [-k] [-t TARGET] [-L FOLDER] [-o OUT] [FILE.ku | PROJECT]
ku -c [-t TARGET] [-L FOLDER] [FILE.ku | PROJECT]
ku -p [PROJECT]
ku -l [-t TARGET] [-L FOLDER]
```

`PROJECT` is a folder with a `ku.toml` (written as in chapter 16), or the current folder if nothing is given. It follows the dependencies and their dependencies, compiles everything, and puts the result at `PROJECT/build/NAME`. `target` is `fuzix` or `multicomp` (without a system); for a single file `-t` says it (`fuzix` if it is not there). For `multicomp` the result is called `NAME.bin`. `-R` removes the range checks (chapter 27). `-c` only looks for mistakes and makes nothing. Functions and variables that `main` does not use are checked with and without it. Only in the files that come with ku those are left out without it: the tests of this repository look at all of them. `-p` compiles nothing and prints, one per line, the name of the file that would be made, the source folder, and the library folders (`tku` uses it to find the file of a mistake). The stages of the compiler can be compiled in this form too, as in `ku self/parse`. `-k` only matters under NitrOS-9: without it the program is in one file with `kur` there (`OS9.md`, 3).

`FOLDER` is where the stages, parts and library are, `/usr/lib/ku` if not given. `ku kit FOLDER` in the Rust version prepares all of it. For a target other than `fuzix`, its parts and its library are in `FOLDER/TARGET/`: `parts`, `lib/`, and what `ku -l -t TARGET` makes of these, `heads/`, `code` and `facts`. The stages are the same for all. `parts` says which addresses there are and whether there is a header, so no stage knows the name of a target.

| Program | Folder | Job | Size (compiled with `-O2`) |
|---|---|---|---|
| `ku` | `self/ku` | Reads the arguments and `ku.toml`, and starts the first stage | 7KB |
| `ku-lex` | `self/lex` | Splits the source into tokens, checks the grammar, follows `use`, and replaces numeric constants by their values | 14KB |
| `ku-asm` | `self/asm` | Makes code of the functions in a program's own `.s` files (chapter 20). Only when there are any: `ku-lex` starts it in front of the next stage | 13KB |
| `ku-decl` | `self/decl` | Reads all declarations: what names mean, types, constants, parameters and results of functions, first values of variables. Writes what it has in memory to a file | 26KB |
| `ku-parse` | `self/parse` | Reads what the functions do and decides types there. Writes what it has in memory to a file | 39KB |
| `ku-borrow` | `self/borrow` | Makes a file of trees from that. Then checks that the original does not change while a view of it, such as a slice, is alive, and that no view outlives it (chapter 26) | 37KB |
| `ku-lower` | `self/lower` | Follows owned values and adds the calls that clean them up; turns `match`, 32 bits and large values into forms the later stages know | 38KB |
| `ku-opt` | `self/opt` | Simplifies the tree. With `-O1` and `-O2` | 32KB |
| `ku-gen` | `self/gen` | Makes instructions from the tree. Compiles fast | 18KB |
| `ku-gen2` | `self/gen2` | Makes instructions from the tree. Searches for good code. Takes the place of `ku-gen` with `-O2` | 38KB |
| `ku-cache` | `self/cache` | Uses the earlier result for functions that did not change. Before and after `ku-gen2` with `-O2` | 8KB |
| `ku-link` | `self/link` | Fills in addresses and makes the executable. Takes what is needed from the library made ahead | 7KB |
| `ku-list` | `self/list` | Shows the mistakes that the other stages found (`-e`); it has the texts for them. With `-S` it writes the program as instructions, with the lines of the source, before `ku-link` | 22KB |
| `ku-pack` | `self/pack` | Makes the headings, the code and the facts of the library ahead. Only with `ku -l` | 12KB |

What they share (trees, reading and writing, memory management) is in `self/common`, and what `ku-decl`, `ku-parse` and `ku-borrow` share (types, trees with types, how names and expressions are read) in `self/front`. The trees, and everything else that is linked, are nodes made by `new` (chapter 28), and what reads or changes them needs no `unsafe`. What does is gathered in short files, such as `mem.ku`, `fr.ku` (which kind of node a node is), `raw.ku` (what `ku-decl` leaves to `ku-parse`), `image.ku` (what `ku-parse` leaves to `ku-borrow`) and `ins.ku`.

The memory of a stage is one piece, used from both ends: what stays grows up from the start (`mem.keep`), nodes and other things for the function at hand down from the end (`mem.take`). Only `mem.ku` moves the two ends. It gives a value with an owner for a place on the way, and what was made since is thrown away when that value goes (`DESIGN.md`, 28):

```
fn only_x(e: Shared<tree.Ex>) -> bool {
    let snaps = mem.kept()          // what is kept from here on goes at each `return`
    ...
}
let m = mem.mark()                  // the same for what is taken
if try_(site, k, o, a, b) && better { mem.stay(m) }     // but this is to stay
```

A stage replaces itself with the next through `execve`, so only one is in memory at a time. The commands have the form `ku-lex t main FOLDER... -- ku-decl t k k1 -- ku-parse k t k0 k1 -- ku-borrow k0 t k k1 -- ku-lower k k1 -- ku-gen k1 out -- ku-link out parts`; what follows a `--` is what is started next. They can also be run by hand one at a time.

FUZIX accepts up to 494 bytes of arguments in all for `execve`. So `ku` writes the arguments of the later stages in short form. `*lower` right after a `--` means "`ku-lower` in the same folder as the present stage"; `*.k1` elsewhere means "the first argument of the present stage with everything after its last dot replaced by `.k1`". The side that starts a stage (`self/common/src/next.ku`) turns them back into the full names. The name of the result can be up to 76 characters.

### Parts and functions in assembly

`parts` has what runs first, `panic`, the routines for multiplying and others, each as code with its name and a table of where addresses are in it and of what. The form is at the top of `src/parts.rs`.

Of a program's own functions `ku-asm` makes `OUT.a`, in the same form. When a file that is not of the library has an `extern fn`, `ku-lex` starts `ku-asm` with all that it got itself. That one starts the next stage when it is done and adds `-a` at the end of the arguments, by which `ku-link` knows that there is `OUT.a`. So for a program without assembly neither the stages nor their arguments change.

- `ku-asm` says at once when there is no `.s` file or no `name:`. A mistake inside of a function is written into `OUT.a`, and `ku-link` tells it only when the function is used: nobody knows that before.
- All branches begin as short ones, and those that do not reach become long, until nothing changes any more. That the code is that of the Rust version (`src/text.rs`) is checked by `tests/asm.rs`, with every instruction in every form and with functions made by chance.
- A program can have 200 of them, and with the parts they have to fit into what `ku-link` has free, less 8KB.

### The library made ahead

`ku -l` compiles the files in `FOLDER/lib` at `-O2`, all functions of them, and leaves three things. `ku kit` does this too. `-O0` takes them in place of the sources when they are there, which takes about two thirds off the work for a small program that prints something. `-O1` and `-O2` need the sources, because small functions are put into others. So does `-c`, and a program with a file of the same name as one in `lib`: the others in the library may use that one. The code in there has range checks, with `-R` too. When a file in `lib` changes, `ku -l` has to be done again.

- `FOLDER/heads` has the headings: a file for each in `lib`, with what others see of it. A `pub fn` is there as a `pub extern fn`, without what it does. Types and constants are there as they are. Variables, functions of its own and remarks are not, and a `use` only if a heading mentions that file.
- `FOLDER/code` has the code of all functions, with the addresses open and the names of the functions. The format is described at the top of `self/pack/src/code.ku`. `ku-link OUT PARTS CODE` reads the names and the addresses in it, and of the code only the functions that the program calls and those that they call.
- `FOLDER/facts` has for each function of the library which of its variables it changes, itself or in what it calls, and which ones its result leads to. A heading does not say that, but without it `ku-borrow` would miss that `fmt.digits` changes what an earlier result of it still shows. `ku-borrow IN TOKENS TREES OUT -a FACTS` reads it. The format is described at the top of `self/borrow/src/given.ku`. With `-l FACTS`, when the library is made, `ku-borrow` only leaves what it has noted of each function, and `ku-pack` works out the rest from that (`self/pack/src/facts.ku`): it has room for it, and `ku-borrow` does not.

A `pub var` or `pub let`, or a function with type parameters, cannot be made ahead; `ku-pack` says so.

### The instructions, for people

`ku -S` writes `NAME.lst` beside the program: its functions, texts and variables as instructions, with addresses and bytes, and before the code of a statement a remark like `; main.ku:12`.

- **The program is the same, byte for byte, with `-S` and without.** `ku-lower` passes the lines on (`LINE` in `self/common/src/tree.ku`), the stages behind it keep them in a table apart from the statements, and what that takes is left out where a stage decides by memory or size. In `OUT.s` they are records `L`.
- Routines in assembly, and at `-O0` the library made ahead, are only named; the bytes of their addresses are `....`.
- What was put into another function at `-O1` and `-O2` has the line of the call.
- `NAME.o` is neither used nor made.
- In front of each instruction are its cycles. `5/6` is a long branch with a condition: 6 when it jumps. For `jsr` it is the call alone, without what is called. The test runs every instruction of the listings on the emulated processor and compares.

### Stopping a program

The program is not changed for the debugger. `ku-debug` (`targets/fuzix/debug.s`, 2KB) puts it at `$0100` as the system does, stays above it in the same memory, and watches it. `tku` starts it as `ku-debug NAME.dbg ./NAME words...`.

- **A stop is `swi3` in the place of the instruction.** It is there only while the program runs; when it waits, everything is as it was. `swi` is taken by the calls of FUZIX and `swi2` by those of OS-9. FUZIX has the vector of `swi3` in memory, and OS-9 has `F$SSWI` for it.
- **One instruction by itself** is copied to a place of `ku-debug` with `swi3` behind it, and runs there. An address relative to PC is worked out anew. Branches, calls and returns do not run at all: where they go is worked out. So a step writes nothing into the program.
- **A step** repeats that until a statement begins. Where they begin is in `NAME.dbg`, which `ku-list` writes beside `NAME.lst`. A call of a function without statements (the library) runs through.
- **To run until a call is over,** the address on the stack is replaced by one of `ku-debug`. A stop there would not do: `swi3` is two bytes, and behind the call may be a single `rts` with another function after it. When the program stops earlier, the address is put back. A jump to another function (the last call at `-O2`) is treated in the same way.
- **Where the first instruction of a statement has one byte and somebody jumps to the next one,** no stop is possible. The remark in `NAME.lst` ends with `-` there. Steps still stop at it.
- What `ku-debug` says goes to 2, between what the program writes: 27, 0, `D`, the 12 bytes of registers and the stack. The answer comes from 3, another pipe: what to do and up to 8 addresses. When `tku` closes the pipe, the program ends.
- `tku` finds the line for an address in `NAME.lst`. The addresses go up there, so it looks in the middle first and reads only a few hundred bytes.

### Using the earlier result

Compiling with `-O2` leaves a `NAME.o` next to the result. At the next `-O2`, functions that did not change skip `ku-gen2`, and their instructions are copied from there.

- What is compared is the very tree that `ku-gen2` reads, byte by byte, with symbols matched by name and not by number. Small functions have already been inlined by `ku-opt`, so if one that was inlined is changed, its users are compiled again too.
- **The result does not differ by a single byte from compiling everything from the start.** `NAME.o` can be deleted; without it, everything is compiled.
- It is not used if `ku-gen2` is not the same as before, if the file is incomplete, or if its format has another version. Whether `ku-gen2` is the same is told by a sum over it, which is in `NAME.o`. `ku-gen2` works it out over itself, as it is in memory, and hands it to the `ku-cache` behind it; the one before it reads the file for that. Where there is no `NAME.o`, only the one behind it is started.
- When only one function was changed, `ku-parse` goes from 1.07 billion cycles to 490 million, and `ku-opt` from 870 million to 370 million. The first compilation takes 3 to 6% longer because of what it keeps.
- `NAME.o` is 104KB for `ku-parse` and 8KB for `ku-link`.
- `-O0` and `-O1` neither make it nor use it.

The format is described at the top of `self/cache/src/main.ku`. Symbols are held by name and each function stands alone, so it can also serve when compiling and linking file by file is built.

### Levels of optimization

| | What it does | Speed (cycles, with gcc 4.3.6 as 1) |
|---|---|---|
| `-O0` | Turns things into instructions as they are. The two most used variables go in U and Y. A value just written is not read again. Multiplying by a constant up to 255 calls no routine: it shifts and adds on the spot, or uses `mul` twice (common when indexing arrays of structs) | 1.42 |
| `-O1` | Arithmetic on constants, removal of unused assignments, inlining of small functions, turning array indexes into moving pointers. An array element that does not change in a loop is read once before it. Statements are ordered so that a value is used while it is in a register | 1.02 |
| `-O2` | In addition, makes several sequences of instructions for each expression and picks the fastest, and tries 1 to 5 choices of variables for U and Y, the likely ones first | 0.69 |

The comparison is the geometric mean over the 10 small programs whose gcc figures are published (`bench/game`). `cargo run --release --bin stages 0 1 2` measures it again. Against the normal settings of the Rust version, `-O2` is 0.86, a little faster.

Inside `-O2`:

- Instructions are first made as a sequence that still names variables by number; their places are decided at the end.
- For each expression, ways of making it are tried in turn (the order of adding, whether an address is held in X or D, whether a value is set aside first), and the one with the smallest total of cycles (and, with a small weight, bytes) is kept.
- It remembers what is in the registers and does not read the same value again. It also remembers which value the flags stand for, so a `bne` comes right after `dec 3,s`. Values read from memory, however, are forgotten at the head of a loop, so that a loop waiting for an interrupt to change something reads it on every turn.
- Rotations such as `(x << 1) | (x >> 7)` become `aslb`, `adcb #0`.
- From the finished sequence, instructions whose results are not used are removed, `ldb ,x` and `leax 1,x` are joined into `ldb ,x+`, and branches are made short.
- Then come shorter instructions for the same: `tfr x,d` and `std` become `stx`, `cmpb #1` becomes `decb`, and `ldd #0` becomes `clra` and `clrb`, each only when nobody needs what else it changes. A return that stands less than 127 bytes before is jumped to when it takes more than two bytes.
- A jump over one instruction of one byte is the one byte `$21`, at every level. That is `brn`, which never jumps, with the instruction as its distance. Listings show it as `fcb $21`.
- With `-O0` and `-O1`, a jump that is too far for two bytes goes by way of the next jump to the same place, if one is near enough. The address of an element of 2 to 4 bytes is made with `abx`, once for each byte.
- Parameters saved at the start are pushed together under the return address with `pshs`.
- What a function does first (push U and Y, make room on the stack, put the parameters in their places) is moved to where it is first needed. A way that ends before that has only its `rts`, and reads through the pointer that came in X; the other ways do the same as ever, only later, so none is slower. It can wait until something uses U, Y or the stack, or changes a register with a parameter in it that is still wanted, or until a way joins on which it is done already. Where a way without it joins and nobody needs it any more, it is undone before that (the only case in which a way becomes a little slower). The variables for U and Y are chosen before this, as if everything were done at the start.
- Variables without a first value are written out together, first, by `ku-opt`. `ku-link` lays them out in that order, so `ku-opt` knows the distances between them. If arrays read with the same index lie within 127 bytes of each other, one pointer reads them all (`sw[j]` becomes `24,u`).
- An index multiplied by a large number (such as `i * 4051`, which would call a routine) is added to on each turn (`ku-opt`).
- A value read by the condition of a loop is used at the start of that turn too. The condition itself is read again on every turn, so a loop waiting for an interrupt does not hang. The flags from decrementing a counter are used by the next condition.
- In a short loop, if A is free, the count is kept in A and not on the stack.
- Comparing with a number whose low byte is 0 looks only at the high byte.
- The variables for U and Y are chosen from the two most used. First only the first is placed; if that is better, the second is placed with it. If the first does not pay, only the second is tried. As long as nothing is in Y, it is compared with the form with neither. If the first is a pointer it is assumed to pay, and the form with neither is not tried first, and not at all when that pointer is used 7 times or more and the function is not small. If a counter in U is compared with 0, the pair with U and Y swapped is tried as well. Once one is chosen, variables not needed at the same time go into the same register. If a different choice leads to the same placement, it is not compiled again.
- The stretch in which a variable is used is remembered by statement number. A variable that first gets its value in a branch of an `if` or `match` inside a loop, and is used only in that branch, lasts to the end of the branch. If it is used elsewhere too, it is taken to last through the whole outermost loop (`fun.ku`; the same for `-O0` and `-O1`).
- When counting uses, the right side of arithmetic and comparisons is not counted (except for multiplication and division). It can be used straight from memory, as in `addd 2,s`, so putting it in a register would be slower.
- If a number is first and other variables go into the same register, the choice without the first is tried too; otherwise there is no telling which of them brings the gain. If leaving it out is better but only by up to about 4%, the first is tried in the other register.
- In an expression with four or more additions or logical operations in a row, only the inner three are tried in various ways; the rest are added from left to right. Trying at every level would use 90 bytes of stack each, and time as well.

Almost all the time of `ku-gen2` depends on the number of these trials. The total cycles for compiling the seven stages of the compiler with `-O2` were 11.4 billion when 9 choices from 5 candidates were tried, 5.0 billion with 2 candidates, and 3.8 billion with the order above (all compiling the source of the same moment). The last change made the resulting programs slower by 0.05% in the geometric mean of the 23 comparison programs. Later the second one alone was left out where the first pays: of 274 times it was the best 11 times. That saves another 1.5 to 4%, the 23 programs stay as they are, and the compiler itself becomes 0.03% slower. Trying a third candidate would make them 0.5% faster but take 30% more time, so it is not included (`insertion_sort` alone would become 10% faster).

The direct page is not used. Measured on the compiler itself, moving to the direct page would save 2 to 5% even if every variable could be moved, and only 0.02 to 1.2% if limited to functions that call no others. The 6809 version of FUZIX saves DP, but its interrupt handler checks for the `$7E` at address 0, so using it would need a `$7E` at the start of the direct page.

### How the early stages proceed

1. `ku-lex` follows `use` from `main`, splits all the files into tokens, and writes them to one file, used files before their users. Numeric constants are replaced by their values here, and their names do not remain. The strings of `print` and `format` are split here as well. It also goes through the grammar of every function, used or not, with one token of look-ahead (`self/lex/src/form.ku`), and writes the tokens in the order in which the next stage needs them.
2. `ku-decl` reads the declarations of all files, used or not: first the names from the tables, then what is in structs and enums, then constants, then parameters and results of functions and the types of variables, and at the end the first values of variables.
3. `ku-parse` puts that back where it was. Starting from `main`, only the functions used are read, one by one, by going back to where they are. When what was made of a function has been written, all the memory used for it is thrown away. Then come the functions that nobody uses, but for those in the files that come with ku (`ku-lex` marks these: they are from the last folder), behind a record `N`: they go through the same stages up to `ku-lower`, so that their mistakes are told, but `ku-lower` writes nothing of them. What they call does not count for what is known of a parameter (chapter 27). With `-c`, everything is read as if it were used.
4. `ku-borrow` reads that back, again one function at a time, writes the trees that the later stages need, and gives the memory back. Only then does it read those trees and look after views. The two halves are never in memory together.

A mistake is reported as `file.ku:line: reason`. If it is inside a function, that function is dropped and the next one is read, so there is one per function and up to 10 together. Each body is checked alone, and only the types of parameters and results of other functions are looked at, so there are hardly any false mistakes caused by another. Behind a mistake in a constant, a variable or the parameters of a function it goes on with the next declaration as well, and then with the functions. In these cases it stops there:

- Mistakes in a struct or an enum, and mistakes in tokens (such as an unclosed string).
- When the brackets do not match and the end of the function cannot be found. The mistakes of grammar found until then are said.
- Mistakes with owned values, variables used before they have a value, and functions that end without returning one are checked by `ku-lower`. It is reached only if no mistake of type or grammar remains.

Mistakes found are collected in the file that would have been the output (`k1` above, for `ku-decl`, `ku-parse` and `ku-borrow`). A few can be told only when a function has been read to its end, such as a number that does not fit the type found for it, and `ku-borrow` finds those while it makes the trees. So `ku-parse` goes on to `ku-borrow` even with mistakes, hands over the functions without any and says how many there were, and those of all are told at once. `ku-decl` hands its own on to `ku-parse` in the same way. At the end `ku-list` is started with `-e`, sorts them by line and prints them. Only `ku-list` has the texts, about 9KB, so they are in memory only when there is something to tell; the other stages write numbers. The way back out of the middle of a function is `self/common/src/catch.ku`.

### Interrupts

`ku-lex` reads all the words of chapter 29 and writes them as what the later stages know already, so `ku-parse` gets no larger.

- `atomic { B }` becomes `{ let HELD = e; B }`, where `HELD` is a variable with the name `"atomic { }"`. In a program for the bare board with an `interrupt fn irq()` or `firq()`, `e` is `atomic$.off()`: a value with an owner, and when it is dropped interrupts are as they were (`targets/multicomp/atomic$.ku`). In all other programs, and in the body of the function that the interrupt calls, it is a 0 of one byte, and `ku-lower` leaves the variable out.
- An `atomic { }` inside of another one is only a block.
- To know whether `off()` is needed, `ku-lex` reads the files of the program once before it makes tokens of them.
- `interrupt fn` and `atomic var` put a mark on the declaration. `ku-decl` checks that an `atomic var` holds no views, and `ku-tree` the other rules (`self/tree/src/judge.ku`). For it, what looks at an `atomic var` looks at `HELD`: if it is kept longer than the block, it is a mistake by the same rule as for any other variable.

The function that an interrupt calls is compiled as an ordinary one. `ku-tree` puts a dot behind its name (`main.irq.`), and `ku-opt` keeps a function with such a name though nobody calls it. The stages that make code write a record `I` to `OUT.s` (the number of the symbol, and 1 for a FIRQ). If there is one, `ku-link` adds `irq.` and `firq.` of `parts`. They run before `main`, write the vector and set the mask to 0. When an interrupt comes, a few instructions in them call the function and go back with `rti`.

### Files between the stages

From `ku-lex` to `ku-decl` and `ku-parse` goes a file of tokens. Names are numbers, and a line number appears only where the line changes. A constant becomes `TYPED` (type and value). The numbers are in `self/common/src/token.ku`. The first two bytes (`K` and the version) are followed by four that say where the table of names is (known only at the end, so it is filled in before closing).

What syntax alone can tell is decided in `ku-lex`, and what needs types in `ku-decl` and `ku-parse`. The form is still a row of tokens and not a tree, but in an order that lets them read it once, without looking ahead or going back:

| Source | In the file |
|---|---|
| `let P = e else { B }` | `let`, `else`, `e`, `B`, `P` |
| `if let P = e`, `while let`, `&& let` | `let`, `e`, `=`, `P` |
| `for P in e { }` | `for`, `e`, `in`, `P`, the block |
| The last statement of a block whose value may be wanted | `LAST` in front |
| `else` on the next line | The new line is left out |
| A function or variable | `TITLE` and its name in the program (`file.name`) in front, so nobody has to look the name up |
| A mistake of grammar | `WRONG` and what was expected; the rest of the function is left out. `ku-parse` says it when it gets there |

`ku-lex` keeps the tokens of one declaration in memory to change their order, under 2KB for the largest function of the compiler. The names declared are in tables of their own, each with what it is, where it goes on and its line.

An integer whose type is still open counts as two bytes where a part behind it gets its place, as in `let w = (0, a[..])` with `w.1`. If it turns out to be of another size later, `ku-parse` reads the function once more, with that size known from where the integer begins (`holds` in `self/front/src/sy.ku`). It remembers 8 of them in a function; with more it says "too many at once", and one with its type written helps.

From `ku-decl` to `ku-parse` goes what `ku-decl` has in memory, without changing its form: declarations, files and types. `ku-parse` puts it at the same addresses, so the pointers in it stay right. For that the place has to be free in both stages, and in `ku-borrow`, which gets the same from `ku-parse`. So `ku-decl` begins with it behind the larger of the two: it looks how large `ku-parse` and `ku-borrow` are in its own folder, and no number for it stands anywhere. The first values of variables are in the file before that; `ku-parse` copies those of the variables that are used. The first four bytes behind the version say where the memory begins. It is written and read in `self/front/src/raw.ku`. Stages of different versions cannot be mixed: they stop with "ku-decl and ku-parse do not belong together".

From `ku-parse` to `ku-borrow` goes what `ku-parse` has in memory, without changing its form. For each function that is the types and the tree of that function, and at the end of the file what all functions share: declarations, files and types. The first four bytes behind the version say where that end begins. `ku-borrow` puts all of it at the same addresses, so the pointers in it stay right. That works because `ku-borrow` and its variables end before that place, as `ku-decl` has seen to; if they do not, it stops with "ku-parse and ku-borrow do not belong together". What all functions share grows until the last one was looked at, maybe into a place where a large function has been: then there is too little memory, and it stops with "out of memory". The strings are in their final form already, and so are the first values of variables, except that a function in one is still the address of its declaration: functions and variables get their numbers in `ku-borrow`. What the two have to agree on is `self/front`; the file is written in `self/parse/src/put.ku` and read in `self/borrow/src/trees.ku`. It is larger than the trees, and is deleted as soon as they are there.

From `ku-borrow` to `ku-lower` goes a tree with types. For each function: `F` (`U` in a file with `unsafe`, `L` if only its own file can call it), its number, its name, the type of the result, for one that returns a value the name of the file and the last line, the table of variables, and the statements. Strings go in where they are used. The numbers of statements and expressions are at the top of `self/front/src/fr.ku`.

A function that touches owned values, or has variables without a value, is preceded by an `O` record and forms one unit with the closures in it: `O`, the number of closures, the name of the file, the first line, the last line, and then the `F` records. Within it, there is more:

- An owned type has the top bit of its kind set and is followed by a number. The first time a number appears, its contents (the function that cleans up, the list of places where there are owned values, for a tuple also how many it has) are written once.
- Of a type in memory with a `[]mut` in it, bit 5 is set as well. Of its contents nothing is written, as there is nothing to clean up.
- The place of a variable says which variable it is the whole of, or a part of.
- Statements have line numbers, the beginning and end of variables, and a mark where a variable is taken apart. The names given to its parts are the statements just before the mark. What becomes of the parts without a name is not said.
- An `if` or the like that is a value has a variable that takes it: its beginning, the statement with an `INIT` of the variable on each way, and then the variable, all in one `DO`. Which statement is the last one of its block, `ku-lex` has marked. The Rust version declares a variable and assigns to it.
- At the end of `F` is a table of the numbers, names and places of the variables to watch.

`ku-lower` goes over the tree twice (`self/lower/src/moves.ku`). The first time it numbers the places where cleaning up may be done and makes variables for values without names, also for the parts that got none when a value was taken apart. Which variant is there it sees from the `match` or `if` around the mark. The second time it writes a sequence of events (hold, give, look, branch). `check.ku` looks only at that sequence and decides the mistakes, and what is cleaned up where. Finally the calls are put in at those places. This is done in `ku-lower` and not in `ku-parse` because there is more memory to spare.

After `ku-lower` it is a tree of the following form.

It starts with `K`, the version number 1 and the number of symbols (2 bytes), followed by a record per symbol, and ends with 0. A number is one byte up to 127, and above that two bytes with the top bit set ("number" below). Every record starts with its kind, the number of the symbol (number), and the name (length and characters).

| Kind | What follows |
|---|---|
| `S` string | Nothing. The string itself is in the place of the name |
| `G` variable without a value | The size (2 bytes) |
| `D` variable with a value | The size and a sequence of blocks: a length of 1 to 254 and that many bytes, or 255 and the number of a symbol (whose address goes there). Ends with 0 |
| `X` function written as instructions | The kind of the result, the parameters |
| `F` function | The kind of the result, the table of variables, the variables that are parameters, the statements |

An expression is one byte with the kind (low 6 bits) and the size (high 2 bits, 1 or 2), followed by its value and children in order. The numbers of the kinds are in `self/common/src/tree.ku`. After a call that does not return comes `NEVER` (16), and the later stages make nothing beyond it. In this form 32-bit values are already split into two of 16 bits. The Rust version can read and write the same file (`src/irfile.rs`), so the stages can be swapped one at a time for checking.

The last stage is given three files. `OUT.t` has the instructions, `OUT.r` the pairs of a place to fill and what it refers to, and `OUT.s` the address, size and so on of each symbol. `ku-link` deletes them when it has read them, and `OUT.a` with them.

In `OUT.s` a function is an `F`, and a variable with a value or a text is an `A`. `ku-link` reads the machine code of the functions, of the parts in assembly and of the library made ahead, and decides which functions look for the stack, as `src/stack.rs` does in the Rust version (`self/link/src/stack.ku`). The other stages know nothing of it.

- It follows the calls from `main` on, and where one leads back to a function that is on the way, that function is taken. Then those go that no round needs. They may be others than in the Rust version, but what they see to is the same.
- The check is not in the function. All of them are behind the functions: `cmps`, `blo` and a `jmp` to the function, 9 bytes, and who calls it goes there. So no function moves by a byte, and the listing of `-S` and the table for the debugger stay right. A `jsr` in the listing shows the address of the function itself.
- When the memory of a program grows while it runs (`os.memory` and the like) and more than 16 functions look, 24 of them share one comparison: then it is 5 bytes for each, and 12 cycles more. The stages of the compiler are like that.
- What is left free for interrupts is 2 bytes more than in the Rust version for an IRQ and 6 more for a FIRQ: the vector leads to code that calls the function with `jsr`, and for a FIRQ saves A, B and X before that.

### Measurements

Sizes when compiled by itself (bytes), and cycles to compile (all stages together, in millions).

| Stage | `-O0` | `-O1` | `-O2` | To compile with `-O0` | With `-O1` | With `-O2` |
|---|---|---|---|---|---|---|
| `ku-lex` | 16,496 | 15,770 | 14,436 | 178 | 248 | 446 |
| `ku-decl` | 30,903 | 28,691 | 26,373 | 400 | 547 | 901 |
| `ku-parse` | 45,130 | 42,364 | 39,501 | 543 | 765 | 1,271 |
| `ku-borrow` | 44,685 | 40,611 | 37,434 | 557 | 802 | 1,381 |
| `ku-lower` | 45,097 | 41,651 | 38,999 | 510 | 773 | 1,339 |
| `ku-opt` | 38,463 | 34,783 | 32,806 | 451 | 708 | 1,239 |
| `ku-gen` | 22,148 | 20,481 | 18,882 | 265 | 376 | 631 |
| `ku-gen2` | 44,906 | 41,820 | 38,867 | 539 | 791 | 1,387 |
| `ku-link` | 8,926 | 8,389 | 7,237 | 99 | 136 | 250 |
| `ku-cache` | 9,152 | 8,690 | 7,721 | 126 | 173 | 317 |
| `ku-list` | 25,419 | 24,224 | 22,590 | 223 | 302 | 540 |

- With `-O1` and with `-O2`, compiling again gives the same result to the byte. Stages made with `-O0` are too large to compile the compiler; they are for smaller programs.
- These are for a first compilation, without an earlier result. `-O2` includes what is kept for the next time.
- The cycles were measured in the environment that imitates the calls of FUZIX, running the stages as `ku kit` makes them: compiled by the Rust version with `--size`, putting only very small functions into those that call them. Time for reading and writing the disk is not included. Most of the time of `-O2` is spent in `ku-gen2`.
- Memory is shortest when `ku-parse` compiles `ku-borrow`, which has the most declarations: about 4.6KB left when made with `-O2`, 1.7KB with `-O1`. `ku-decl` has 5.6KB and 2.7KB left there. `ku-borrow` works in two halves. While it makes the trees, what `ku-parse` had is there as well, so it has what is between its own end and that: 1.7KB when made with `-O2`, 1.4KB with `-O1`, about 260 bytes with `-O0`. `ku-decl` sees to it that it is not less, however large the stages are. A larger program needs no more of that, only a longer name does, and names have at most 59 characters. So this does not count for the 4KB below. `ku_borrow_is_smaller_than_ku_parse` tries it, and fails below 256 bytes. In the other half, when it looks at the functions, a larger program does need more: 4.7KB are left with `-O2`, 1.5KB with `-O1`. Declarations have only the fields their kind needs (constant, variable and function 6, type 12, `own struct` 14 bytes), which file one is of is told by where it lies, and identical parameter lists are stored once. Where a function is in its file is only there until its parameters were read, which then take that place; when its body is read, it is looked up in the tables of declarations that `ku-lex` has made (`place` in `self/front/src/syms.ku`). Fields of a struct and variants of an enum lie side by side (4 bytes each, 2 for a value a variant holds), and where the next one is is remembered as a distance. Strings are read into the start of the free memory and then copied into the tree. There can be up to 216 types while compiling one function. The marks for following owned values (line numbers and the like) are attached only to functions that touch such values. For `ku-gen2` it is short when compiling TurboKu: about 5.3KB left when made with `-O2`, 2.4KB with `-O1`. `ku-opt` has 5.7KB and 3.7KB left. An instruction takes 7, 9 or 11 bytes, as its operand needs, and a large function has more than 500. The tree of that function is there at the same time, so `ku-opt` puts nothing more into a function when its tree would get larger than 3,440 bytes. `ku-lower` has 4.7KB and 2.0KB left. It needs much more for a function with values that have an owner, as it follows all variables there: so a large function gets such a value from a small one around it (`turns` and `turn` in `gen.ku` of `ku-gen2`). `compiles_itself` fails when any stage has less than 4KB left (for `ku-borrow` in its second half) while the `-O2` compiler makes the next one: that is the way that has to stay open.
- FUZIX guarantees 1KB of stack. The stages need more, as what nests in the program nests in them, so each keeps memory for it with `mem.start(keep)`: 1.0KB to 4.9KB (the paths in the arguments use the same space). A program that nests even deeper stops with "stack overflow". That is the check that every program gets ([chapter 19](#19-the-size-of-assert)); nothing in the source of a stage looks for the stack. If what is kept is less than what is needed until the next function that looks, `os.memory` makes it more. Who writes a mistake, and who starts the next stage, needs nothing of the functions on the way any more, so that begins right below `main` (`catch.alone`): else every function that may find a mistake would have to leave room for it. The test `what_is_too_large_is_told` tries 14 ways to get too large, just within what works, at its end and beyond it, and `compiles_itself` does the same with the compiler made by itself. `ku-lower` gives what a function does not need of the stack to its nodes (`lend.ku`): most functions are either large or deep.
- Where something stands in a file of tokens is a number of 16 bits, so one source file has at most 65,535 bytes of tokens. That is about 60KB of source; remarks and blanks do not count. `ku-lex` says when a file is larger, and the program can have more of them. What is counted in a byte is checked in the same way: an enum has 1 to 256 variants, as in the Rust version. The tests `a_file_that_is_too_large_is_told` and `as_many_as_a_byte_counts` try these numbers.

## 26. How views are checked

`src/borrow.rs` in the Rust version and `ku-borrow` in the ku version line up the events of each function (make, use, change, call, end of scope) and follow them along the branches. One mistake is given per function, the one on the topmost line. Only changes to global variables made further down in calls are given together at the end. For that the ku version notes of each function which globals it changes and what it calls (`self/borrow/src/facts.ku`). Nobody asks for it before the last function was read, so what is more than 512 bytes waits in a file, under the name of the one that `ku-parse` wrote: at most 5.7KB for a stage of the compiler, in 11 pieces. Where the facts of each function are is noted when all of them are back in memory.

- A value that is copied out of a global variable or from behind a parameter may have slices in it. Nobody knows where these lead, but it is not to the place they were in. So they are looked at as leading to something *behind* that place (`DEEP`): the place itself may get another value, as in `if let Text(s, n) = t.is { t.is = Text(s, n + 1) }`, while a change through a slice that is there counts.
- A value with a `[]mut` in it moves like one with an owner. `src/moves.rs` and `ku-lower` follow it, only that nothing has to be dropped. What is left to check here is the borrowing: when a `[]mut` goes to a call or is taken as a `[]T`, that is a view of what the variable leads to, as with `s[..]`. What is reached through `&` or a `[]T` gets the type of a slice to read as soon as it is found there (`found_in` in both front ends), so nothing can be changed from there. Whoever is lent a value with a `[]mut` in it has a view of what that leads to as well, and it counts as a change there if the value is lent to be changed.
- An address leads to the place, and with it goes what a value there has in it (`INNER`). Who may change the place may not change that because of it: whether it may was settled when that was made.
- What has an owner is used at the end of its block, at `return`, `break` and `continue`, and where it is overwritten, and the function that cleans it up is called there. Whether a variable gave its value away is known only as long as one event comes after the other; behind a branch it counts as still there. For that, `ku-borrow` puts a mark into the trees where a variable is taken apart, next to the one where its block ends; `ku-lower` skips both.

Whoever leaves a turn of a loop with `break` or `continue` does not come by the ends of the blocks in it. The variables in them are gone all the same, so an end of scope is put in where it leaves too. What looked at a variable is remembered after the variable is gone, until the next turn begins; without that, a later use would not be noticed.

What is written through a pointer belongs to the variable that it leads to. Where the source tells which one that is, as in `let p = &x`, reading through `p` uses `x`.

A name that a pattern has with `&` is a pointer to the value inside the enum, set where the arm begins; the enum itself is not copied. For the check it is a view of what was matched. So that two names of one pattern, or a name and another field of the same struct, do not get in each other's way, each view also has the way that leads to it: which pattern and which value in it, or which variable and which field. Where two ways part at the same pattern or the same variable, they are two places. Up to four steps are kept; beyond that they count as the same place, which may refuse something that is right but never lets a mistake pass.

It pays where the values are large: looking at one byte of an array of 40 bytes in an enum takes about a ninth of the time (14,963 cycles against 134,540 for 200 times). Adding 1 to a `u16` is also faster than putting in a new value, by about a seventh in a loop over 16 enums: a pointer that is only read and written a few bytes behind another one gets no register of its own, since `ldd 1,x` adds the distance itself (`beside` in `self/opt/src/opt.ku`, `consts` in `src/inline.rs`).

## 27. When range checks disappear

For integers in a function that nothing else can change, and for lengths of slices, what is known in the form "`a + number <= b`" is followed in the order of the statements. Knowledge grows with the conditions of `if`, `while`, `&&` and `||`, with assignments, and with the checks that were passed; it is forgotten when a variable changes. None of the following indexes has a check.

```
for i in 0..s.len { t += s[i] }
while i < s.len { t += s[i]; i += 1 }
while j > 0 && a[j - 1] > k { a[j] = a[j - 1]; j -= 1 }    // if j starts inside a
while lo < hi { let m = (lo + hi) / 2 ... a[m] ... }       // if a is an array
a[n & 7]   a[n % 8]   if n < s.len { s[n] = 0 }
if i >= s.len || s[i] != c { ... }
let n = min(s.len, 8); for i in 0..n { a[i] = s[i] }
```

(The `;` stands for the end of a line, to make it easier to read.)

The following is not known, so the check remains: an index that uses a global variable, a variable whose address was passed, or one used by a closure; a promise that a parameter is always within the range, unless all calls can be seen (see "Ranges of parameters" below); a comparison with the count of a list (including the same index again after the first check); an expression whose addition might overflow its type; a division by what may be 0, since that gives the largest number (`a[n / z]`), and the rest of it, which is all of `n` (`s[n % s.len]`, unless `s.len` is known not to be 0); a variable that a block further on in the same expression changes (`a[i + { i = 0 ... }]`), since the value from before counts.

A check that remains is 7 to 12 bytes: a comparison, a branch and a call. If even one remains, the routine that writes the address and stops is added, about 130 bytes (about 50 of them shared with `panic`).

### How it is done

Marking and removing are separate stages. `ku-parse` marks every index that is not a number and does not go through a pointer, with kind 62 (less than) or 63 (at most). `bounds.ku` in `ku-lower` decides for each whether it is needed. For a loop, it verifies whether what is known at the start still holds after one turn, throws away what does not, and goes over it again. Up to 16 facts are remembered at a place; any more are taken as not known (which only leaves a check in). In the Rust version it is `src/bounds.rs`.

### Ranges of parameters

A function that is not `pub` can be called only from its own file, so all its calls can be seen. The least and the most that any call gives for each number, and for the length of each slice, are collected and taken as known at the start of the function.

```
fn place(row: u8) {
    if row == 8 { return }
    for c in 0..8 { if !up[row + c] { ... place(row + 1) } }      // up is a [15]bool
}
fn main() { place(0) }
```

It begins with `place(0)`, and each time a call passes something new the range is widened, until it no longer grows. If it keeps growing, it goes straight to the next number written in the function (or one beside it), and if that is not enough, to the end of the type. The example settles at 0 to 8, and the check of `up[row + c]` disappears.

- Functions whose address is used as a value, those called by `drop`, `main`, and those that are `pub` are taken to receive anything. The contents of other files are not looked at, so compiling one file at a time gives the same result.
- Relations between parameters (such as `i` always being less than `s.len`) are not remembered.
- In eight queens (`demo/race/queens.ku`) all six checks that had remained are gone, and it runs as fast as without range checks: with the ku version 4.57 million cycles (5.22 million before), with the Rust version 4.56 million.

In the ku version `ku-lower` reads one function at a time and keeps no trees, so it does this in three steps (`self/lower/src/reach.ku`).

1. It goes over the file once, as before. A function that only its own file can call is put off if one of its checks remains. The others are written at once. What functions that can get anything pass on is collected; of the rest only which functions they call is kept.
2. If any were put off, those and all functions that lead to them are read again from the file, until no range grows any more.
3. Those that were put off are read once more and written.

`ku-parse` marks such functions (`L` instead of `F`), the calls of them (kind 39), and the addresses of functions in the first values of variables (254 instead of 255). The table for all this has at most 2KB; what does not fit is taken as unknown. tku needs 1.4KB. `ku-lower` takes 41% longer to compile tku, which is 2% of the whole compilation with `-O2`; `queens` itself compiles faster than before, as there is less code.

## 28. Nodes in memory

A `Shared` is the address of its node, two bytes, and is passed and returned like a pointer. An `Option<Shared<T>>` is two bytes as well, and 0 is `None`. The node of a struct has its fields one behind the other. That of an enum has one byte for which variant it is, the fields that all have, and then the values of that variant only; there is nothing behind them, unlike with an enum that is a value.

`new Bin(line, op, f(), g())` becomes: the values into variables, a call of the function that gives the memory with the number of bytes, and each value put where it belongs. A value stays where it is and needs no variable if it is a constant, a variable whose address nobody has, or made of such: what gives the memory cannot change it.

For the check of views, all nodes of one type are one global variable that has no name, so the rules and the code are those of chapter 26. What `new` puts into its node does not count as a change, since nobody else can know that node yet. In the ku version up to 31 types of nodes are told apart in one program and the others count as one, which may refuse something that is right but never lets a mistake pass.

`ku-parse` gives a `Shared` to the later stages as the pointer it is. Only `ku-borrow` sees which it was, from the byte for the type.

**Marks.** For a function with a mark in one of its variables, the check of views follows each `Shared` from where it was got. It notes which marks were held then, a bit for each, so a function may have eight at most: with more it is refused, as in the Rust version. Places without a name count too, where the value waits in one: `replace` has two (the new value and the old one), an `if` that gives a mark has one, and `let _ =` has one. A mark that goes straight into a call has none, and a closure counts for itself (`marks` in `src/borrow.rs`). Where ways meet, a mark that was given away on one of them goes on the others, as `drop` does it. Then each mark is followed by itself: a `Shared` from its time that is still used where the mark goes is put on a list, with who gave the memory of the node, who made the mark and what was lent to it, and who got the mark. Which of these are mistakes is known at the end, when it is known of all functions whom they call and what they change. What a type of nodes leads to by its fields is worked out once, as a bit for each function that stands behind a `new`; in a program with marks there may be eight of these. A node that was just made is noted with its own only, until it gets a `Shared` that is followed. A function without a mark takes no more time than before. In the tree a type that is a mark says 2 in front of what drops it, where another own struct says 1, and what gives the memory stands behind that.
