# What was decided, why, and what comes next

[日本語](docs/ja/DESIGN.md)

Why the rules of `LANGUAGE.md` are as they are, and what is not decided yet. The mark after a heading: **decided**; **candidate**, a proposal that has not been built; **open**, a question that needs an answer.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

## 1. Aims (decided)

- Machine code for the 6809 directly from a statically typed language with type inference. No virtual machine at run time, no garbage collector, no resident library.
- A program is as large as what it uses. The routines for multiplication and division, too, are included only if used.
- To be rewritten in itself and to compile on FUZIX and OS-9 Level 2 (chapter 11). **Done**: it compiles itself on FUZIX, and with the same executables on NitrOS-9 Level 2 (`OS9.md`), both on the board.

## 3. Types on other machines

- Decided: lengths, places and addresses are `usize`, which is as wide as an address of the target. It does not mix with `u16` on the 6809 either, although both have 16 bits there, so that a program that compiles for one machine does so for the other.
- `sizeof(T)` and the `len` of an array are constants without a type, as before.
- The limit of 65,535 bytes for a type comes from the width of an address, and is a larger one where that is wider. So it is no rule of the language but stands in `ABI-6809.md`.
- What gives memory (the function behind `new`, a global array) gives an address where any type can lie. On the 6809 every address is one. On the 68000 two bytes and more need an even one, and programs that are written now should be right there too. `arena` can round up on its own, so nothing that uses it changes.

## 4. Inference only within functions (decided)

The reason: nothing spreads outside a function, so only the information for one function has to be remembered, and a small machine can compile it. It is also easier to see where a mistake is.

## 7. No statements in the middle of an expression (decided)

A block could stand wherever a value can. So `see(&f, { close(f); 1 })` closes a file while it is lent, and `c && { s = b; true }` sets a variable that may stay without a value. The checks for owners and views had to follow statements in the middle of an expression, and of the nine holes that were found on one day, four came from there.

| Question | Compared | Taken, and why |
|---|---|---|
| Blocks with statements | Everywhere, with more checks; only as all of a value | Only as all of a value. In 218 files with 38,725 lines there was none in the middle, and it is hard to read |
| `if` and `match` there | Not at all; if each way is one value | If each way is one value: `f(x, if c { 1 } else { 2 })` is easy to read, and nothing happens in it but what happens in every expression |
| Behind `=` | Not either; yes | Yes. The right side is done before the place is looked at, so nothing gets mixed up |
| Behind `+=` | Like `=`; like `+` | Like `+`. The place is read as well, and `d.k += { eat(d); 2 }` had passed in one of the compilers |

What this does not end: a closure in a chain becomes part of the loop, so its statements still run while the arguments to its left are on their way. The checks for that stay.

## 7, 13, 24. As in Rust, or with a message (decided)

Much of ku is written as in Rust. What looks the same and does something else is the worst kind of difference, because nobody tells. So 78 small programs were run in both languages, and everything that is alike to look at was made to do the same or to give a message, if that could be had. `LANGUAGE.md`, 2, lists what is left.

| Question | Compared | Taken, and why |
|---|---|---|
| A name for what is in an enum | `&n`; `ref n` | `ref n`. `&n` in a pattern means the opposite in Rust, and there it compiles as well |
| What the caller writes to have something changed | `f(&x)` for both; `f(&mut x)` | `f(&mut x)`. One line shows what may change. It holds for a `[]mut T`, for a `for`, a chain, `format` and `replace` alike, so there is one rule |
| How strong `as` is | Like a call; between `-` and `*` | Between them. `-1 as u16` had been `-(1 as u16)` |
| Changing a parameter or a name of a pattern | Without a mark; with `mut` | With `mut`. Whoever expects that the caller sees the change finds out at once |
| Hexadecimal | Always capitals; `x` and `X` | `x` and `X` |
| `let _ = f` with a variable | Cleans it up; leaves it; an error | An error. Rust leaves it, here it was cleaned up, and `close(f)` says what is meant |
| A line that begins with `-`, `(`, `[` or `&` | A new statement; goes on with the line before; an error where it can be taken for the other | An error where the value of the line before would be lost. ku ends a statement with the line and Rust does not. In all of the programs here two lines had to change |
| `==` between strings as `*u8`, `&a == &b` | Compares addresses; what is there; an error | An error. What is there cannot be compared without a loop that nobody sees, and the address is hardly ever meant |

What stays different does so for a reason: a result for every sum (chapter 25), `i16` where nothing decides, and `print`, which writes as it goes, since on a small machine nothing should be kept that need not be.

## 8. What was left out (decided)

| Left out | Why |
|---|---|
| Garbage collection, exceptions | The machinery at run time is large. Failure is returned with `?` (chapter 23) |
| `null` | It leads to crashes at run time. `Option<*T>` has the same size and speed |
| Closures that can be stored | They need a heap and cleaning up. There are closures that can only be passed (chapter 14) |
| Floating point | The routines to do it in software are several KB. In many cases fixed point is enough |
| Automatic type conversion | On the 6809 a difference in width is directly a difference in speed, so it should be visible |
| Methods, traits, generic functions | The rules for resolving them, and the duplicated code, are large. `push` and the like on lists are part of the language and you cannot add your own |

## 9. Can be passed and returned by value (decided)

The answer to "are structs references only?": **they can be passed and returned by value. For large ones, passing `*T` is recommended.**

## 10. OS-9 Level 2

**Programs run on NitrOS-9 Level 2** with the executables for FUZIX as they are: a small module, `kur`, loads them and answers their calls. `ku` can put `kur` and a program into one file, which is an ordinary command of OS-9 then. How, and what was checked, is in `OS9.md`.

### Modules of OS-9 made by the compiler (candidate)

The other way would be to produce ordinary modules, with code of their own for OS-9 and no `kur` in them. That has not been built. What would be different:

| | OS-9 Level 2 (NitrOS-9) |
|---|---|
| Where it is placed | Position independent, runs anywhere. The program is read-only and shared by several processes |
| Room | 64KB less what the OS shows, in blocks |
| Global variables | An offset from the data area that U points to at start-up. The first 256 bytes can be reached through DP |
| Strings, address tables | An offset from the PC (`leax name,pcr`) |
| Form of the file | A module header ($87CD) and a 24-bit CRC |
| OS calls | `swi2` and a one-byte number, arguments in registers |

For FUZIX it was enough to add a header and start-up code to the existing code with absolute addresses (chapter 20). For modules of OS-9, reading and writing global variables would change, and U could no longer hold a variable, so they would be a little slower (how much has not been measured).

## 12. Forks in the design (decided)

On 2026-12-26 these were decided as recommended, except that number 7 was moved forward.

| | Decided | Why |
|---|---|---|
| 1. First target | FUZIX, then OS-9 Level 2. **Both done** (chapter 10) | The existing code runs almost as it is |
| 2. How output is made | Our own code generation | LLVM for the 6809 is under active development but does not run on the board |
| 3. Strings | Slices with a length are added too. **Done** (chapter 18) | Needed for writing a compiler. The `*u8` that ends in 0 stays as well |
| 4. Reach of inference | Within functions only | Needs little memory, and shows where a mistake is |
| 5. Integers without a type | `i16` | No surprise when a subtraction goes negative |
| 6. Range checks | **Always**. Checks on indexes that cannot fail are removed, and an option leaves all of them out (chapter 27). At first it was "normally none", and until v0.3.0 files with `unsafe` had none. They have them now, as in Rust: a slice means the same in every file, and whoever wants none takes a pointer. For the compiler that is 0.4% more code and 0.5% more time | Checks remain only on indexes that might fail. Loops with `for` or `while i < s.len` do not become slower |
| 7. 32-bit integers | Before self-hosting. **Done** (chapter 15) | The wish to use them early |
| 8. Automatic cleaning up (drop) | **Yes**. A value still held is cleaned up when its variable goes out of scope. At first forgetting to close was an error; changed on 2026-12-27 | It is too much to ask people to write even the path that leaves halfway at a `?`. The speed is the same (chapter 13) |
| 9. A `Result` that nobody looks at | **An error** (chapter 23, 2026-12-28); `let _ =` lets it go | A forgotten `os.write` hides a full disk. About 40 places in the compiler, tku and the library dropped one, nearly all on purpose, and now say so. There are no warnings in ku, and the sooner it comes, the fewer programs it breaks |

## 13. Owned types (decided)

### What changed from the first proposal

| First proposal | Changed to | Why |
|---|---|---|
| Only `own struct` is checked | Types that contain one as well | Copying an `Option<File>` would make two files |
| `&T` is a type | It is a way of passing a parameter; the name stands for the thing itself | It does not exist as a value, so the loopholes of storing or returning it cannot even be written |
| One bit per variable | Two bits (may be gone, may still be held) | The second bit decides where to clean up |
| Giving away an outer variable in a loop is an error | Allowed if the loop is left or the variable is given a new value | Closing and leaving inside a `loop` is quite usual |
| Forgetting to dispose is not looked at | Cleaned up on leaving the scope; the same for parameters | Nothing is left open |
| Not specified | `replace` is added | Without it, a value put in a global variable or an array could never be taken out again |
| Not specified | Using a variable twice in one expression with a move is forbidden | It is clear that it is safe without knowing the order of evaluation |
| One kind of `&T`, always writable | Split into `&T` and `&mut T`; the caller writes the same mark (at first `&f` for both) | There was a hole: lending a `let` variable let it be changed |

### Why it is cleaned up automatically and not an error

At first every value still held was an error (2026-12-26). The place where it closes is visible, and a failure to close is not missed. This was given up for the following reasons.

- The path that leaves at a `?` is not visible. If people had to write even the path that leaves holding a value half handed over, as in `take(f, g()?)`, the same `close` would appear again and again.
- Forgetting to clean up stopped everything until it was fixed, and yet the fix was always the same single line.

To know about a failure to close, write `os.close(f)?` yourself and look at the result. `close` takes the value and ends it even if it fails, so it cannot be tried again. FUZIX's `close` now returns a failure only for a number that is not open; it does not report failures in writing the remaining data to the disk. Failures to write are checked in the result of `write`. Automatic cleaning throws failures away. If cleaning up fails on the way out through a `?`, what is returned is the original failure.

## 14. Closures on FUZIX and OS-9

They work on both: through `kur` a program on OS-9 is the same as on FUZIX.

- **If the compiler made modules of OS-9** (chapter 10, not built): if the address of a function is made with `leax name,pcr` and not `ldx #name`, the call is the same. A table of function addresses contains addresses, so either the place where the program was loaded is added at start-up, or differences are stored and added when used. U is the data area and Y the place of the closure's variables, so in a function that calls a closure, loop variables cannot be in registers, and it is slower by that much.

## 16. Compiling one file at a time on the board (candidate)

**As far as the rules of the language go, it can be done.** The present prototype compiles everything together, but all that is needed to compile a file is the "public part" of the files it uses.

- Of functions, only the types of parameters and results. Inference does not leave the function, so the body need not be seen.
- Whether a value passed is closed or only borrowed is also written in the type (`File` or `&File`).
- Of a `const` the value is needed, of a `struct` and `enum` the shape. These are in the public part too.
- No function takes type parameters, so no function has to be made again on the side that uses it.

A test cuts the other files down to their public parts, compiles, and checks that the code **does not differ by a single instruction** from compiling everything together (for all files of the example `notes`).

On the board, the public part would be written to a small file each time a file is compiled, and the addresses joined at the end. Leaving out unused functions can be done when joining. This writing out and the linker for it have not been made.

## 18. What went into the language (decided)

Only what needs no memory allocation is in the language; the rest is a library written in ku. The choice was guided by the parts needed to write a compiler.

### The function a `for` calls is named by the struct (decided)

At first the function called `next` in the same file as the struct was used, so a file had one kind of iterator. Two ways to allow more were tried out and compared with leaving it alone (2026-12-27, issue #7), and "register it" was taken (2026-12-28).

| | As it was | Register it | Find it by type |
|---|---|---|---|
| Written | Separate files | `struct Up { ... } next up` | A function of the form `(&mut Up) -> Option<...>` is used, whatever its name |
| Size of `ku-parse` (`-O2`) | 39,514 | +25 | +52 |
| When compiling | Reads only the head of `next` | Reads only the head of the registered function | Reads the heads of all functions in the file. More time and memory |
| Room for mistakes | Only the rule about the name | The same form as `drop close` of an `own struct`; clear when seen | Adding a function of the same form breaks a `for` far away |
| Speed and size of the result | | The same | The same |

In every case the way `for` and chains are compiled stays the same, and so does joining them into a loop.

**Where it is needed.** The compiler has 287 places that walk a linked list with `while let Some(v) = rest { ... rest = v.next }`, most of them over four types in one file (`tree`). This was the only case where an iterator per type was needed. 131 of them were replaced, at first with 12 separate files that were there only because of the rule. Now they are where the types are (`for s in tree.sts(l)`). The rest relink the list on the way, advance two lists at once, and so on.

When first tried it was slower (8.6% for `ku-opt`, 4.2% for `ku-gen`). Now it is the same as a loop by hand, because the iterator is written to "move on when asked", and the compiler removes the mark for "the first time" and the extra copies (chapter 18 of `IMPLEMENTATION.md`).

| | Loop by hand | Iterator |
|---|---|---|
| Per element (adding a list of 40, `-O2`) | 27 cycles | 27 cycles (40 with the earlier form and compiler) |
| Compiling three stages, `ku-lex` to `ku-gen2` in total | 2.477 billion | 2.480 billion (+0.14%) |
| Total size of the stages and `tku` (`-O2`) | 220,698 | 220,961 |
| Time to compile the stages and `tku` with `-O2` | 8.08 billion | 8.24 billion (+2.0%) |

**What it cost.** `ku-parse` grew by 53 bytes with `-O2` and 56 with `-O0`, with the checks of the form. Its least free memory at `-O0` went from 563 to 433 bytes, because each type has a place for the function. Moving the iterators together gave almost nothing back: a stage that uses `tree` now has the names of all of them in its table.

**The old rule is gone.** With both, there would be two ways to write the same, and a function that happens to be called `next` would still decide something.

**Only functions whose call is not seen in the source are named this way**: `drop`, at the end of a scope, and `next`, in a `for`. It is not to be widened to things like `eq` or `show`; that would be traits, bit by bit.

### `follow`, `find`, `position` and `(&xs)` in chains

An iterator for each type is worth its place in the table where a list is walked in many files. Most lists are walked in one or two places, and there `while let Some(v) = rest { ... rest = v.next }` stayed. `first.follow(|v| v.next)` says the same in the head of the loop, and what it gives can be filtered, zipped and asked like all the others (2026-12-30).

| Compared | |
|---|---|
| `from(first, \|v\| v.next)` | A name more that is known without `use`; `LANGUAGE.md` promises that there will be none. It also reads like the `from` of what a function gives |
| `first.follow(\|v\| v.next)` | Taken. It is a step like the others, and only known behind a dot |

What gives the next one is asked behind the turn, not before it: so a turn may join the links in another way, as with a `while let`. Values with an owner are refused, because the `Option` would have two.

`find` and `position` were the loops that were still written by hand with a `break`. `(&xs)` gives the addresses of the elements, as `for p in &xs` does; without it a chain could only copy bytes and words, and not go over structs at all.

**What it cost.** `ku-parse` grew by about 800 bytes. The same change made other parts of it smaller by as much, so that neither its memory left (4,223 bytes, 4,193 before) nor the largest function that can be compiled is less than before: a chain is a node itself, its sources are a list and not an array, and the check that a first value fits its type was there twice.

### `Ref` and `new` over an array (not in this form)

A proposal to cut the nodes of trees and lists out of an array and link them by pointers without `unsafe`. Only `new(&pool, value)` makes a `Ref<T>`, which is read and written through `e.field` and `match`. As a later step, storing each variant of an enum at its own size was considered.

**It was not added in this form.** The same can be written with a list and numbers, in the language as it is and without `unsafe`. What was added later, for large trees, needs none of the three rules below: chapter 28.

```
struct Ex { w: u8, is: What }
enum What { Num(u16), Var, Neg(u8), Bin(u8, u8, u8) }
var pool: [..200]Ex
fn node(is: What) -> u8 {
    let n = u8(pool.len)
    if !pool.push(Ex(1, is)) { panic("out of memory") }
    return n
}
```

Adding `Ref` needs the following rules. All of them are for `Ref` alone and are used nowhere else.

- `from` is written on global variables too, so that no reference remains after the array has been emptied.
- A node can hold references only into the same array.
- A whole value cannot be assigned through a reference, and the kind of an enum cannot be changed afterwards.

Measured on an expression tree of 25 nodes. All are compiled in the same way and only the links differ. A `Ref` is a pointer inside, so if it were added, its speed should be about that of the pointer column.

| Per tree (`-O2`, cycles) | Number, `u8` | Number, `u16` | Pointer (`unsafe`) |
|---|---|---|---|
| Build from a string | 10,231 | 11,956 | 10,306 |
| Work out the value | 3,560 (+26%) | 3,957 (+41%) | 2,815 |
| Fold constants, and count | 8,140 (+21%) | 9,821 (+47%) | 6,703 |
| Size of the program (bytes) | 1,203 | 1,272 | 1,062 |
| One node (bytes) | 5 | 7 | 7 |

- With `u8` numbers the nodes are smallest. For this tree it is the same as pointers with a size per variant (125 bytes, by calculation).
- All it gains is 20 to 30% in speed. Making indexes faster is better than adding rules for that, since it also helps ordinary arrays.
- Rewriting the nodes of the compiler itself would mean changing about 80 places, such as those that carry a place around as a pointer.

For small trees numbers of a `u8` are still the smallest. With more than 256 nodes, or nodes of very different sizes, use `Shared` (chapter 28).

### Arenas and a heap for the trees of the compiler (rejected)

The aim was a compiler whose trees need no `unsafe`. In the arena proposal, `arena tree { types }` declares nodes that live and go together, `new` makes one, `Shared<T>` leads to it, and `tree.clear()` throws all of them away; the checker refuses what is used afterwards. It was tried out in the Rust version.

**It is not added.** The rules are too many for what they give. What the trees are made with now is in chapter 28.

- **What it gives.** 53 files begin with `unsafe`. The five that read, simplify and write trees (`tree`, `look`, `simp`, `store`, `fun`) were rewritten without it. On ten programs of the compiler their output was the same byte for byte, with 6 to 8% fewer cycles, but 2.7 KB more code. About eight more files could follow (an estimate). The other stages have nodes of their own and would need arenas of their own.
- **`clear` is not enough.** `ku-gen2` tries several ways to say the same and gives back the memory of those that lose. When it keeps them until the whole attempt is over, 19 of 1,464 functions do not fit in the 21,000 bytes there are (the largest needs more than 54,000, today at most 16,630), and six of the ten programs cannot be compiled.
- **Giving back a part needs still more rules**: a block that keeps or drops what was made in it, no links from older nodes to newer ones inside of it, also in functions that are called, and global variables that become empty.
- **Not half of it either.** The stages share the files for trees. `ku-gen2` alone cannot stay with pointers without having these files twice.

A heap does not help either.

| Heap | Why not |
|---|---|
| `alloc` and `free` | Pointers can be stale as before |
| One owner for each node | Gives back by itself, but variables and labels are shared by many nodes |
| Counted references | A block has about 11 bytes on average. With 4 more each, the largest function would need about 22,500 bytes (calculated) |

What makes it hard is the same each time: nodes are shared, many are thrown away at once, and there is no memory to spare. It is worth thinking about again when one of these three no longer holds.

### A type for no value, `()` (candidate)

A function that returns nothing has no type to write, so one that can only fail or not has to say `Result<u16, u8>` and give a number that means nothing. In the library these are `tty.start` and, in `os`, `close`, `unlink`, `rename`, `chmod`, `stat`, `mkdir`, `dup2` and `execv`. `Option<u8>` with the error in `Some` is no way out: `?` leaves at `None`, so it would leave when all went well and go on after a failure.

If it is added, then as a type like the others and not only inside `Result`: an exception would be one more rule. What it means for `Ok(())`, for patterns and for the layout is open, and so is what it costs: most of these functions hand on what `os.sys` gives as it is.

## 20. Calls on OS-9

The standard library is written for the calls of FUZIX. On OS-9, `kur` turns them into those of OS-9 (`OS9.md`), so `os`, `proc`, `tty` and `term` are used there as they are.

### Calling OS-9 directly (candidate)

Modules made by the compiler (chapter 10) would need a library of their own. That it can be written in the same way has been checked. OS-9 puts the number right after the `swi2` and passes values in registers, so calls cannot be gathered into one as with `sys`, and an `extern fn` is written for each. Even so, the public parts of `open`, `read`, `seek` and `close` could be written in the same form, with 3 to 15 instructions each. This was run with only the passing through `swi2` imitated, up to turning the end of a file (error 211 on OS-9) into 0 bytes.

On OS-9 the arguments at start-up come as one string. Split at spaces and with an address table they give the same `args`, as `kur` does it. The remaining differences are those in the table of chapter 10: position-independent code, and variables counted from U.

## 26. `unsafe fn` (decided)

`grep -l '^unsafe'` was to show all that has to be looked over. It did not: an ordinary file could call `os.sys` with any address, make an arena of any two numbers and write there with `arena.text`, or put a function behind `new` that gives the same bytes to nodes of two types. Then a number of one is a pointer of the other.

| Question | Compared | Taken, and why |
|---|---|---|
| How to say that a function is only for `unsafe` files | A word at the function; a list in the compiler; everything in `lib/arena.ku` looked at by hand | A word, `unsafe fn`. A program has such functions of its own as well |
| What counts as using one | Calling it; naming it | Naming it. A function pointer then needs no second type, and a table, a closure or `drop` is no way around |
| The function behind `new` | Any; one in an `unsafe` file | One in an `unsafe` file. This is the second rule. Without it the hole above stays, whatever is marked |
| Marks (`arena.mark`) | Free; marked | Marked. A node from before that gets a new one leads to memory that is gone, and rule 10 of chapter 28 does not see that |
| `mem.move` | Marked; checks where it writes | It checks. `tku` uses it in ordinary files, and one comparison for each move is not noticed |
| `str.from` | Marked; free | Marked, since v0.3.0. It was free at first, as it only reads and every program with arguments needed it. But an ordinary file could read the variables next to one with it: `str.from(&a)`. Now `main` gets its arguments as a `[][]u8`, and so do `os.execv` and `proc`; no ordinary program needs `str.from` any more |
| How `main` gets its arguments | `[]*u8`, with `str.from` marked; `[][]u8` | `[][]u8`. With the first, every program with arguments would have to begin with `unsafe`. The change was made in v0.3.0, with the others that programs have to follow |

What changed: `con`, `tty` and `proc` for FUZIX begin with `unsafe`, as they call `os.sys`, and the example `slope` has a file of 11 lines for its arena. In the compiler no file had to begin with `unsafe` that did not before: 23 do.

## 26. A `[]mut` is not copied (decided)

A copy of a `[]mut` writes to the same place as the original. As long as copies were free, everything that holds one could write by a way that nobody saw: a struct that was lent only to read could be copied, and the copy written through. Checks were added for each way that was found, and each time there was another.

| Question | Compared | Taken, and why |
|---|---|---|
| How to end that | Follow every copy; no copies | No copies: it moves, as an owned value does. Then there are never two, and nothing has to be followed. It is what people know from Rust |
| Behind `&` and in a `[]S` | It can still be written through; only read | Only read. `&` says that nothing changes, and now that holds for what is behind it as well |
| `let t: []mut u8 = s` | Lends; moves | Moves, with the type and without. To lend a part or all of it there is `&mut s[..]` |
| In a node | Only read, as many a `Shared` leads there; like in a global variable | Like in a global variable. Three places in the compiler had to lend it with `[..]`; read only would have stopped nine, and they would have needed another way to write |
| A function that cuts one in two halves that are both written | Now; later | Later. Nothing in this repository needs it, and the compiler would have to be told that the halves do not overlap |

## 28. Nodes: `new` and `Shared` (decided)

The trees of the compiler were linked by `*T` in files with `unsafe`. Two kinds of mistakes pass there: to take a node for one of another variant, and to use one whose memory was given back. `Shared` ends the first. The second stays, see below.

| Question | Compared | Taken, and why |
|---|---|---|
| Where the memory comes from | An array; a declaration `arena`; a function named by the type | A function. The language needs to know nothing about how memory is kept, and the definition has the same form as `drop close` and `next step` |
| How to write the type | A word in front of the type; the name of the type alone; `Shared<T>` | `Shared<T>`. It can be seen that a copy leads to the same node. It is the name of a type like `Option<T>`, so no word is taken from the names of the program |
| Fields that all variants have | Written in each variant; once, in front | In front. They are at one place, so they are read without asking which variant it is |
| Changing what is in a node | Marked in the definition; `ref mut` in the pattern | `ref mut`, as in every other `match` |
| Changing the variant | A special way to write it; making a new node | A new node. Then a name for what is in a node is always right, and hardly any check is needed |
| Names in alternatives with `\|` | Not at all; if the place and the type are the same | If they are the same. Without it each variant needs an arm of its own, which was 367 bytes more in a part of `ku-gen`. It holds for every `enum`, not only for nodes |
| Which node a `Shared` leads to | Followed from variable to variable; not at all | Not at all: all nodes of a type are one global variable for the check. The only things that can turn are `enum` values in nodes |

**What is still open.** That nobody uses what was given back is not checked. For that a type could own the memory and be named behind `new` in place of the function. What is written with `new` and `Shared` would stay as it is, as only the end of the definition changes. It was tried out and is not part of this.

**What is to come.** On the 68000 there is room for more ways to keep memory. How they are to look was settled before v0.3.0, so that no program written now breaks by them. None of it is there yet.

```
// a place that takes back single nodes says how
pub fn take(n: usize) -> *u8 drop give

own struct Item { file: File, next: Option<Box<Item>> } drop close new heap.take
enum Ex<P = room.take> { Num(u16), Neg(Shared<Ex<P>>) } new P
```

- **The type knows where its nodes are.** So `new Num(5)` stays as it is.
- **`Box<T>`** is what `new` gives where the function that gives the memory names one that takes it back (`drop give`). It has one owner, and the node goes back with it. Where there is none, it is `Shared<T>` as now. A `Box` is only an address, since its type says where it goes back to.
- **One type in two places:** the place is a parameter of the type, with a default. What says `Shared<Ex>` need not change.
- **`Vec<T>`** is an `own struct` around a `Box<[]T>` and a length. For lists of any type, functions need type parameters too, and one is made for each type that is used.
- **`Rc<T>`** is the name for one that counts, should it be wanted.

About 20 ways of writing of this kind were given to both compilers, and all but one are errors today, so a meaning can be added. The one was the definition of a mark, which is why it says `from` now.

| Question | Compared | Taken, and why |
|---|---|---|
| Who says where a node goes | The type; each `new`, as in `new(room) Num(5)` | The type. Otherwise a `Box` has to hold the place and is twice as large, a mark cannot tell which nodes are its own, and about 180 places change. It had also been 1% slower when it was measured |
| A place chosen while the program runs, such as an arena for each document | Now; later | Later. It would be written with `from` behind the result of a function, which is an error today |

Not known yet: whether `Box` and functions with type parameters fit into the ku version. And a long list of `Box` has to be cleaned up in a loop, not by functions that call themselves, as the stack of the 6809 is small.

**The trees of the compiler.** They are nodes in every stage now, and so are the events of `ku-borrow` and the instructions of `ku-gen2`. The code for programs stayed the same, except that in the very largest functions `ku-opt` may inline a call more or less, as it stops by the memory in use. A mistake with memory can pass unseen in 23 short files in place of 57:

| In files with `unsafe` | Before | Now |
|---|---|---|
| Files | 57 | 23 |
| Lines | 24,838 | 2,176 |
| What a pointer leads to is read or written, places | 7,777 | 264 |
| A pointer is made with `as`, places | 832 | 114 |

**Giving memory back.** At first 53 places in 21 other files moved an end of the memory by hand. Now only `mem.ku` can. It is an arena, and a place on the way is a value with an owner (chapter 13). The form went into the library, and the compiler uses it from there (see below):

```
pub own struct Mark { of: *Arena, was: usize } drop back
pub fn mark(a: &mut Arena) -> Mark { return Mark(&a, a.high) }
pub fn back(m: Mark) {
    let Mark(a, h) = m
    a.high = h
}
pub fn stay(m: Mark) { let Mark(_, _) = m }
```

| Question | Compared | Taken, and why |
|---|---|---|
| Who gives back | A call at each end of the block; `drop` | `drop`. It is not forgotten at an early `return`, `continue` or `?`, and it is never the wrong number |
| A try that may win (`ku-gen2` makes the same code in several ways) | A function that takes a number; a mark that can be let go | `stay(m)`. Whoever loses goes by itself, and only the one that wins has to say something |
| The memory for one function in `ku-parse` and `ku-borrow` | A mark; `settle` and `clear` | The two functions. Behind a mistake the stage goes on from `main` (`catch.ku`), and nothing is dropped on that way |

At first a mark knew only how far to go back, two bytes. The stages grew by 87 bytes together, and compiling the compiler takes 0.3% more cycles, mostly for the sources that were added. The least memory left went from 4,406 to 4,266 bytes in `ku-parse`; what comes out is the same.

**A `Shared` that is used after its memory went.** Inside of one function the compiler finds it (`LANGUAGE.md`, 28, rule 10). It is there to find common mistakes, not to promise that there are none. It found one place in `ku-gen2` itself: the memory of what had been noted about the registers was given back, and read once more right after that. It did no harm, as nothing was put there in between.

| Question | Compared | Taken, and why |
|---|---|---|
| How the compiler learns that nodes go with a value | It knows the library; the type says it | The type: `own struct Mark { ... } drop back from take`. So an arena that a program writes itself can say the same, as `mem.ku` does |
| The word for that | `new`; `from` | `from`. At first it was `new`, as behind a node. But a node that has an owner, which is to come, would be written in the very same way, and mean something else |
| Which nodes go with a mark | All that were made since; those from the same memory | Those from the same memory: what gives it calls the function that the mark names, and has to do with the same global arena. Otherwise the mark of one arena would forbid the nodes of another |
| What a `Shared` from a function or out of a node counts as | As old as what was handed in; as new | As new. The other would need to know of each function which `Shared` its result may be, and one that was missed would be a mistake that nobody tells. What is right and refused can be written with the `Shared` taken before the mark |
| A node in another arena that leads into this one | It counts by itself; with all that its fields lead to by their types | With all. Otherwise a new node could carry a `Shared` past the end of the mark. A node just made counts by itself until it gets a `Shared` from the time of the mark, as some functions make an empty one and hand it back |
| A mark of an arena that is a parameter | Not looked at; taken for any arena | Not looked at. Who hands over an arena mostly has a second one for a short time, and then all nodes of the first would be refused |
| How far to look | One function; all of the program | One function. That is where marks are held, and the ku version has no room for more. `LANGUAGE.md` lists what gets past |
| A mark that a function gets | It stays; it goes; what that function does | What it does: if it comes to the one that gives back, the mark went |

**The arena of the library.** `lib/arena.ku` has the same form, so that a program does not have to write one. (At first it needed no file of its own with `unsafe` for that. Since `unsafe fn` a small one is needed, see 26.)

| Question | Compared | Taken, and why |
|---|---|---|
| One arena or many | One for the program; a value for each | A value for each, as before. A program has several things that go at different times |
| Which arena a node lies in | The type says it, by the function behind `new`; each `new` says it (`new Num(2, 7) in t`) | The type. It needs no new rule: the function is one line and names a global arena. With `in`, whoever makes a node has to be handed the arena, and two of the same type could lie in different ones, which no type would tell |
| What a mark knows | Only how far to go back; its arena too | Its arena too. It cannot be given back to another one, and `drop` has no second parameter to say it |
| What stays while other things go | Two arenas; the two ends of one | Both can be had. The two ends share one room, so neither needs a size of its own; that is what the compiler does |
| No memory left | `Option`; the program stops | It stops. `new` has no way to say `None`, and hardly a program could go on; `left()` tells before |
| `names` | Nodes; pointers as before | Pointers. A type with `new` cannot be in the part of the library that is made ahead, as a program is not told which nodes the functions in there change |

The same small program with trees that go after each line and definitions that stay:

| Form | Bytes | Cycles | Bytes with `--size` |
|---|---|---|---|
| One arena, used from both ends | 1,247 | 42,980 | 977 |
| Two arenas, the type says which | 1,249 | 43,104 | 963 |

Written with each `new`, a trial took 1% more cycles than with the type, and as many bytes.

**The compiler on the arena of the library.** `mem.ku` has an `arena.Arena` now in place of an arena of its own, and the stages hold values of `arena.Mark`. So the arena that programs get is the one that all of the compiler rests on. What only the compiler needs stays in `mem.ku`, on top of it: the code of the function at hand, which lies behind what is kept and moves with it; a look at the stack; and how much was left at least.

| Question | Compared | Taken, and why |
|---|---|---|
| Code that grows behind what is kept | In the library; in `mem.ku` | In `mem.ku`. A program has no use for it, and `keep` would become slower for all |
| A place in the memory | How far from the start; the address | The address, as the library has it. The stages only compare such numbers and give them back |
| Room for the stack | A size that `arena.take` looks at; `mem.ku` asks before it calls | `mem.ku` asks. So a stage still says "out of memory" and goes on with the first one, which writes the mistake |

The same programs come out of the same sources, to the byte. The code of all stages grew by 0.4%. A mark takes four bytes in place of two, as it knows its arena. Compiling the same sources takes 1.0% more cycles with `-O2` and 1.1% with `-O0`. The least memory left went from 5,003 to 4,678 bytes in `ku-parse` and from 5,289 to 5,041 in `ku-gen2`.

What is left gives memory and takes it back (`mem.ku`, the `room.ku` of the stages), keeps the process going (`next.ku`, `catch.ku`), hands over what lies in memory (`image.ku`, `raw.ku`), packs what is known at a label (`known.ku`), and takes a node for what it is made of. The last is for the trees with types and the instructions, which are not an `enum`: a variant of its own for each kind took 3KB more in `ku-parse`, which does not have them. There each kind is a type of its own that begins with the same fields, and one line in `fr.ku`, `kinds.ku` or `ins.ku` makes a `Shared` to the one into a `Shared` to the other. It becomes no code at all. Whether the kind is right is not checked, but it can be seen where that is taken on trust: at about 200 places with a name like `fr.as_call`.

This is what it costs:

| Made with `-O2` | `ku-parse` | `ku-borrow` | `ku-lower` | `ku-opt` | `ku-gen` | `ku-gen2` |
|---|---|---|---|---|---|---|
| Code before, bytes | 36,334 | 27,654 | 33,271 | 28,347 | 16,770 | 35,420 |
| Code now | 40,388 | 37,029 | 37,861 | 32,717 | 18,801 | 38,421 |
| Memory left at least, before | 4,595 | 5,829 | 7,548 | 9,601 | 27,345 | 7,609 |
| Memory left now | 4,794 | 5,204 | 6,096 | 5,731 | 26,079 | 5,558 |

An index is checked now where a pointer was not, and compiling the same programs takes 6% more cycles, 2% of them for looking at the stack. 4KB is what every stage has to have left. Stages made with `-O0` have become too large to compile the compiler. A function may be as large as before or larger. With the compiler that `ku kit` makes, and `-O0`, 215 statements like `a[1] = a[2] + 3` go into one, where it was 137, and 69 variables with an owner, where it was 62; an `if` may be 34 deep, where it was 28. Before, some that were too large even broke the memory of a stage; now each of them is told. The checks also found two places that read or wrote outside of an array. Splitting the largest functions gave more memory than anything else, as the tree of one function has to be there as a whole.

## 29. Interrupts (decided)

When a function for interrupts and the program use the same global variable without any rule, memory breaks even without `unsafe`. In an example where the program writes an enum with a `[]mut u8` in it, and the interrupt uses that, 10 of the 118 places where an interrupt can come made it write to an address that had nothing to do with it.

An `atomic var` is what in Rust is a `Mutex<T>` that is opened by the token of a `critical_section`. Chapter 26 gets no new rule. The compiler takes an `atomic { }` for a variable that is there as long as it is, and an `atomic var` for a function that borrows this variable and gives a `&mut T`, and asks the rules that are there (`atomic` in `src/safe/unfold.rs`). That no view stays behind comes out of that.

Only an `atomic var` is used by both, and no interrupt comes while the program uses it. So an interrupt is the same as a call of a function without parameters somewhere outside of an `atomic { }`. To the rules, such a call changes nothing: wherever it is put in, a program that they take stays one that they take. The rules and the theorem of the proof (`verify/core`) can stay as they are. To say it for interrupts as well takes one more theorem: what the interrupt and the program use does not overlap, so one in the middle of an expression is the same as a call before or behind it. That is not proven yet.

What it was compared with:

- **No word on the functions that an interrupt calls; the compiler follows the calls.** Less to write, but a change inside a function makes an error somewhere else. That leaves the rule that a call is judged by its type alone.
- **A value that keeps interrupts off (`let h = irq.off()`).** With two of them, letting go of the older one first turns interrupts on too early. Blocks always end in the reverse order.
- **Sharing only variables of 1 or 2 bytes, without turning anything off.** The fastest, but there is no `+=`, and nothing that belongs together.
- **NMI.** It cannot be turned off, so `atomic { }` would not hold. It is left out.
