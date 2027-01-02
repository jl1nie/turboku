# Bugs found in the compilers

[日本語](docs/ja/BUGS.md)

The bugs found in the two compilers of ku and in its library from pull request #38 on: 153 of them. 96 are fixed in `main`. The other 57 are not: 52 of these are fixed on the branch `all-in-one`, one on the branch `eight-rules`, and 4 are not fixed anywhere yet. How the compilers are checked is in [TESTING.md](TESTING.md).

As of December 31, 2026, 15:30 in Japan: `main` at `03c291e`, `all-in-one` at `a35f40a`. The states come from the pull requests, the commits and the notes taken while the bugs were looked for. The examples were not all run again for this list.

## How to read it

One line is one cause. What was wrong for a while on a branch and never came into `main` is not listed.

**Version** says which compiler has the bug: `Rust` is the one in `src/`, `ku` the one in `self/`. 74 are only in the ku version, 34 only in the Rust version, 45 in both.

**v0.2.0** says `yes` where the bug was seen in that release (26 of them) and `no` where it was tried and is not there. Where nothing stands, it was not tried or not written down.

**Found by** is what found it first:

| | What was done | Bugs |
|---|---|---|
| by hand | Reading the rules or the source and writing a program to break them | 30 |
| at work | Something else was being written or changed, and it showed | 34 |
| lined up | All ways to combine a few features were lined up and run, mostly through both compilers | 54 |
| by chance | Programs made by chance | 21 |
| a check | A range check, a check of a `ref` or a test of the limits stopped | 5 |
| Lean | A rule was written down or proven in Lean, and something was missing | 3 |
| all small ones | All small programs of a kind were made, and the compilers were compared to what the rules in Lean say | 5 |
| not recorded | | 1 |

## Not fixed yet

| Version | What happens | Found by | v0.2.0 |
|---|---|---|---|
| both | The ninth and further marks (chapter 28) of a function are not looked at, and nothing says so | lined up |  |
| ku | Mistakes in functions and global variables that are not used are only told with `-c` | at work |  |
| both | When two global variables view the same array, what one of them views changes by a write through the other (memory stays right) | lined up |  |
| ku | In a file with more than 65,535 lines, the lines in messages start again from 0 | at work |  |
| Rust | The compiler stops when a function that puts a reference made of its parameter into an Option, as in `{ Some(&x[0]) }`, is put into the one that calls it. No wrong code was seen | by chance |  |

The first is worked on now: both versions will refuse the ninth mark. The second is known and stands in [CONFORMANCE.md](CONFORMANCE.md); it is to be told always. The last was found on January 2, 2027, and is fixed on the branch `eight-rules`.

### Being looked into

Not known to be bugs: of about 8,000 programs that lend and view values, 69 are accepted by only one of the two versions on `all-in-one`. So far none of them is known to break memory.

### Differences that stay

These are no bugs and are not counted. For a mistake in an expression over several lines, the ku version may name another of its lines. Which of two mistakes in one program is told first can differ. The ku version remembers at most 8 integers in one function whose type is only decided later, and says so when there are more. What the check of marks does not find is in chapter 28 of [LANGUAGE.md](LANGUAGE.md).

## Fixed only on the branch `all-in-one`

`main` still has these. Some are fixed by a rule that is new on the branch: a block with statements in it is no part of an expression any more, so programs that did this are refused.

### Memory breaks

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | both | behind `c && { s = b[..]; true }`, `s` counts as set even when `c` was false. A program writes through a slice that has no value | lined up |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | Rust | when a part of a value is taken behind `&&`, the rest is cleaned up even if the program never came there | lined up |  |
| [`04f8f19`](https://github.com/jl1nie/turboku/commit/04f8f19) | ku | with an integer whose type is still open, as in `(0, x)`, a value is cleaned up as one of another type | all small ones | yes |
| [`04f8f19`](https://github.com/jl1nie/turboku/commit/04f8f19) | ku | a part behind an integer whose type is still open is read and written at the wrong place. `w.1` of `let w = (1, 7)` gives 2030 | all small ones | yes |

### Wrong clean-up: twice, never, or used after it

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`17906cc`](https://github.com/jl1nie/turboku/commit/17906cc) | both | A variable that began as `None` and is given away in a loop is cleaned up twice when the loop is left by `break` | by chance |  |
| [`7951cfc`](https://github.com/jl1nie/turboku/commit/7951cfc) | ku | What a part of an expression gave away can be given away again behind a `?`. It is cleaned up twice | by chance |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | While a name with `&` for the inside of a value is used, the value can be taken apart. It is used after it was cleaned up | lined up |  |
| [`59f8e04`](https://github.com/jl1nie/turboku/commit/59f8e04) | ku | A global variable of an owned type is accepted without a first value. A value that nobody made is cleaned up | lined up |  |
| [`47190e3`](https://github.com/jl1nie/turboku/commit/47190e3) | both | What a function or a closure puts into a variable that began as `None` is not cleaned up | lined up |  |
| [`17906cc`](https://github.com/jl1nie/turboku/commit/17906cc) | Rust | When a loop in a closure is looked at again, what the statement before it had to clean up is forgotten | by chance |  |
| [`5878d90`](https://github.com/jl1nie/turboku/commit/5878d90) | ku | What `replace` puts in through a name with `&mut` is not cleaned up | by chance |  |
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | Rust | When a block in an argument leaves by `break`, the arguments before it are not cleaned up | lined up |  |
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | both | When `c && { return; true }` leaves the function, the variables outside of it are not cleaned up | lined up |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | ku | In `f(&x, { x = None; 1 })`, what `f` puts into `x` is not cleaned up | lined up |  |

### The compiler stops or reads the wrong place

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`59f8e04`](https://github.com/jl1nie/turboku/commit/59f8e04) | ku | `ku-borrow` stops at a variable that is taken apart when its type was found only later | lined up |  |
| [`cbda408`](https://github.com/jl1nie/turboku/commit/cbda408) | ku | `ku-parse` reads outside of a table at a type of a file that is not used | by chance |  |
| [`cbda408`](https://github.com/jl1nie/turboku/commit/cbda408) | ku | Old variables stay in the list behind a mistake | by chance |  |
| [`3d286b9`](https://github.com/jl1nie/turboku/commit/3d286b9) | ku | For a mistake in a very large function, `out of memory` is all that is said (since #81) | by chance |  |

### What is wrong is accepted, or the answer is wrong

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | `let q: u8 = ~5 / 5` gives 255 and not 50 | lined up |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | That 300 does not fit in `u8(3) * 300` is not told | by chance |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | An index that is always outside, as in `v[min(9, 8)]`, is only told when the program gets there | by chance |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | Rust | The same for `v[~5]` and `v[u8(3) + 5]` | by chance |  |
| [`ba90dee`](https://github.com/jl1nie/turboku/commit/ba90dee) | ku | `u16(x)` makes a number of an array or an `Option` | lined up |  |
| [`ba90dee`](https://github.com/jl1nie/turboku/commit/ba90dee) | ku | `bool(8)` is accepted | lined up |  |
| [`dbf2536`](https://github.com/jl1nie/turboku/commit/dbf2536) | ku | `let a: [2]u8` without a value is accepted | by chance |  |
| [`dbf2536`](https://github.com/jl1nie/turboku/commit/dbf2536) | Rust | A number is accepted as the value of a constant that is a `bool` or an `enum` | lined up |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | both | A variable or parameter with the name of a constant: the Rust version accepts it, and the ku version may read another value | lined up |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | both | A variant with the name of a constant is read in two ways by the two versions | lined up |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | A variable that a closure changes can be used by another argument of the same call | by chance |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | A few small mistakes are accepted, such as in what `print` is told to write (counted as one) | lined up |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | Rust | `_ \| _` is accepted in an arm of a `match` | lined up |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | A variable without a value can be taken apart | all small ones |  |

### What is right is refused

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`dab5191`](https://github.com/jl1nie/turboku/commit/dab5191) | Rust | `p.*` is refused when the type is written, as in `let p: *u8 = &x` | lined up |  |
| [`24d218a`](https://github.com/jl1nie/turboku/commit/24d218a) | both | When a struct is lent to be changed, what the slices to read in it view counts as changed too, and is refused | by chance |  |
| [`4095d0e`](https://github.com/jl1nie/turboku/commit/4095d0e) | both | Two values that a function gives count as one and the same, and are refused (since #79) | lined up |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | What was stored from `t` in `for t in k` is refused when it is used | lined up |  |
| [`200b6d5`](https://github.com/jl1nie/turboku/commit/200b6d5) | ku | Reading `s[i].b[0]` inside of `for p in &s` is refused | at work | yes |
| [`fbddce5`](https://github.com/jl1nie/turboku/commit/fbddce5) | ku | A slice of a global variable is refused when it goes to a function together with a closure | lined up |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | What stands behind a `return` and never runs is refused | lined up |  |
| [`a6f48f2`](https://github.com/jl1nie/turboku/commit/a6f48f2) | ku | With a `return` or `?` in a loop, a name for the inside of a variable from outside cannot be used behind the loop | not recorded |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | ku | `T([1, 2], 5)` is refused as the first value of a global variable | at work |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | Rust | A closure in a closure is refused in a chain | lined up |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | both | A `return` in the same place is refused | lined up |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | An operator behind `{ }` is refused | lined up |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | Rust | A field of what a function gives, `f().a`, is refused | at work |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | A variant with values is refused in a `match` when it is written without brackets | all small ones |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | For some ways to write from a closure through a slice outside, it decides differently from the Rust version (33 of 261) | lined up |  |
| [`a70d091`](https://github.com/jl1nie/turboku/commit/a70d091) | ku | `match mk() { B(..) \| A(..) => .. }` is refused, as if it changed a global variable | lined up |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | ku | Lending `x` behind `let y = (1, x).0` is refused | lined up |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | A function that gives back a slice made from an address is refused, but only with `-c` | all small ones |  |

### Others

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | Rust | The message for a `use` that was forgotten does not say so | at work |  |
| [`fbc1f79`](https://github.com/jl1nie/turboku/commit/fbc1f79) | both | Given a place of length 0, `os.read` and `os.write` take an address outside of it (it did no harm) | a check |  |

## Fixed in `main`

| Fixed in | Version | What happens | Found by | v0.2.0 |
|---|---|---|---|---|
| [#38](https://github.com/jl1nie/turboku/pull/38) | ku | A closure handed to a call changes a global variable, and a view of that global is still used behind the call | at work |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | With a closure in a closure in a closure, `ku-parse` reads outside of an array | a check |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | `&table[1]` makes `ku-borrow` write in front of an array | a check |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | The text of a failed `assert` is lost | at work |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | ku | Deep nesting makes the stack of a stage run into the memory of that stage | at work |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | ku | With many declarations behind a large function, the tree of the function lies over them | a check |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | Rust | A closure that calls a function it was given loses the place of its own variables | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | `g[f()]` is refused, and `g[f()..]` uses the value from after the call | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | both | When the index changes a local slice, the address of one slice goes with the length of another | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | `for p in &a[1..]` and `a[1..][0] = 1` are refused | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | What a raw pointer leads to is read and written without `unsafe` | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | Rust | `sizeof` in a constant comes out too small | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | A `[]mut` kept as a `[]` is refused | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | both | Through `for p in &s`, a slice of an array that goes away first can be stored | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | both | `p[n]` behind `let p = &a` has no range check | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | Rust | `g[h()] = 4` does not count as a change while something views `g` | at work |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | Constants that need each other are accepted | at work |  |
| [#47](https://github.com/jl1nie/turboku/pull/47) | both | Slices and enums in an array without a first value hold garbage, so a program writes anywhere | by hand | yes |
| [#47](https://github.com/jl1nie/turboku/pull/47) | ku | In such an array, a list inside a tuple starts with garbage as its length | at work |  |
| [#47](https://github.com/jl1nie/turboku/pull/47) | ku | An array of lists is refused when a closure uses it | at work |  |
| [#49](https://github.com/jl1nie/turboku/pull/49) | ku | `ku-gen2` reads memory once more after giving it back (it did no harm) | a check |  |
| [#52](https://github.com/jl1nie/turboku/pull/52) | both | The size of a type over 64KB starts again from 0 in 16 bits, so other variables are written (Rust version: only structs, enums and tuples) | by hand | yes |
| [#52](https://github.com/jl1nie/turboku/pull/52) | ku | `&a[0] + 3000` can be written through without `unsafe` | by hand | yes |
| [#52](https://github.com/jl1nie/turboku/pull/52) | both | `p[3000]` is accepted on a pointer to one element | at work | yes |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | In `for s in n`, where `s` came from is forgotten | by hand |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | A slice stored through `let p = &x` is forgotten | by hand |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | A closure in `main` can keep a slice that it got only for the call | by hand |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | both | `break` and `continue` do not count as the end of the blocks they leave | by hand | yes |
| [#54](https://github.com/jl1nie/turboku/pull/54) | ku | `f()[..]`, a slice of a value that has no place, is accepted | by hand | yes |
| [#54](https://github.com/jl1nie/turboku/pull/54) | both | Reading through a pointer does not look at what was stored there | by chance |  |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | In a source file over about 60KB, the places of declarations start again from 0 in 16 bits | at work | yes |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | 256 parameters count as none | lined up | yes |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | The 257th variant gets the number of the first | lined up | yes |
| [#56](https://github.com/jl1nie/turboku/pull/56) | both | `s[i / z]` has no check when `z` is 0 | by hand | yes |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | `s[i % s.len]` has no check when `s` is empty | by hand | yes |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | No check behind `x != 32767` | by hand |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | No check when a sum of differences does not fit in 16 bits | by hand |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | `t[x / (32767 - y)]` has no check | Lean |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | Rust | A variable that changes further on in a comparison is taken with its value from before | by hand |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | both | The same for one that changes further on in a sum | by hand |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | Rust | `g[i] += 1` on elements of 32 bits has no check | by chance | yes |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | What a `drop` function does is not counted by the check of views | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | What a function does that stands only in a table is not counted by the check of views | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | An enum whose contents have a name can be changed by another way that leads to it | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | A closure can keep a slice it was given in a variable outside | by hand | yes |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | A closure is called once more while it runs, and changes its variables | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | A slice of an array in a parameter can be stored in that same parameter | at work |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | While `for p in &arr` runs, an enum whose contents have a name can be changed | at work |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | ku | A closure can give back a slice of a local array it captured | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | ku | What `let q = p`, a copy of a pointer, leads to is read without `unsafe` | at work |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | Putting a changed value back, which is right, is refused | by hand |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | both | A `bool` that became neither 0 nor 1 is used as an index without a check | by hand |  |
| [#61](https://github.com/jl1nie/turboku/pull/61) | both | Library functions that take an address can be called from any file | by hand | yes |
| [#61](https://github.com/jl1nie/turboku/pull/61) | both | `mem.move` writes outside of arrays | by hand |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `print("{g:5}")` takes the first value of `g` for the width | by chance | yes |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `ku-lower` stops at a function with a parameter that has an owner and a range check | by chance |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | `.rev()`, `.zip()` and `.step_by()` on a `[]mut` are refused | by chance |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | An `if` that gives `None` or `Some` stops the compiler | by chance |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | In `t[i..{ i = 5; 8 }]` the start is taken from after the change | by hand |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | The same in the range of a `for` | by hand |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | The lower end of `(k..n).rev()` follows a change of `k` in the loop | by hand |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | both | `(0..65535).step_by(200)` has no turns | by hand | yes |
| [#62](https://github.com/jl1nie/turboku/pull/62) | both | When something in the brackets of `s.zip(...)` changes `s`, the changed `s` is used; the ku version also reads outside of it | lined up |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | both | `t[{ i = 5; 2 }] += i` adds the `i` from after the change | lined up | yes |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | The same in `replace` | lined up |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | both | `(f()..g()).rev()` calls `f` and `g` twice | lined up |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `(-128..127).step_by(100)` goes on far too long | lined up |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | `s[65535]`, always outside, is only told when the program gets there | by chance | yes |
| [#63](https://github.com/jl1nie/turboku/pull/63) | ku | `(250..256).rev()` and `-128..128` are refused | by hand | yes |
| [#63](https://github.com/jl1nie/turboku/pull/63) | Rust | A `min` of the program's own is used by the other files too | at work |  |
| [#63](https://github.com/jl1nie/turboku/pull/63) | Rust | The sum of a chain that never turns has the wrong type, and what the chain does is not checked | at work |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | `Some(x[..])` for an `Option<[]mut u8>` is refused | at work |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | Inside of a type argument, a slice to read becomes one to write through | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | The same when it is lent with `&s` | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | The same with the value of a `fold` | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | both | The same with the first value of a global variable | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | Changing the elements while going over a list of slices is refused | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | The same with `.rev()` and `.step_by()` | lined up |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | Extra words behind a definition are passed over | at work | yes |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | Definitions that stand on one line are lost | at work |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | `Two("abc", 1)` as the first value of a global variable is refused | lined up |  |
| [#74](https://github.com/jl1nie/turboku/pull/74) | ku | With a variant written twice in a `match`, a value that was left out is read as another type | lined up | yes |
| [#74](https://github.com/jl1nie/turboku/pull/74) | ku | With `_` before `Some(p)`, `None` goes into the arm of `Some` | by hand |  |
| [#79](https://github.com/jl1nie/turboku/pull/79) | both | A value with a `[]mut` in it, lent only to be read or copied out of such a place, counts as one that only looks. A copy of it can write, and so to any address | Lean | yes |
| [#79](https://github.com/jl1nie/turboku/pull/79) | both | A copy to read, `let k: []u8 = s`, does not count as looking at `s` | lined up |  |
| [#79](https://github.com/jl1nie/turboku/pull/79) | Rust | In a struct that is a parameter, writing through one field while another is viewed is refused | at work |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | both | `A(f, _) \| B(f, _, _)` with a name for an owned value cleans up the rest as in another variant, and so writes to any address | lined up | no |
| [#81](https://github.com/jl1nie/turboku/pull/81) | ku | A closure can put a slice of a local array of the function around it where its parameter leads. The slice stays when the array is gone | lined up |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | ku | A part `x[..]` of an array of owned values can be taken. With a closure, a value is used after it was cleaned up | at work |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | both | By way of a type parameter, a list can hold owned values. The ku version cleans them up twice; the Rust version stops | lined up |  |
| [#82](https://github.com/jl1nie/turboku/pull/82) | both | A function that gets a value only to read it writes through a `[]mut` in it, and that does not count as a change. A program can write to any address | Lean | yes |
| [#82](https://github.com/jl1nie/turboku/pull/82) | Rust | What alternatives leave without a name is compared by order and type, not by its place in memory. After #81 the wrong place was still cleaned up | lined up |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | Rust | The new value in `replace(x, ..)` or `s.v = ..` can give away that same `x` or `s`. A program can write outside of its memory | lined up |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | both | In `see(&x, { eat(x); 1 })` a later argument gives away what was lent. It is used after it was cleaned up | lined up |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | both | In `two(x, { x = mk(); 1 })` a later argument puts a new value into what was given away. It is cleaned up twice | lined up |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | Rust | A value that a block throws away is not cleaned up | lined up |  |
