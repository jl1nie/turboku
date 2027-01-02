# The plan for optimizing ku-gen2 (the stage of `-O2`)

[日本語](docs/ja/OPTIMIZE.md)

2026-12-26. The work is in `self/gen2/src`. The format of the files between the stages does not change. The only other stage changed was `self/opt/src/loops.ku`, for item 5.

## Where it stands

Items 1 to 7, and the later additions, are finished. Item 8 was measured and given up (2026-12-26). These are the values of `cargo run --release --bin stages 2` (cycles). `Start` is `-O2` when this plan was written.

| | Rust version | gcc 4.3.6 | Start | `-O2` |
|---|---|---|---|---|
| objmove | 1,667 | 1,509 | 1,772 | 1,500 |
| collide | 10,180 | 7,644 | 11,020 | 6,419 |
| rng | 2,470 | 3,583 | 2,470 | 2,470 |
| memops | 1,915 | 1,726 | 1,884 | 1,218 |
| strupr | 715 | 1,444 | 715 | 715 |
| checksum | 4,745 | 3,657 | 4,745 | 3,582 |
| isort | 5,609 | 6,553 | 5,577 | 4,938 |
| statem | 62 | 115 | 47 | 47 |
| bcdscore | 374 | 342 | 374 | 340 |
| clamp | 888 | 1,473 | 916 | 573 |
| crc16 | 284,338 |  | 384,670 | 216,682 |
| calls16 | 57,672 |  | 64,711 | 59,603 |
| copy16 | 52,553 |  | 56,171 | 47,799 |
| list16 | 46,891 |  | 47,971 | 26,003 |
| mix16 | 262,210 |  | 278,655 | 262,275 |
| switch16 | 63,726 |  | 51,691 | 52,403 |

The geometric mean is 0.86 of the Rust version and 0.69 of gcc. The gcc in the table is the published `-O2` of 4.3.6, and none of the programs is slower than it. The `Start` of `list16` and `switch16` was measured after the candidates for placement were reduced to 2.

Compared with measurements of gcc 4.6.4 at different settings, it is as follows (geometric mean of the cycles of `ku` ÷ those of gcc; `checksum` is left out because gcc's answer differs; `bcdscore` at `-O3` could not be measured).

| gcc 4.6.4 | `bench/game` | `bench/kr16` | Where `ku` is slower |
|---|---|---|---|
| `-O1` | 0.46 | 0.61 | None |
| `-O2` | 0.54 | 0.63 | None |
| `-O3` | 0.70 | 0.62 | `objmove` 1.20, `clamp` 1.33, `list16` 1.11 |
| `-Os` | 0.45 | 0.61 | `insertion_sort` 1.08 |

At `-O3`, `clamp` and `objmove` have all their loops unrolled. Unrolling makes the code larger, so we do not do it.

**Aim and result:** all 5 programs that were behind gcc have caught up, and `crc16` has passed the Rust version. The aim for the geometric mean (0.80 of gcc) was also exceeded.

## The order of work

In order of likely effect; those higher up also take less work. The "estimate" was made before starting, only by counting cycles in the instruction sequences below, and was not measured.

### 1. Do not read again right after `inc` and `dec`

**Done.** What is known of the flags is in `z` of `Facts` and carries across labels. A variable that is in D or B when a turn comes back is read once before the loop (`early`).

```
        dec   3,s
        ldb   3,s        ; dec has already set Z
        bne   loop
```

- It appears in almost every loop whose counter is on the stack, such as `crc16`, `list16` and `memops`.
- `gen.ku` remembers in `nz` only that "the flags stand for the value of B or D". Add "the flags stand for the value of variable v", and use it when `cond` compares with 0. `inc` and `dec` also change V, so it can be used only for equality and for whether it is negative.
- The real gain is that B is no longer destroyed. In the inner loop of `crc16`, `crc` stays in D, and `ldb ,s` and `ldd ,s` go away too. The `ldb #8`, `stb 3,s` for the first value has to be placed before the `ldd` or written with `clr` or X.
- Estimate: about 12 cycles per turn in `crc16`, about 25% overall. It nearly closes the gap to the Rust version.

### 2. Remember a value just written

**Done.** `store` was looking at the expression of the value and not at the address. `objmove` went from 1,772 to 1,596.

```
        std   ,u
L:      ldd   ,u         ; whichever way it comes from, D is the same as ,u
        cmpd  #$f800
```

- There are 4 places in `objmove`. `meet`, where paths join, keeps only what is known on both. If one side "read" and the other "wrote", it does not go away unless both are remembered as the same expression. See whether `store_way` does `learn` with a `LOAD` expression after writing, and whether trees are compared properly (`look.same`).
- Addresses made from numbers (devices) must not be remembered. Exclude them with `look.is_io`.
- Estimate: up to 20 cycles per turn in `objmove`, up to 18% overall. It catches up with gcc.

### 3. Use the flags of `ldu` and `ldy`

**Done.** Not in `peep.ku` but with the knowledge of flags in `gen.ku`. The "swapped pair" is tried only when comparing with 0 right after a `leau` (`gen.wish`).

```
        ldu   2,y
        leax  ,u         ; ldu has already set Z
        beq   none
```

- Since `null` was removed, every test of an `Option<*T>` has this form. There are many in the compiler itself.
- In `peep.ku`, look for `LEAX ,r` and `BEQ`/`BNE` right after `LDU`/`LDY`/`LEAY`. Remove it only when X is not used after that.
- `leau` does not change the flags. The form `leau -1,u`, `leax ,u`, `bne` (`checksum`, `memops`) becomes `leay -1,y`, `bne` if the counter is in Y and the pointer in U. The trial of the "swapped pair" in `place.ku` had been removed to save time in compiling. Do it again only in functions that have a counter compared with 0.
- Estimate: 4 cycles each. 5% for `checksum`.

### 4. Recognize rotations

**Done.** `turned` in `gen.ku`. `checksum` went from 4,745 to 3,592.

`(h << 1) | (h >> 7)` is `aslb`, `adcb #0`. With `>>` and `<<` the other way round it is `lsrb`, `bcc`, `orb #$80`. For 16 bits, `aslb`, `rola`, `adcb #0`.

- For `OR`, `XOR` and `ADD` in `bin1` and `bin2`, when both sides shift the same value and the counts add up to 8 or 16.
- Estimate: about 20 cycles per turn in `checksum`, about 25% overall. It passes gcc.

### 5. Addresses that do not change in a loop

**Done.** Moving elements that do not change in front of the loop is done by `still` in `ku-opt`, only for loops with neither writes nor calls and for one-byte indexes. `collide` went from 11,020 to 9,949. An address in the frame goes from X to a temporary for comparing. The address of the end is also made only once before the loop, by `near` in `ku-opt`.

```
        ldb   ,s
        ldx   #sx
        ldb   b,x        ; i does not change in the inner loop
```

- `sx[i]` and `sw[i]` in `collide`; the end of the array in `list16` (`leax 133,s`, `tfr x,d`, `std 3,s`, `tfr u,d`, `cmpd 3,s` every time).
- Moving a value in front of a loop is work on the tree and belongs near `ku-opt` (`self/opt/src/loops.ku`). First, as the part that `ku-gen2` can do, compare with an address in the frame by `cmpu`/`cmpy` without going through D, and make the end address only once before the loop.
- Changes to `ku-opt` also affect `-O1`, so measure them separately.

### 6. Loops that always run at least once

**Done.** `sure` in `gen.ku`.

If the first and last values are constants and the first test always holds, leave out the `bra test`. It is the entry of `objmove`, `memops` and `checksum`. The effect is small (3 cycles and 2 bytes per loop).

### 7. A `SWITCH` with only two cases

**Nothing was done.** The tidying of branches in `peep.ku` already makes the same sequence as for an `IF`.

When a `match` separates an `Option<*T>`, `ku-lower` makes a `SWITCH`. If there is only one case and "anything else", `switch` in `gen.ku` writes it as it would an `IF`.

### 8. The direct page

**Given up.** Its share of the time of `-O2` was counted by actually running 6 of the 7 stages. Even if every variable could be moved it is 2 to 5% (5.1% for `ku-gen2`), and that needs the call tree of the whole program. "Only functions that call no others", which needs no tree, gives 0.02 to 1.2%. It is not worth the 3.6KB of memory left in `ku-gen2` and the work of checking on the real FUZIX.

Of the variables that could not go in U and Y, put those used most in the direct page. `ldb <v` takes 4 cycles, one less than the 5 of `ldb n,s`, and `inc` and `dec` also gain one.

- Measured on the compiler itself, moving variables to and from the stack is 7 to 9% of the whole. At most about 5% would be saved, so it was left until last.
- The 6809 version of FUZIX saves DP, but its interrupt handler checks for the `$7E` at address 0. When using it, put a `$7E` at the start of the direct page. **This has not been checked on the real FUZIX.**
- It cannot be used for recursive functions or for variables that live across calls. Places that do not overlap have to be chosen by following the call tree.

### What was done in addition

| What | Where | What it helped |
|---|---|---|
| Give the same weight to every instruction that reads a variable | `cost_since` in `gen.ku` | About 10 programs by 1 to 3% |
| Compare only the high byte with a number whose low byte is 0 | `compare` in `gen.ku` | `objmove` 6% |
| Leave out the test at the entry for greater and less too | `holds` in `gen.ku` | `bcdscore` 7% |
| Count `for j in i + 1..N` in one byte | `one` in `opt.ku` | `collide` 8% |
| Reorder `x = ..; y = ..; if x` to `x = ..; if x; y = ..` | `near` in `loops.ku` | `collide` 7% |
| Try likely choices for U and Y first, and stop when it gets no better | `place.ku` | 24% less time to compile |
| Read arrays that lie close together with one pointer, and test the end of the loop by the pointer too | `beside` and `ended` in `loops.ku` | `collide` 24% |
| Share a pointer even between only two such arrays | `beside` in `loops.ku` | `clamp` 37% |
| Turn a multiplication that calls a routine into an addition per turn | `product` in `loops.ku` | `list16` 36% |
| Use the value read by the condition, and the flags of the counter, without making them again | `turns` in `gen.ku`, `to_zero` in `loops.ku` | `insertion_sort` 15%, `isort` 13% |
| Count short loops in A | `in_a` in `peep.ku` | `memops` 21% |
| Shorter instructions for values that go through D, for comparing with 1, for `ldd #0`, and for a jump over one byte; returns are used twice | `shorter`, `over_one` and `return_of` in `peep.ku` | The compiler is 2.2% smaller, the speed stays |

### What remains

Most of what is slow is slow because a value already at hand is thrown away and made again. It is best to count the cycles per instruction and start with those that are superfluous.

- Outside the inner loop of `insertion_sort`, the address of `data[j]`, which a pointer already points at, is made once more.
- `objmove` reads back the `o.x` and `o.y` it has just written (12%). Removing that changes the order of writes to memory. It must be done only where it is certain that no writes to a device change places.
- `insertion_sort` becomes 10% faster if a third candidate is tried, but the total time grows by 30%.

## What to watch

- **It must be able to compile itself.** `ku-gen2` is 38,453 bytes and has 5.0KB of memory left when compiling a large function. A `ku-gen2` made with `-O1`, however, has only about 2.2KB, and the `compiles_itself` test runs with that too. The way that has to stay open is from one `-O2` compiler to the next, and there it asks for 4KB in every stage. If it runs short, see first whether `ku-opt` has put too much into the largest function (`LARGE` in `inline.ku`), then split it (splitting `simp.bin` gained more than 1.4KB). `ku-parse` has 5.2KB left when compiling `ku-gen2` and `ku-borrow`, so new functions and globals there count, too. One optimization may add about 500 bytes at most. The memory kept for the stack (`mem.start`, 1.5KB now) comes from the same place. `ku-link` sees to it that functions that can come back to themselves look for the stack, so nothing has to be written for that.
- **The speed of `ku-gen2` itself.** Compiling all stages with `-O2` takes 7.3 billion cycles (the 7 stages without `ku-cache`), about half of it in `ku-gen2`. For each of the 1 to 5 placements tried, `gen.build` and `peep.tidy` run from the start. A change that adds trials has to be timed as well.
- **What cannot be written.** `own` is a reserved word. The whole grammar is in `LANGUAGE.md`.
- Only reads and writes that are not of a device (`look.is_io`) may be removed.
- **Loops that wait for an interrupt.** `while flag == 0 { }` reads it again every time. A value read from memory must not be remembered across the head of a loop (`turns`; the test is `waiting` in `selfhost`).

## How to measure and check

```
cargo build --release
cargo run --release --bin stages 2            # comparison programs
cargo test --release --test stages            # random programs, the later stages only
cargo test --release --test selfhost          # all stages; compiles_itself compiles itself twice
KU_SEED=1000 KU_SELF=500 cargo test --release --test stages random
```

To look at what comes out for one program:

```
ku kit k                                      # make the stages again, in k/
ku run --max 9000000000 k/ku -- -O2 -L k -o out FILE.ku
cargo run --release --bin dis out             # disassemble
ku list --target fuzix FILE.ku                # what the Rust version makes
```

`dis` tells apart neither functions nor data. The start-up code begins at the first `$0110`, and `main` is where its `jsr` goes.

One commit per optimization. Writing the values of `stages 2` before and after, and the size of `ku-gen2`, in the commit message makes it easier to compare effects later.

## Inside ku-gen2

| File | Job |
|---|---|
| `main.ku` | Reads the tree and hands over the functions one by one |
| `place.ku` | Tries the choices of variables for U and Y and writes the best |
| `gen.ku` | Turns expressions and statements into instructions. `best` tries the ways in turn, and `f` (Facts) remembers what is in the registers. `turns` cuts what is known at the head of a loop down to what still holds when a turn comes back, and compiles it again |
| `peep.ku` | Removes unused results, joins pointer moves, links branches, takes shorter instructions, decides the frame, writes the bytes |
| `ins.ku` | The table of instructions, with their sizes and cycles |
