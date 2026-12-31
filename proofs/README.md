# Proofs of the rules

[日本語](../docs/ja/proofs.md)

Four of the rules that keep a program of ku from breaking memory are written down here for a small model and proved in [Lean](https://lean-lang.org): whatever passes the check does not break, however long it runs and whichever way it goes.

**This does not prove that ku is safe, or that the compilers follow the rules.** The models are written by hand from the rules. Whether a compiler does what they say is what the other tests are for (`tests/`).

## To check all of it

```
cd proofs
lake build
```

`lake` comes with Lean. [elan](https://github.com/leanprover/elan) gets the version in `lean-toolchain`; nothing else is needed, no Mathlib. It takes less than a minute. It ends with `Build completed successfully`, or fails.

It fails too when a proof has a gap (`sorry`) or rests on an axiom that was added. At the end of each proof stands which axioms it may use, the three that belong to Lean (`propext`, `Classical.choice`, `Quot.sound`), and `#guard_msgs` compares that with what it uses.

## What is proved

| Rule | `LANGUAGE.md` | Model and check | Proof | In the compilers |
|---|---|---|---|---|
| Names for what is inside an enum: while one is used, the enum does not become another variant | chapters 6 and 26 | `Core`, `Names` | `names_safe` in `NamesProof` | `src/borrow.rs`, `self/borrow` |
| Slices do not outlive what they look at | chapter 26, rules 2 and 4, `from` | `Life` | `life_safe` in `LifeProof` | the same |
| A `Shared` is not used when its memory was given back | chapter 28 | `Refs` | `fixed_safe` in `RefsProof` | the same |
| A range check that is left out would never have failed | chapter 27 | `Range` | `range_safe` in `RangeProof` | `src/bounds.rs`, `self/lower/src/bounds.ku` |

Each model has three parts: what a program is, what happens when it runs (with a result `bad` for what must not happen), and the check, a function that says yes or no. The theorem says that a program for which the check says yes never comes to `bad`.

Next to each check are small programs. Those that break have to be refused and those that are right have to pass; `lake build` looks at that as well. So a check that refuses everything would not do, and neither would a model in which nothing can break.

## What the models leave out

A hole may still be in anything that stands here. Such things were only tried with examples.

- **All of them:** the machine code, the optimizer, the library, files with `unsafe`, running out of stack.
- **Names in enums:** nodes; enums of numbers alone, which may be named anywhere; which element of an array and which field of a struct it is; `return`, `?` and `break`; moving values that have an owner. The model is stricter than the compilers in how long a name counts as used (to the end of its block) and in what is remembered of a view in a local variable. The compilers are stricter about closures, which do not store a view in a variable from outside.
- **Slices:** changing the original while it is viewed, closures, names in patterns, `replace`, values with owners and `drop`, nodes, fields told apart.
- **`Shared`:** it holds only if what goes into a node that was there before, or into a global variable, leads to no memory that is given back. The compilers do not refuse the rest, and chapter 28 says what they may miss; for that reason `arena.mark` is an `unsafe fn` (chapter 26), and the examples begin with `unsafe`. Not in the model: `return` and `break`, giving a mark away early or to a function, a `Shared` in a struct or array, closures, names and slices of what is in a node.
- **Range checks:** it is the way the ku version works it out, with its 16 bits. The Rust version has the same rules, but counts with more bits. Not in the model: `u8` and `i8`, `&`, `>>` and conversions, `for` with its range, `match`, the ranges of parameters. What holds at the start of every turn of a loop is given, not found.

## The examples

`examples/` has the programs of ku that were made to break each rule, and some that are right, with what a compiler has to say: `names.txt`, `life.txt`, `refs.txt` and `range.txt`. They are in the form of `tests/rules` (see its README) and are not part of the usual tests.

```
RULES=proofs/examples cargo test --release --test rules                        # Rust version
RULES=proofs/examples cargo test --release --test selfhost what_the_spec_says  # ku version
```

## When a rule changes

1. Change the check in the model (`Names`, `Life`, `Refs` or `Range`) first, and add a small program that shows why.
2. `lake build` shows which steps of the proof do not hold any more. If the new rule has a hole, there is a step that cannot be done.
3. Then change the compilers, and add examples to `tests/rules`.

Writing a rule down so exactly has found more than the proofs themselves have: most holes showed while the rule was put into words, or while small programs were made that should break it.
