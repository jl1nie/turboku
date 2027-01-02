# Examples of the rules

[日本語](../../docs/ja/rules.md)

The rules of `LANGUAGE.md` are checked one by one with short programs. The answers are decided from `LANGUAGE.md`; never copy the output of a compiler. If they do not match, fix either the compiler or `LANGUAGE.md`.

```
cargo test --release --test rules                        # Rust version, 4 settings
cargo test --release --test selfhost what_the_spec_says  # ku version, -O0 -O1 -O2
```

Any compiler can use them. The part that reads them is `tests/common/rules.rs`.

## How they are written

The number at the start of a file name is the chapter of `LANGUAGE.md`. The contents are a sequence of these lines.

| Line | Meaning |
|---|---|
| `# 13.9 ...` | The rule that the examples from here on check |
| `= text [3]` | It compiles and runs, writes `text` and ends with 3. `[0]` can be left out. `\n` is a new line. If there is a `$`, only what comes before it is compared |
| `! 4 moved` | There is a mistake of the kind `moved` on line 4 |
| `! a:2 private` | There is a mistake on line 2 of the file `a.ku` |
| `@ a` | From here on it is the file `a.ku` |
| Any other line | The program. If there is no `fn main(`, the whole is wrapped in `fn main() { }` (line numbers do not change) |

Of a mistake, only the line and the kind are compared. The text may differ between compilers. The kinds, and the words each compiler uses for them, are in `KINDS` in `rules.rs`.

What may differ is listed in chapter 22 of `CONFORMANCE.md`.

On the m68k an address and a `usize` have 4 bytes. `m68k/width.txt` has the programs of this folder whose answer depends on that, with the answer there; `cargo test --release --test m68k_ku` takes those and all others of this folder.

## Rules that are not here

| Rule | Where it is checked |
|---|---|
| Reading and writing devices (chapter 3) | `tests/common/device.rs` |
| All combinations at the edges of integers (chapter 25) | `edges_of_integers` in `tests/selfhost.rs`, `tests/programs.rs` |
| Detailed examples of checking views (chapter 26) | `tests/common/views.rs` |
| When range checks disappear (chapter 27) | `tests/ranges.rs`, `tests/common/ranges.rs` |
| OS calls (chapter 20) | `tests/fuzix.rs` |
| Compiling itself gives the same (chapter 11) | `compiles_itself` in `tests/selfhost.rs` |
