# The rules of the ku language

[日本語](docs/ja/LANGUAGE.md)

This is what a `ku` program means. It is the same on every machine and in every compiler; a compiler that differs is wrong. What depends on the machine, such as sizes, layout and how values are passed, is in `ABI-6809.md`. How the compilers are made, and how fast they are, is in `IMPLEMENTATION.md`. Why things were decided this way, and what is still open, is in `DESIGN.md`.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

`ku` is a working name. The version is still 0 and rules may change.

## 2. An example

```
fn gcd(a: u16, b: u16) -> u16 {
    if b == 0 { return a }
    return gcd(b, a % b)
}

fn find(s: []u8, key: u8) -> Option<usize> {
    for i in 0..s.len {
        if s[i] == key { return Some(i) }
    }
    return None
}

enum Shape {
    Dot
    Circle(u8)
    Rect(u8, u8)
}

fn area(s: &Shape) -> u16 {
    match s.* {
        Dot => return 0
        Circle(r) => return u16(r) * u16(r) * 3
        Rect(w, h) => return u16(w) * u16(h)
    }
}
```

### Comments

A comment goes from `//` to the end of the line. It can stand on a line of its own or behind what the line says, also in the middle of an expression that goes on in the next line. In a text and in a character, as in `"a//b"` and `'/'`, it is no comment. There is no other kind: `/* */` is an error, and `///` is a comment like any other.

### For those who know Rust

Where something is written as in Rust, it is meant to do the same. These are the places where it does not, and no message tells:

| Written | Here | In Rust |
|---|---|---|
| `let b = a` with a `struct` | A copy, unless it has an owner or a `[]mut` in it (chapters 13 and 26) | It moves, unless it is `Copy` |
| `a + b` that does not fit | The low bits remain, always (chapter 25) | `panic` in a debug build |
| `a / 0` at run time | Has a result (chapter 25) | `panic` |
| An integer that nothing decides | `i16`, or wider if the values need it (chapter 4) | `i32` |
| `'a'`, and `{c}` with it | A `u8`, and its number; `{c:c}` writes the character (chapter 24) | A `char`, and the character |
| `print("{f()} {g()}")` | `f`, write, `g`, write (chapter 24) | Both first, then write |
| `Shared<T>` | Copied like a number. It counts nothing and frees nothing, and what it leads to can be changed. Once its memory was given back, it can show another node of the same kind (chapter 28) | `Rc<T>` counts and frees, is copied with `clone`, and is only for reading |
| `a == b` with two of them | Whether both lead to the same node | What they hold |
| `replace(&mut a[i], f())` | `f` first, then the place (chapter 7) | The place first |
| A value given away on one side of an `if` | On the other side it is cleaned up behind the `if` (chapter 13, rule 6) | At the end of its scope |

These have another way of writing. Whoever writes them as in Rust gets a message:

| Here | In Rust |
|---|---|
| `var x = 1`, also `let mut x = 1` | `let mut x = 1` |
| `P(1, 2)`, `Shape.Circle(3)` | `P { x: 1, y: 2 }`, `Shape::Circle(3)` |
| `[]u8`, `[]mut u8`, `[4]u8` | `&[u8]`, `&mut [u8]`, `[u8; 4]` |
| `p.*` for `&T`, `&mut T` and `*T`; `*T` | `*p`; `*mut T` |
| `match p.* { Some(ref n) => ... }` where `p` is a reference (chapter 9) | `match p { Some(n) => ... }` |
| `for x in s` gives the elements of a slice; `for x in &s` references to them | `s.iter().copied()`; `for x in s` |
| `p.* == q.*`, `p.* + 1` | `p == q`, `p + 1` for two references as well |
| `own struct File { ... } drop close` | `impl Drop for File` |
| `from` in place of lifetimes (chapter 26) | `&'a T` |
| `} new trees` behind a type: its nodes lie in the arena `trees` (chapter 28) | `arena.alloc(...)` of a crate |
| `for i in 0..g.len { ... g[i] ... }` for a list in a global variable that holds more than integers (chapter 18) | `for x in &g` |
| A part with an owner is named, not `_` (chapter 13, rule 5) | `let (a, _) = t` |
| `let n = pair().1` on the line before (chapter 13, rule 10) | `if pair().1 > 0 { ... }` |
| No statements in the middle of an expression (chapter 7) | A block can stand anywhere |
| A comment over several lines has `//` on each (chapter 2) | `/* ... */` |
| `main` is only started by the system; the program cannot call it (chapter 20) | `main()` can be called like any other |
| Generic types, but no generic functions and no traits (chapter 6) | Both |

## 3. Types

| Type | What it is |
|---|---|
| `u8` `i8` | 8-bit integers. Arithmetic wraps around on overflow |
| `u16` `i16` | 16 bits, likewise |
| `u32` `i32` | 32 bits, likewise (chapter 15) |
| `usize` | As wide as an address of the target: 16 bits on the 6809. Without a sign |
| `bool` | `true` / `false`. Not an integer type |
| `&T` `&mut T` | A reference: leads to a value to read it, or to change it as well (chapter 9) |
| `*T` | An address of which nobody checks where it leads. What is there is reached only in an `unsafe { }` (chapter 26). There is no `null` |
| `Option<&T>` `Option<*T>` | One that may be missing (chapter 6) |
| `[N]T` | An array. The length is a constant |
| `[]T` `[]mut T` | A slice: an address and a length (chapters 18 and 26) |
| `[..N]T` | A list that holds up to N (chapter 18) |
| `struct` | A group of named values, one at least |
| `(A, B)` | A tuple of two to four values (chapter 21) |
| `fn(u8) -> bool` | A function as a value (chapter 14) |
| `enum` | One of several shapes (chapter 6) |
| `Shared<T>` | Leads to a node that `new` has made (chapter 28) |

Integers have these widths on every machine, `usize` excepted. The width of a pointer and of `usize`, and the size and layout of the other types, are decided per target (for the 6809, chapter 3 of `ABI-6809.md`). That goes for gaps between fields and for the addresses at which a type can lie, too. `sizeof(T)` is the size on the target being compiled for. It can stand in a constant, also when `T` is declared further down. A constant or a size that is needed to know itself is an error.

- Integers are never converted to one another automatically. Write `u16(x)` (the same as `x as u16`). When widening, the sign is extended if the original type is signed.
- `usize` is a type of its own, also where another integer has the same width: with a `u16`, write `usize(i)` or `u16(n)`. It is the only integer whose results may differ from machine to machine, so take it for lengths, places and addresses, and another type for everything else. A type or function of your own with this name comes first.
- A type has a largest size, which is decided per target (for the 6809, chapter 3 of `ABI-6809.md`). An array, list, tuple, struct or enum that would be larger is an error.
- A global array begins at an address where any type can lie, a `[N]u8` too. So it can be the memory for something else, as for an arena.
- A variable of type `&T` or `*T`, or a struct or array that contains one, cannot be declared without a value. Global variables and arrays of `Option<&T>` and `Option<*T>` start as `None`. `0 as *T` is an error.
- `as` converts between `*T` and `usize`, and no other integer. A reference becomes a pointer with `&x as *T` or `&mut x as *T`, never by itself. `as` does not turn `Option<*T>` into `*T`: look inside with `if let` or `match`. Making a pointer needs no `unsafe { }`; using it does. A function made from a number, `0xF800 as fn()`, needs one already for the `as`, since anybody may call what comes out.
- An address made from a number, such as `0xFFD0 as *u8`, is taken to be a device: its reads and writes are not left out, merged or reordered. The same holds through a `let` variable that holds it, inside a function or outside. For a pointer in a parameter, a `var` or a struct, the compiler cannot know where it points, so the promise is these two:
  - A read that is written is done, even if the value is not used. When you only write, nothing is read in addition.
  - Two reads of the same place with no write between them may become one. So may a read of a value just written. A read on every turn, as in `while p.* & 1 == 0 {}`, is not merged.
- A value of any type can be assigned, passed and returned. How it is passed is in chapter 9 of `ABI-6809.md`.

## 4. Type inference

Inference works **only within a function**. The types of parameters and results are written.

- Integer literals, and `var` / `let` without a type, start out as "not yet decided" and are decided where they are used together with a value of a known type. A later line may decide.
- Arithmetic between constants (`300 * 200`) is treated as one literal with that result.
- A shift count is `u8`, whatever the type of the left side (chapter 25).
- An integer that is never decided is `i16`. If any of its values is above 32767 it is `u16`; above 65535, `u32`; below -32768, `i32`. If a value that calls for `u16` or `u32` is mixed with a negative one, such as 40000 and -1, it is an error because the negative value does not fit. Write `i32` then (if there is also a value below -32768, it is `i32` without being written). It is never `usize`: that has to be written, or come from a value it is used with.
- Type arguments of an `enum` are decided in the same way (`let r = Some(x)`).

```
var count = 0          // u16, decided by return count
let half = n / 2       // the same type as n
```

## 5. Statements

- The first value of a global variable can be a constant, a string, the name of a function, or an array, struct or tuple of those (`let keys: [2]Key = [Key("F2", save), Key("F3", open)]`). This is the only place where values can be listed with `[ , ]`; inside a function, put them in one by one
- `let x = expr` (cannot change), `let mut x = expr` (can change), `let mut x: type` (no first value; give it one before use, see the end of this chapter)
- `var x` is short for `let mut x` and means the same. The examples and the library use `var`. It also works for global variables, and for taking apart, as in `var File(id, _) = f`
- A parameter, and a name in a pattern (chapter 6), cannot be changed either, unless `mut` stands in front of it: `fn f(mut n: u8)`, `|mut n| ...`, `Some(mut n) => ...`. What changes is the copy that belongs to the function, not what it was taken from. The variable of a `for` and a name in a chain (chapter 18) cannot be changed
- `x = expr`, `+= -= *= /= %= &= |= ^= <<= >>=`. For a `*T`, `p += 1` moves on by one element; a reference is not calculated with
- `if cond { } else if cond { } else { }`, `while cond { }`, `loop { }`, `break`, `continue`, `return expr`. `if`, `match`, `loop` and a block `{ }` can also be values (chapter 7)
- `for i in a..b { }` stops before b. So b may be one more than the type holds: `0..256` goes over every `u8` and `-128..128` over every `i8`, also with `.rev()`. `for v in array { }` gives the values of the elements, `for p in &array { }` references to read them, `for p in &mut array { }` references to change them. Slices, lists, and structs that name a `next` can be looped over too (chapter 18)
- `match expr { pattern => statement, ... }`
- `if let`, `while let`, `let ... else` (chapter 6), and `?`, which returns a failure (chapter 23)
- `\` in characters and strings: `\n` `\r` `\t` `\0` `\\` `\'` `\"`, and `\x1b` with two hexadecimal digits
- A condition is a `bool` and nothing else. Write `if x != 0`
- `fn stop(n: u8) -> ! { ... }` is a function that never returns. It is an error if its end can be reached
- A statement ends at the end of the line. `;` is only for putting two or more on one line. An expression goes on in the next line when the operator stands at the end of the line before
- **Where the value of a line is thrown away, and behind a `return` with a value, the next line cannot begin with `-`, `(`, `[` or `&`.** It would look as if the expression went on there. Put the operator at the end of the line before, or write `let _ =` in front of the value that is not wanted. Behind a statement without a value such a line is right
- Within a file, a parameter or variable cannot have the name of a constant

A variable declared without a value **must have been given one before it is used, on every path**. Reading something that only one side of a branch has set is the error `'x' may have no value yet`. `Option<*T>` is no different: to start with `None`, write `= None`. There are three exceptions.

- Global variables start filled with zeros (`None` for an `Option`).
- Arrays, and structs that contain arrays, are filled element by element, so they are not checked. In them, slices, enums and `bool`s start as in a global variable: an empty slice, the first variant (`None` for an `Option`), `false`. Numbers are not set; what they are is undefined. Where the first variant holds a reference, a pointer, a `Shared` or a function, there is no such start, and leaving out the first value is an error, for a global variable too. Arrays of owned values are checked.
- Lists start empty.

The address of a local variable (`&x`, `&x.n`, a slice of a local array) **cannot be used once the function has ended**. Returning it, or storing it in a global variable, is an error. The compiler follows the address through other variables, structs and functions (chapter 26).

## 6. enum and match

```
enum Option<T> { None, Some(T) }          // built in
enum Result<T, E> { Ok(T), Err(E) }       // built in
struct Pair<A, B> { a: A, b: B }
```

- A value is made with `Shape.Rect(6, 7)`. If only one enum has a variant of that name, `Rect(6, 7)` is enough. For a struct, `Point(3, 4)`.
- `match` is **checked for missing cases at compile time**. For an enum, every variant or `_` is needed. For an integer, `_` is needed (unless, for example, all 256 values of a `u8` are written). It is an error to write the same value or variant twice, to write `_` twice or next to a `|`, and to write `_` as well as every variant of an enum. `_` may stand before other patterns.
- Patterns are `Circle(r)`, `Circle(_)`, `Dot | Circle`, and for integers `0`, `1 | 2`, or the name of a constant. Alternatives can name values if all of them give the same names to values of the same type in the same place, that is, with values of the same types before them: `Add(a, b) | Sub(a, b, _)`. If one of the names takes an owned value (chapter 13), the owned values that are left without a name have to be the same, at the same place, in all of them too, since they are cleaned up where the arm begins; where they differ, write an arm for each.
- **Only types are generic.** All that happens per type is deciding the size and where the tag is, so no machine code is added. Generic functions are left for later; there will be no traits.
- `match` can also branch on integers and constants.

### Values that may be missing

```
if let Some(p) = find(3) && p.v > 1 { ... } else { ... }
while let Some(p) = rest { ...
    rest = p.next }
let Some(p) = find(3) else { return None }     // no match: leave here
```

- A `let` in a condition can be joined to ordinary conditions with `&&`, as many as you like. The name can be used in the conditions after it and inside the `{ }`.
- The `else` of a `let ... else` ends in `return`, `break`, `continue`, or a call that does not return.
- That holds for owned values (chapter 13) too: when a condition behind the `let` is false, the value is cleaned up there, before the `else` or behind the loop (rule 9).
- `== None` works. An `Option` of a reference or a pointer is the same size as that itself (its representation is in chapter 6 of `ABI-6809.md`).

### Using a value where it is: `ref n` and `ref mut n`

A name in a pattern gets a copy, or the value itself where that is not copied (an owned value, chapter 13; a `[]mut`, chapter 26). With `ref` in front it gets a reference (chapter 9) to the value inside the enum.

```
var is = next()                      // a variable of this function
match is {
    Num(ref mut n) => n.* += 1       // changes the enum
    Text(ref line, _) => show(line)  // reads it without a copy
    _ => {}
}
if let Some(ref f) = disk { con.write(name(f)) }    // `disk` is one as well; the file stays in it
```

- `ref n` gives a `&T`, `ref mut n` a `&mut T`, as `&` and `&mut` would. It works in `match`, `if let`, `while let` and `let ... else`. `Num(mut n)` without `ref` changes only the copy (chapter 5).
- `&n` in a pattern is an error. In Rust it means the opposite: a copy of what a reference leads to.
- `ref` has this meaning only in a pattern, in front of a name. Elsewhere it is an ordinary name.
- What a reference leads to is matched as `match p.*`: a `match`, an `if let` or a `let ... else` of the reference itself is an error.
- **Until its last use, the enum around it may not change** (chapter 26), so it never turns into another variant under the name. Two names of one pattern are two places, and both may be written.
- **`ref` is for an enum in your own variable and for what is in a node (chapter 28). Elsewhere take a copy and put the changed value back**, because somebody could make another variant of it there unseen (chapter 26, rule 3):

```
if let Num(n) = pool[e].is { pool[e].is = Num(n + 1) }
for p in &mut pool { if let Num(n) = p.is { p.is = Num(n + 1) } }
```

- An owned value stays where it is. Another name of the same pattern cannot take an owned value out.
- What is matched has to have a place: a variable, a field, an element. The result of a function has none.
- `ref mut n` needs something that can change, not a `let` variable or something lent with `&`.

Notes:

- "Your own variable" includes its fields and elements, and what a `ref` name leads to that was made from it; in a closure it is one of the closure. A global variable, what any other reference leads to (a parameter `&T`, the `p` of `for p in &x`), a slice, what a pointer leads to and an enum in a field of a node are "elsewhere".
- An enum that has nothing but integers in all its variants can be named into wherever it is, as no memory breaks whatever it becomes. Structs and arrays of integers count too; a `bool`, a slice, a pointer, another enum or an `own struct` is not an integer. For a file in a global variable, an `Option<os.File>`, there is `os.at(&file)`: an `Option<&File>`.
- An owned value, and one with a `[]mut` in it, is not copied. Take it out with `replace` and put it back: `if let Text(s, n) = replace(&mut t.is, No) { t.is = Text(s, n + 1) }`.

What an arm works out may itself change the enum: that is an error too. Take the value by name first and store the result afterwards.

## 7. Expressions

Precedence, strongest first: `f(x) a[i] s.f p.* e?` → `- ~ ! &` → `as` → `* / %` → `+ -` → `<< >>` → `&` → `^` → `|` → `== != < <= > >=` → `&&` → `||`

Comparison is weaker than `&` and `|`, so unlike in C, `x & 2 == 0` means what it says. Comparisons cannot be chained. What stands in front of a value comes before `as`: `-n as u16` is `(-n) as u16`.

`<`, `<=`, `>` and `>=` are for integers and for addresses (`*T`). A `bool`, an enum, a `Shared` and a function are only equal or not.

What compares where two things are, and looks as if it compared what they hold, is an error:

- `==` and `!=` between two slices, and so between two strings, in an `Option` as well (`a == None` is right). `str.eq(a, b)` looks at the characters.
- `&a == &b`, and between any two references. Write `a == b`, or `p.* == q.*`.

To compare the addresses, make pointers of both: `&a as *T == &b as *T`. Two `Shared` are equal when they lead to the same node (chapter 28).

### `if`, `match`, blocks and `loop` as values

**The value of a block is the expression that is its last statement.** It can be all of a value: behind the `=` of a `let`, a `var` or an assignment, behind `return` and `break`, and as the last expression of another block, of an arm or of a body.

```
let x = if a > 2 { 10 } else { 20 }
let t: []u8 = match n { 0 => "zero", 1 => "one", _ => "many" }
let y = {
    let b = a * 2
    b + 1
}
let n = loop {
    i += 1
    if i > 6 { break i }        // the value of the loop
}
fn area(w: u8, h: u8) -> u16 { u16(w) * u16(h) }    // no return needed
```

**In the middle of an expression there are no statements.** Only an `if` or a `match` can stand there whose ways are one value each:

```
f(x, if c { 1 } else { 2 })
f(x, { count += 1; count })     // error: take its value with let on the line before
let q = c && { s = b; true }    // error, likewise
```

- The middle is every place that is not named above: an argument, what an operator such as `+` or `&&` joins, an index, the condition of an `if` or a `while`, what a `match` or a `for` looks at, and what stands behind `+=` and its like (`x += e` is `x + e`). A block with something behind it, as in `{ ... }.len`, is in the middle too.
- `return`, `break` and `continue` are statements there. A call of a function that never returns is a value.
- `unsafe { value }` (chapter 26) can stand there too, with one value in it and nothing else.
- The body of a closure is a body of its own, wherever the closure stands.

What else holds for them:

- The body of a function that returns something, and of such a closure, gives its last expression back. `return` still works, at the end too.
- Every way through has to give a value, so an `if` needs its `else`. All the values have the same type. A way that leaves instead (`return`, `break`, `continue`, `panic`, a function that never returns) needs none.
- A `loop` gets its value from `break value`. In a loop that is a value, each `break` has one. `while` and `for` are no values.
- What stands before the last expression are statements, and an expression without an effect is an error there.
- When nobody wants the value, they are statements as before: `if a { f() } else { g() }` throws away what `f` and `g` return.
- Variables of a block end with it. An owned value (chapter 13) that is the value of the block moves out of it; the others are cleaned up at its end.
- What stands behind `&&` and `||` cannot give away an owned variable from outside, because it may not run.

### Order of evaluation

**An expression is worked out from left to right.** Values are read and functions are called in the order they are written. If a later call changes a variable, a value read earlier does not change.

```
var x: u16 = 1
fn change() -> u16 {
    x = 2
    return 0
}

x + change()            // 1
change() + x            // 2
two(x, change())        // two(1, 0)
P(x, change())          // P(1, 0)
s[x..][change()]        // from x before the change
```

- Arithmetic, comparisons, arguments, the values of structs, enums and tuples, indexes, both ends of a slice and both ends of a `for` range all follow this order. In a call through a function value, the function comes before the arguments.
- In `s[f()]` the slice in `s` is read before `f` is called. If `f` puts another slice into `s`, the element is still one of the first.
- `&&` and `||` do the left side first, and do not look at the right side if the result is already known.
- **In an assignment the right side comes first, and the place after it.** The `i` in `a[i] = f()` is the value after `f` has changed it. `x += f()` also calls `f()` first and reads `x` after that. In `x = x + f()` the `x` is inside the expression, so `x` is first. `a[f()] += g()` calls `g`, then `f`, and works out the place once. `replace(&mut place, value)` also does the value first.
- When `?` leaves, only what is to its left has been done.

## 9. References: `&T` and `&mut T`

`&x` makes a `&T`: it leads to `x`, to read it. `&mut x` makes a `&mut T`: it can change `x` as well. They are types like any other, for parameters, variables, fields, elements and results.

```
struct P { x: u16, y: u16 }
fn up(n: &mut u16) { n.* += 1 }
fn sum(p: &P) -> u16 { return p.x + p.y }

var a = P(3, 4)
up(&mut a.x)                    // the caller writes the same mark
let p = &a
con.putn(sum(p) + p.x)
for x in &mut buf { x.* = 0 }   // x is a &mut u8
```

- **`p.*` is what it leads to**, to read and to assign: `n.* += 1`, `p.* = P(1, 2)`. That is so for every reference, wherever it came from: a parameter, `let p = &x`, `for p in &xs`, a `ref` name in a pattern.
- **A field, an index and a part go through it by themselves**: `p.x`, `p[i]`, `p[1..]`; `p.len`, `p.push(x)`, `p.pop()` and `p.clear()` of a list and the start of a chain likewise. Everywhere else `.*` is written: `p.* + 1`, `p.* == 3`, `match p.* { ... }`.
- `p = &b` lets a `var p` lead somewhere else. `p.* = b` changes what it leads to.
- A `&T` is copied like a number. A `&mut T` is not copied, it moves, or it is lent: handing it to a parameter lends it, and so does `&mut p.*` (chapter 26, rule 7).
- A `&mut T` can be given where a `&T` is wanted, not the other way round. A `let` variable cannot be lent with `&mut`.
- It is one address, and calls cost no more than with a `*T`. It always leads to something that is there: chapter 26 says how long, and what may not change meanwhile. There is nothing to check when the program runs.

### In the corners

All of this is as in Rust. What Rust would take and is an error here is marked with (error).

| Written | What it is |
|---|---|
| `struct S { r: &T }` | An `S` looks at something, as if it had a slice in it: chapter 26 holds for all of it. Nothing is written for how long |
| `Option<&T>`, `Option<&mut T>` | As large as a pointer. `Some(p)` copies the `&T`; a `&mut T` moves out, or stays with `Some(ref mut p)` |
| `fn first(l: &L) -> &T` | Looks at what `l` leads to. With two parameters it could come from, `from` says which (chapter 26) |
| `&a` of an array or a list | A `&[N]T`. Where a `[]T` is wanted it is one, also out of a variable `p`; `&mut a` a `[]mut T`. For a list see chapter 18 |
| `&[]mut T`, a `&S` with a `[]mut` or a `&mut T` in it | Behind the `&` everything is only read, however deep |
| `&mut []T` | Can let the slice look at something else: `s.* = s[1..]` |
| `f(p)` with a `&mut T` in `p` | Lends it on; `p` can be used again behind the call. `f(&p)` would be a `& &T`: leave out the `&` (error) |
| `& &T`, `&mut &mut T` | Types like any other. Fields and indexes go through all of them; else `p.*.*` |
| `match p`, `if let Some(n) = p` with a reference `p` | (error) Write `p.*`; then a name is a copy, and with `ref` a reference |
| `p == q`, `p < q`, `p + q`, `-p` with references | (error) Write `p.*` |
| `print("{p}")` | What `p` leads to, as `{p.*}` |
| `replace(p, v)` with a `&mut T` in `p` | Puts `v` there and gives what was there. That is also how an owned value is taken from behind a reference: `let f = p.*` is an error then |
| `&3`, `&f()` | (error) `&` needs something in memory; put it in a variable first |
| `var p: &T` without a value | An error; `Option<&T>` can start as `None` |
| `&x` in a pattern | (error) See chapter 6 |
| `\|x\| x.* + 1` handed to a `&fn(&u8) -> u8` | `x` is a `&u8`; the types come from the declaration |
| `&fn(u8)` | Not a reference but a function that is only lent, for parameters only (chapter 14) |
| `&x as *T` | A pointer. Back again only in an `unsafe { }`: `&p.*` |

## 13. Owned types (affine types)

Things that must be "closed exactly once", such as files, are left to the compiler. The type names the function that closes it, and **a value that is still held when it leaves its scope is cleaned up by that function automatically**. Using a value after giving it away is an error at compile time.

```
own struct File { id: u8, pos: u16 } drop close

fn size(f: &File) -> u16 { ... }        // borrows to read; the caller keeps it
fn read(f: &mut File) -> u8 { ... }     // borrows, and changes it
fn close(f: File) { let File(id, _) = f ... }   // takes it; it ends here

fn first(name: []u8) -> Result<u8, u8> {
    var f = open(name)?
    let size = check(&f)?   // f is closed too when this fails and returns
    if size == 0 { return Err(1) }          // and here
    return Ok(read(&mut f))                 // and here, after the read
}
```

You can also write `close(f)` yourself. A value given away is not closed twice. Using `f` after that is the error `'f' was given away on line 42`.

### Rules

1. When a value of an `own struct` is assigned, passed or returned it is **given away, and the original variable can no longer be used**. A `var` can be used again after it is given a new value.
2. A type that contains an owned type is itself owned (`Option<File>`, a struct or array that holds a `File`). It needs no extra mark.
3. **A reference lends an owned value; the owner keeps it** (chapter 9). A parameter `f: &File` reads it, `f: &mut File` can change it, and **the caller writes the same mark**, so that a line shows what may change in it: `size(&f)`, `read(&mut f)`. The other one of the two is an error. What is a reference already is passed as it is: `read(f)` inside of `fn both(f: &mut File)`. In the same way an array or a part of one is passed with `&mut` where the parameter is a `[]mut T`: `fill(&mut buf)`, `fill(&mut buf[..4])`, and what is a `[]mut T` already as `fill(s)`. An array of owned values can only be lent as a whole or by element: `x[..]` is an error.
4. A value cannot be taken straight out of a field, an array element, a global variable, or from behind a reference or a pointer. Swap it with **`replace(&mut place, new value)`** and receive the old value.
5. A struct is taken apart with `let File(id, _) = f`. When `match` names a value, the value moves to that name. With `Some(_)` it does not move. **Where a value is taken apart, every part with an owner gets a name**: `let P(_, b) = p` and `Pair(_, b) => ...` are errors if the first part has an owner. Write `let P(a, b) = p`, and `a` is cleaned up with the others at the end of the block. To take an `own struct` apart uses all that is in it, as cleaning it up does (chapter 26): when what a reference in it looks at has changed, `let O(_, g) = o` is an error too, also if only `g` gets a name. `let _ = open(name)` cleans up what the call gives at once. For a variable with an owner `let _ = f` is an error, as Rust would leave `f` as it is there; write `close(f)`.
6. A variable given away on only one side of a branch cannot be used after the branches meet. On the other side it is cleaned up where they meet, that is, at the end of the `if` or the `match`; if there are several, the one that was made first goes first. A variable from outside a loop can be given away inside it only if that turn leaves the loop or gives the variable a new value.
7. **Inside an expression, too, a variable that was given away is used no more** (rule 1). What stands further left is worked out first: `g(read(&f), f)` is right, and `g(f, read(&f))` is an error. A view made before it in the same expression must not be needed afterwards: `see(&f, close(f))` and `g(&f, f)` are errors. It gets no new value there either, also not in a closure that stands in the expression: `g(f, (0..n).any(|i| { f = open(i); true }))` is an error. Use two lines. Of the ways of an `if` or a `match` only one is taken: `g(if size(&f) > 1 { eat(f) } else { 0 })` is right. So is `f = next(f)`, as the place is no part of what stands on the right.
8. An `own struct` must name the function that cleans it up with `drop name`. That function must be in the same file and take exactly one value of the type. Its result is thrown away (it cannot return an owned value). The type cannot have type parameters.
9. **A value still held when its variable goes out of scope is cleaned up by that function.** It does not matter whether the scope is left by the end of the block, `return`, `?`, `let ... else`, `break` or `continue`. The order is the reverse of the order of creation. When one value contains several, they go in the order of the fields or elements. In `if let Some(f) = open(n) && small(&f) { A } else { B }` the scope of `f` is the conditions after it and `A`: if `small` is false, `f` is closed before `B`. If several `let` have taken something by then, it goes in the reverse order here as well, and in a `while` before the loop is left. If the value was in a variable, that variable cannot be used in `B`, as it may have been given away (rule 6). The same holds for a parameter taken by value: give a file to `fn f(x: File) {}` and it is closed there.
10. A value that is overwritten, and a result that nobody receives, are cleaned up too. When overwriting, the new value is worked out first and then the old one is cleaned up. The value of a `return` is also worked out before the cleaning. When only a part is taken of a value that has no name, as in `let n = pair().1`, the rest is cleaned up at the end of the statement; where that is in a way of an `if` or a `match`, or behind `&&` or `||`, at the end of that. **In the condition of an `if` or a `while` an owned value cannot be left without a name**: `if pair().1 > 0 { ... }` and `if let Some(_) = open(n) { ... }` are errors. Take it with `let` on the line before, or give it a name: `if let Some(f) = open(n)`. The same holds for what the condition does not name: `if let Ok(n) = f()` is an error if there is an owner in the `Err`. Write a `match` that names both. `let Ok(n) = f() else { ... }` and `let Ok(_) = f() else { ... }` are statements and no conditions, so they are right.
11. The same holds when an expression is left halfway. If `take(f, g()?)` returns at the `?`, `f` has not been given away yet and is cleaned up. Here too the one that was made last goes first.
12. The cleaning function itself must end its value by taking it apart (`let File(id, _) = f`). Leaving it whole would call the function again, so it is an error.
13. `os.exit` and `panic` do not clean up. Values in global variables are not cleaned up at the end of the program. In both cases the OS closes the files.

### What gets past the checks

- What is behind a `*T` is not checked, wherever the pointer came from: `0x1234 as *File` is one. So it is reached only in an `unsafe { }` (chapter 26).

The hole that anybody could make a value with `File(3)` was closed when programs of several files came in. Making it, taking it apart and looking inside can be done **only in the file that defines the type** (chapter 16). It is the same for global variables: `var g: File` would be a value "just filled with zeros" that exists from the start, so it is an error. An `Option<File>` starts as `None`.

## 14. Function pointers, and closures that can only be passed

```
fn each(s: []u8, f: &fn(u8)) {
    for c in s { f(c) }
}

var sum = 0
each(&text, |c| { sum += u16(c) })        // reads and writes the outer sum in place
each(&text, &putc)                        // a named function is lent with &

let modes: [2]fn(u8) -> u8 = [same, upper]    // tables work
putc(modes[1]('a'))
```

| | `fn(u8) -> bool` | `&fn(u8) -> bool` |
|---|---|---|
| Where it can be written | Anywhere: variables, tables, structs, results | Parameters only |
| What can be passed | The name of a function, or `\|x\| ...` that uses no outer variable | `&name`, `\|x\| ...`, or lending again what was borrowed with `&` |

- `|x| expr` returns the value of the expression, and `|x| { ... }` that of its last one (chapter 7). A `return` in `|x| { ... }` returns from the closure. The parameter types come from the declaration of what it is passed to.
- Something received as `&fn` can only be called or lent again. So it is never called after the outer variables are gone.
- An address made from a number can be called too: `let beep = unsafe { 0xF800 as fn() }`, and `beep()` jumps to a ROM routine. That there is such a function is a promise of whoever writes the `unsafe`.
- There are no generic functions, so `each` is written once for `u8`, once for `u16`, and so on.

### Ownership and moves

- A closure only **borrows** outer variables. It can read and write them and lend them with `&` and `&mut`, but it cannot give an owned value or a `[]mut` (chapter 26) away (it counts as called any number of times).
- **The outer variables that it uses are lent for as long as the closure is there** (chapter 26, rule 6). In the same call they are not handed over a second time with `&mut`, and not given away: `each(&n, |c| { n += u16(c) })` is an error.
- Owned values that a closure receives as parameters are treated as in any function.
- A closure cannot put a slice or a reference into an outer variable, unless it is one of a string or a global variable (chapter 26). A part of what was in the same variable may go back: `s = s[1..]`.

## 15. 32-bit integers

```
fn scale(x: i16, factor: i16) -> i16 {
    return i16(i32(x) * i32(factor) >> 8)      // fixed-point multiplication
}
var total: u32 = 0
total += 100000
```

- The types are `u32` and `i32`. The four operations, remainder, bit operations, shifts, comparisons, `-` and `~`, use inside arrays, structs and enums, as parameters and results, and reading and writing from closures all work.
- Mixing with 16 bits is an error, as with other integers. Write `u32(x)`.
- **They cannot be used as indexes, in `for` ranges, or in a `match` on integers.** Convert with `usize(x)`.
- In the value of a `const`, the length of an array and the first value of a global variable, arithmetic on constants that have a type is also an error if any step does not fit that type. With `const A: u16 = 300`, `const B: u32 = A * A` is an error because 90000 does not fit in `u16`; write `u32(A) * u32(A)`. In ordinary expressions only the low digits remain, as always.
- Arithmetic on constants without a type is first done exactly and then given a type. `7 << 18` is 1835008, so it is a `u32`. `let x: u16 = 7 << 18` and `let x: u16 = 5 - 7` do not quietly keep the low digits; they are errors saying the value does not fit. Results on the way must also fit in 32 bits (so that the same calculation can be done on the board). If you want wrap-around, write the type: `u16(5) - 7`.

## 16. Several files

```
// file.ku
pub own struct File { slot: u8 }
pub enum Fault { Full, Closed }
pub fn open() -> Result<File, Fault> { ... }
pub fn write(f: &File, c: u8) { size[f.slot] += 1 }
fn helper() { ... }              // no pub, so only in this file

// main.ku
use con
use file

fn main() {
    match file.open() {
        Ok(f) => { file.write(&f, 'x')
                   file.close(f) }
        Err(e) => match e { Full => con.write("full"), Closed => con.write("closed") }
    }
}
```

### Rules

1. **One file is one module.** `use con` reads `con.ku`, and what is in it is always called with the name of the file, as in `con.write`. The `use` lines go together at the top of the file.
2. Only what is marked `pub` can be seen from outside: functions, `const`, `var`, `let`, `struct` and `enum`. The type of a `pub` function cannot mention a type that is not `pub`.
3. All fields of a `pub struct` can be seen. An `own struct` is different: only the file that defines it can make it, take it apart, or see its fields. From outside it is used through the functions of that file.
4. **Files cannot `use` each other in a circle** (`a -> b -> a` is an error). This lets files be compiled one at a time, the used ones first. If it gets in the way, move what both need to a third file.
5. In a `match`, the type of the value tells which `enum` is meant, so `Full` is enough. To make a value, write `file.Fault.Full`.
6. A local variable with the name of a file hides the file while it is in scope. A function or global variable cannot have the name of a file.

## 18. Collections and iterators

### Slices, `[]T`

An address and a length.

```
fn sum(s: []u8) -> u16 {
    var n: u16 = 0
    for x in s { n += u16(x) }
    return n
}

sum(&buf)            // all of an array or list
sum(buf[2..5])       // elements 2 to 4; [..5] [2..] [..] work too
sum(unsafe { p[0..n] })  // from a *u8, the end must be written
sum("abc")           // the 3 characters; the 0 at the end is not counted
```

- `s.len` is the length (`usize`), and `s[i]` an element that can be read and written. An index or an end of a cut is a `usize`, or as it is a `u8`, `i8`, `u16` or `i16`. `s[1..]` cuts it further.
- `for x in s` gives values, `for p in &s` references to read the elements, `for p in &mut s` references to change them. The length is looked at once, at the start. Elements with an owner, or with a `[]mut` in them, are not copied, so for those only the two with `&` are there. In a chain they are `(&s)` and `(&mut s)`.
- Slices cannot be compared with `==`. It would not be clear whether the addresses or the contents are compared, so it is an error that points to `str.eq(a, b)`.
- Tables of strings can be written: `let words: [3][]u8 = ["if", "else", "while"]`.
- **A string in the source, `"abc"`, is a `[]u8`, everywhere.** Behind it lies a 0 that is not counted. Where the OS or assembly wants an address that ends in 0, that is `&"abc"[0] as *u8`.
- As with references, whether what it leads to still exists is checked at compile time by the rules of chapter 26. Whether an index, or either end of a cut, is within the range is checked at run time (chapter 27).

### Lists, `[..N]T`

A container for up to N. It holds a count and room for N elements in place. If N is 255 or less the count is one byte.

```
var stack: [..16]u8             // starts empty

if !stack.push(5) { ... }       // false if full, and nothing changes
match stack.pop() {             // the last one in comes first
    Some(x) => ...
    None => ...                 // empty
}
```

- There are also `stack.clear()`, `stack.len`, `stack[i]`, `for x in stack` and `stack[1..]`. `&stack` and `&mut stack` can be passed as a slice.
- The room is decided at compile time and does not grow.
- **What leads into a list is made from your own variable**: a part `l[a..b]`, the list as a slice, `&l[i]`, and a `for` or a chain over it (chapter 26, rule 3). Somebody else could make the list shorter meanwhile. If it holds only integers, or arrays, tuples and structs of integers, it can be made from anywhere.
- So a list that is in a global variable, in a node or behind a reference, and holds something else, is used one by one. Each time the number is compared with the length that the list has then:

```
var names: [..8][]u8            // global
for i in 0..names.len { con.write(names[i]) }
names[0] = "x"
if let Some(s) = names.pop() { con.write(s) }
```
- Owned types cannot be put in, not by way of a type parameter either: a value whose `push` failed would have nowhere to go. Use `[4]Option<File>` and `replace`.
- A `push` during a `for` does not add turns to that loop.

### Your own iterators

A struct that names a function with `next name` behind its fields can be looped over with `for`, and chains can start from it.

```
pub struct Lexer { src: []u8 } next token
fn token(l: &mut Lexer) -> Option<Token> { ... }    // None ends it

for t in lex.new("let a = 1") { ... }
```

This means the same as a `loop` that calls the function and leaves on `None`. A file can have any number of iterators.

- The function must be in the same file, take exactly one `&mut` of the struct, and return an `Option<...>`. If not, the declaration is an error even when no `for` uses it.
- Only the declaration counts. A function that happens to be called `next` makes no iterator. Everywhere else `next` is an ordinary name.
- The function need not be `pub`. Where the struct can be used, so can `for`.
- The struct cannot have type parameters. For an `own struct`, `next` goes behind `drop`: `own struct Dir { ... } drop close next entry`.
- `None` is the end, and the function is never called again in that loop.
- Looping over an iterator held in a variable moves that variable on. After a `break`, another loop goes on from there. The same holds when `any` or `all` is decided early.
- **An iterator that gives owned values cannot be used in `for` or in a chain.** Write `while let Some(x) = entry(&mut it) { ... }`. Each one is cleaned up at the end of its turn.
- An iterator of an owned type must be put in a variable before it is looped over. Looping over one made on the spot is an error.

Where one function is to be called many times, a function that borrows a closure, as in `each(s, |x| ...)`, does it too.

### Chains

Steps can be joined after an array, a slice, a list, `(a..b)`, or an iterator of your own; and with `follow`, after an `Option`.

```
let n = xs.filter(|x| x > 2).map(|x| u16(x) * 3).sum()
for (i, x) in xs.rev().enumerate() { ... }
if parts.any(|p| p.len == 0) { ... }
for n in first.follow(|x| x.next) { ... }           // along links
if let Some(i) = xs.position(|x| x > 3) { ... }     // the number of the first one
if (&keys).any(|k| k.id == n) { ... }               // the elements are not copied
```

| In the middle | At the end |
|---|---|
| `map` `filter` `enumerate` `zip` `rev` `step_by` (a constant, 1 to 255) `follow` (at the start) | `sum` `count` `fold(first value, \|a, x\| ...)` `any` `all` `find` `position`, or a `for` |

- What is looped over is made once, before the loop, from left to right. In `xs.zip(ys)`, `xs` is first.
- On each turn the steps work from left to right. A value that `filter` drops does not reach the steps after it. The next value is taken only when the turn is over.
- `zip` takes from the left, and if there was one, from the right. It ends when either runs out. If the left runs out first, nothing is taken from the right.
- The whole chain becomes one loop. No storage for values in between and no closure calls remain.
- `rev` and `step_by` go directly after an array, slice, list or range.
- `follow` goes directly after an `Option`. Its closure is given the value and gives the next `Option`; `None` ends it. The next one is asked for only when the turn is over, so if the turn changes the links, the new ones are followed. It cannot be used with owned values.
- `find` gives the first value for which the closure is true, `position` its number, counted from 0 in what comes to it. Both give an `Option`, and stop there.
- The numbers of `enumerate`, `count` and `position` are `usize`.
- `(&xs)` gives references to the elements, like `for p in &xs`: of an array, a list, a slice or `&xs[a..b]`. To change the elements it is `(&mut xs)`. While such a reference is in use, `xs` cannot change (chapter 26); that holds for what `find` or `fold` gives out of it, too, as in `if let Some(k) = (&keys).find(|k| k.id == n) { use(k) }`.
- A chain is not a value and cannot be put in a variable.
- A closure in a chain ends with its value. A `return` can only stand there, in front of it.

## 19. What can be used without use

**Hardly anything will be added**, because each name can collide with one of yours. Names of types may still come, such as `Box`, `Rc` and `Vec`. If you write a function or a type of the same name, yours is used, so a program that has one stays as it is.

| Name | What it does |
|---|---|
| `Option` `Result` | Chapter 6 |
| `Error` | Chapter 23 |
| `print("...")` `format(&mut buf, "...")` | Chapter 24 |
| `replace(&mut place, value)` | Chapter 13 |
| `min(a, b)` `max(a, b)` `abs(x)` | For any integer type. The two types must be the same |
| `panic("...")` | Writes the text and stops there |
| `assert(cond)` | If it does not hold, writes the place, as in `main.ku:12`, and stops |

- Nothing needs to be written after a `panic`. It can end a function that returns a value. Owned values still held are not cleaned up.
- A test that stops under `ku test` has failed, and the text it wrote is shown.

### When the stack runs out

Variables of functions and the way back from calls are on the stack. A program stops with `stack overflow`, like a `panic`, before the stack reaches the variables of the program or memory from `os.memory`, `heap` and `arena`.

- Only functions that can come back to themselves look at the stack, directly, through others, or through a function that is a value. Of each such round one function does, each time it begins. All others are neither slower nor larger.
- What the others need is known when the program is compiled. If there is not that much, it is a mistake then.
- A function in assembly is counted by its `pshs`, `puls`, `leas n,s` and calls. One that moves S in another way has to leave enough room itself. So has one at a fixed address, such as in a ROM.

## 20. `main`, and functions written in assembly

### Arguments and the exit code

```
fn main(args: [][]u8) -> u8 {
    if args.len < 2 { return 1 }
    let name = args[1]                  // a string like any other, without a 0 at its end
    ...
    return 0                            // exit code
}
```

- Leave out `args` and `-> u8` if you do not need them. The exit code of `fn main()` is 0.
- With `-> Result<u8, Error>`, `?` can be used in `main` too (chapter 23).
- `args[0]` is the name of the program. Without an OS, `args.len` is 0. The arguments are there until the program ends, so `main` may store them in a global variable.
- Only the system calls `main`. To call it, or to use it as a value, in a table, in a closure or behind `drop`, is an error, with or without arguments: what the program passed could be gone before the end. Put what is to be run again in a function of its own, and call that from `main`.

### `extern fn`

```
// low.ku
pub unsafe extern safe fn swap(n: u16) -> u16
```
```
; low.s (a file of the same name)
swap:   exg a,b
        rts
```

- Only the declaration goes in the `.ku`; the body goes in the `.s` of the same name. One function runs from `name:` at the start of a line to the next name. Those not used are not included.
- A function must be complete in itself; it cannot call others. Jump targets are `1:` with `1b` and `1f`. A name for one has a dot in it, like `loop.`, or no `:` behind it (`name:` is where the next function begins). It is known in that function only, and can be given only once there.
- There are the instructions of the 6809, and `fcb`, `fdb`, `rmb` and `equ`. A branch is short where that reaches and long where it does not, also when it is written `lbra`. A place in the ROM can be called, as in `jsr $e000`. `bss.` and `end.` are where the variables begin and end, `start.` is where the program begins and `halt.` where it stops.
- **The declaration always has `unsafe` in front**, because nobody checks that the assembly does what it says. `unsafe extern fn f` is an `unsafe fn`: a call needs an `unsafe { }` (chapter 26). `unsafe extern safe fn f` says that no values and no order of calls can break memory; then it is called like any other. `safe` is a word of the language only there, behind `extern`.
- It can be a function pointer. It is never inlined.

## 21. Tuples

A group of values not worth a name, two to four of them. For more, use a `struct`.

```
fn divmod(a: u16, b: u16) -> (u16, u16) { return (a / b, a % b) }

let (q, r) = divmod(1234, 10)     // receive them apart
let (n, _) = divmod(1234, 100)    // _ for what is not needed
var p = (3, true)                 // keep it whole: (i16, bool)
p.0 += 1                          // read and write by number
```

- Underneath it is a struct without names: its size, passing and speed are those of a `struct` with the same values (chapter 9).
- The same sequence of types is the same type. `(u8, u16)` and `(u16, u8)` are different.
- It can be a parameter or a result, be inside a struct or array, and be a type argument, as in `Option<(u8, u16)>`. A nested one is read as `p.0.1`.
- A tuple with an owned value in it is itself owned (chapter 13). Take the values out with `let (a, b) = p`. If they are not taken out, they are cleaned up when it leaves its scope.
- Not there: assignment such as `(a, b) = (b, a)`, taking apart in `match`, receiving nested ones as in `let (a, (b, c))`, and comparing with `==`.

## 23. Returning failure: `?` and `Error`

```
fn load(name: []u8) -> Result<u16, Error> {
    let f = os.open(name, os.READ)? "cannot open the file"
    let got = os.read(&f, &mut buf)?
    let n = str.number(buf[..got])? "this is not a number"
    return Ok(n)
}
fn main(args: [][]u8) -> Result<u8, Error> {
    let n = load(args[1])?
    ...
    return Ok(0)
}
```

`e?` is the value inside if it is `Some` or `Ok`; if it is `None` or `Err`, the function returns at once.

| Value before `?` | Result of the function | `e?` | `e? "text"` |
|---|---|---|---|
| `Option` | `Option` | Returns `None` | Error |
| `Result<_, E>` | A `Result` with the same `E` | Returns it as it is | Only if `E` is `Error`: the text is replaced, the number stays |
| `Result<_, integer or enum without values>` | `Result<_, Error>` | The text is `error`, the number is that value | That text and the number |
| Any other `Result` | `Result<_, Error>` | Error | That text, number 0 |
| `Option` | `Result<_, Error>` | Error (without a text nobody would know anything) | That text, number 0 |

- `Error` is a struct with a text (`e.text`, `[]u8`) and a number (`e.code`, `u16`). It is made with `Error("text")` or `Error("text", number)`; a number not written is 0. The text is always a fixed one from the source and is never put together.
- The number is inside the value, so however many failed results you keep, a later failure does not change them.
- When `main` returns `Err`, the program writes `text (number)` and ends with exit code 1. If the number is 0, only the text.
- Leaving through `?` while holding owned values cleans them up as `return` does (chapter 13). Values already handed over in the same expression but not yet received are cleaned up too.
- It cannot be used in the closures of a chain. In an ordinary closure it returns from the closure.
- Unlike exceptions it needs no extra machinery. `e?` becomes a few instructions that compare and, if it failed, return the value.

An `Error` that can hold a value of any type (as Rust's anyhow does) is not there, because it needs somewhere to put the value and a number for the type. If it is added later, the way `?` is written does not change.

**A `Result` must not get lost.** An expression that stands as a statement and gives a `Result` is an error: `os.write(&f, s)` alone would hide that the disk is full. Look at it with `match`, `if let` or `?`, or write `let _ = os.write(&f, s)` to let it go. An `Option` may be left alone, since `None` need not be a failure.

## 24. Text with values in it

```
print("x = {x}, y = {y}\n")
var buf: [16]u8
let name = format(&mut buf, "conf{n:02}.txt") // []u8, with a 0 after it as well
```

- `print` writes to the screen. `format` writes into the buffer it is given and returns the part it wrote as a slice. No memory is allocated.
- Inside `{ }` is an expression. It can be an integer, a `bool`, a string (`[]u8`), or a reference to one of these. Any other type, a `*u8` too, is an error at compile time.
- For the braces themselves, `{{` and `}}`.
- `print` works out a value when it comes to it, and writes it before the next one. `format` does the same.
- A character is a `u8`, so `{c}` writes its number, as `97`. For the character itself write `{c:c}`.

| Written | Meaning |
|---|---|
| `{x:5}` | At least 5 characters. Numbers to the right, strings to the left. Up to 40 |
| `{x:05}` | Fill the gap with 0 |
| `{x:x}` `{x:04x}` | Hexadecimal in small letters (`2a`) |
| `{x:X}` `{x:04X}` | Hexadecimal in capitals (`2A`) |
| `{c:c}` | The number as one character |

- What does not fit in the buffer is cut off. The last byte is always kept free for a 0, so the result can also be passed as a string that ends in 0. Pass the slice as it is to `os.open`.
- The text is split at compile time, so `print("x = {x}\n")` becomes the same machine code as writing `con.write("x = ")`, `con.putn(x)`, `con.write("\n")` by hand. All the compiler does is split it and choose the function that fits the type; the rest are functions in `con`, `fmt` and `str`.
- In a file that uses them, `con`, `fmt` and `str` are `use`d automatically. `print` and `format` have this meaning only when a `(` follows.

## 25. The edges of integers

The result is defined in every case; there is no arithmetic where "anything may happen". It does not depend on whether the value is visible, on the level of optimization, or on the implementation (the Rust version or the ku version). `w` is the number of bits of the type (of `usize`: of an address of the target); "all bits 1" is the largest value if unsigned and -1 if signed.

| Operation | `u8` `u16` `u32` | `i8` `i16` `i32` |
|---|---|---|
| `+` `-` `*` overflow | The low w bits remain | The same |
| `a / 0` (at run time) | All bits 1 | -1 if `a` is 0 or more, 1 if negative |
| `a % 0` (at run time) | `a` | `a` |
| Fraction of `a / b` | Cut off | Cut off toward 0. The remainder has the sign of `a` |
| Smallest value `/ -1` | | The smallest value (wraps). The remainder is 0 |
| `-a`, `abs(a)` when `a` is the smallest value | | The smallest value (wraps) |
| `a << n` with `n >= w` | 0 | 0 |
| `a >> n` with `n >= w` | 0 | -1 if negative, otherwise 0 |
| `a >> n` | 0 comes in from the top | The sign comes in |

These are errors at compile time:

- Dividing by a 0 written as a number (`a / 0`, `a % 0`, `a /= 0`).
- **A shift count that is not `u8`.** The count is one byte because of the 6809's instructions. Quietly taking the low byte of a `u16` count would make `a << 256` into `a`, so if you want to narrow it, write `a << u8(n)`. There are no negative counts.
- A count written as a number outside 0 to 31 (`a << 32`, `a << -1`).
- A literal, or a result of arithmetic on constants without a type, that does not fit the type (chapters 4 and 15).

Converting to a narrower type keeps the low digits. Converting to a wider one fills the top with the sign if the original type is signed, and with 0 otherwise.

Division by 0 is not stopped at run time because every division would be slower by one comparison. If you want to check, write `assert(b != 0)`.

## 26. What keeps memory right, and `unsafe`

A slice, or a reference such as `&x`, is only a window onto memory somewhere else. If the window is used after that memory is gone, or after something of another shape was put there, the program reads or writes what it should not. ku finds this at compile time. Nothing is added at run time, so speed and size do not change. Below, a *view* is a `[]T`, `[]mut T`, `&T` or `&mut T`, and every value that has one in it. All of them follow the same rules.

### The rules

**Whoever keeps to these eight rules does not break memory, as long as no `unsafe { }` does it.** When the stack runs out, the program stops before anything is written over (chapter 19). For these rules the compiler looks at one function at a time, and of what that calls at the type only. So a change inside of a function never breaks a rule in another one.

1. **While a variable is being viewed, it is not changed.** While it is viewed with `&mut`, it is not even read. And a view does not outlive the original.

```
let x = format(&mut buf, "one")
let y = format(&mut buf, "two") // buf changes here
con.write(x)                    // error: x is still used
```

"While" runs from the making of the view to its last use, not to the end of the variable's scope. A view that is handed to a function counts as used until it returns. The variables are those of the function, its parameters too; for global variables and nodes there is rule 4.

2. **What a call does is told by its type.** What is handed over with `&` is only read, however deep. What is handed over with `&mut` counts as changed, all of it. An owned value that is handed over is gone (chapter 13).

```
read(&mut f)                    // f counts as changed
close(f)                        // and now it is gone: using f is an error
```

3. **What leads into an enum or a list is made from your own variable.** That goes for `ref n` in a pattern (chapter 6), and for `&l[i]`, `l[a..b]` and a `for` over a list (chapter 18). Where there are only integers in it, it can be made from anywhere.

```
if let N(ref mut n) = e { n.* += 1 }     // right: e is a variable of this function
if let N(ref mut n) = q.* { n.* += 1 }   // error: q is a parameter, &mut E
let s = names[..]                        // error: names is global, a [..8][]u8
```

4. **What is in a global variable or in a node may change while it is viewed.** Reading and writing are right then, but the next look can find another value. What an interrupt changes is an `atomic var` (chapter 29). A node never becomes another variant, so a `ref` into it can always be made (chapter 28).

```
if let Two(ref mut a, _) = e { a.* = fold(a.*) }    // right, whatever fold does to other nodes
```

5. **The result of a function views what its `from` says. Only views of global variables, nodes and strings are stored**: in a global variable, in a node, or in what a parameter leads to. So a view that came as a parameter is not stored there, because the receiver does not know how long it will last. What `main` receives counts as a string (chapter 20).

```
fn pick(a: []u8, b: []u8) -> []u8 from a { return a[1..] }
fn keep(h: &mut H, s: []u8) { h.s = s }                     // error
```

6. **The variables from outside that a closure uses are lent as long as the closure is there.** It counts as called any number of times (chapter 14).

```
each("abc", |c| { n += u16(c) })         // right; each(&n, |c| ...) would lend n twice
```

7. **What can change is not copied, it moves, or it is lent until its last use.** That is a `[]mut T`, a `&mut T`, and every value with one in it.

```
let t = s                       // moves: s cannot be used any more
fill(t)                         // to a parameter that is a []mut T: only lent
let head = &mut t[..4]          // a part is lent too, until the last use of head
let q = &mut p.*                // what a &mut T leads to, likewise
w.out = &mut w.out[1..]         // goes on by one
let old = replace(&mut w.out, more)     // out of a field, an element, a global variable, a node
```

8. **A node never goes. Where its memory was given back, a new node of the same kind may come** (chapter 28). An old `Shared` then shows the values of the new one, but it never leads anywhere else.

### What is told besides

Two more things are mistakes. They do not break memory, but the value that is read is hardly ever the one that was meant. The compiler tells them where it sees them. To see them it does look at what is done by the functions that are called.

- **A global variable changes while it is viewed**, here or in a function that is called, with all that it calls itself. While the view is a `&mut T` or a `[]mut T`, reading it counts as well.
- **A `Shared` is used after the mark that it was got under has gone** (chapter 28).

```
var g: [4]u8
fn set(b: []u8) { g[0] = b[1] }
set(&g)                         // error: set changes g, which b views
```

This does not hold for what is reached by way of a node, or by a view that was taken out of a global variable: any number of `Shared` lead to one node, and two global variables can view the same place. There you can rely on rule 4 only.

### The details

- **What was viewed with `&` is only read.** `&x` makes a `&T`, `a[..]` and `&a` a `[]T`; `&mut x` a `&mut T`, `&mut a[..]` and `&mut a` a `[]mut T`; that holds for a part of a `[]mut T` as well. From strings, `let` variables and what is behind a `&T` or in a `[]T` only the ones to read can be made, and a `[]mut` or a `&mut T` found there is only read. A `[]mut T` can be passed or kept as a `[]T`, a `&mut T` as a `&T`, and `Some(s)` or a tuple with `s` in it is made as the place it goes to wants it. What is there already stays what it is: a variable with an `Option<[]T>` is never an `Option<[]mut T>`, nor the other way round. What can be written through can be written through a part of it as well, right where the part is taken: `s[1..][0] = 1`, `for p in &mut s[1..] { p.* = 0 }`.
- An array or a list that a function gives back is put in a variable before a part of it is taken (`f()[..]` is an error).
- When a `[]mut T` or a `&mut T` is assigned, returned or put into something, the variable it was in cannot be used any more, until it gets a new value. That is as with owned values (chapter 13, rules 1, 2 and 4 to 7), but nothing is cleaned up.
- A closure cannot put a view into a variable from outside of it: from there nobody sees when it is called. One of a string or a global variable can be kept there. The same holds for what a parameter of the closure leads to.
- **What cleans up an owned value uses what is in it once more**: at the end of the block, at `return`, `break` and `continue`, and when the value is overwritten. So what an owned value looks at stays and is not changed until then, unless the value was given away or taken apart before.
- Different fields of a struct are treated as different places. Elements of an array are not told apart.
- In one call, what is handed over with `&mut` is not handed over a second time.
- A `[]mut T` or a `&mut T` is lent where a parameter is one of these or their `[]T` and `&T`, and where a part of it is taken, `s[a..b]` or `&mut s[a..b]`. Until the last use of that, or of what the function gives back out of it, `s` is not used. As a `[]T` (`let k: []u8 = s`) it is only looked at: then `s` can still be read, but not written through. A value that has one in it is lent with `&` or `&mut`; passed without, it moves.
- It cannot be taken straight out of a field, an element, a global variable, a node or from behind a reference or a pointer. There it is used where it is (`w.out[0] = 1`, `w.at.* = 1`), lent (`put(w.out)`, `&mut w.out[..]`), named with `ref` in a pattern where that is allowed (chapter 6), or taken out with `replace`. A struct or a tuple is taken apart as a whole: `let W(out, n) = w`.
- What is lent with `&mut` is the thing itself. What a `[]T` or a `&T` in it views does not change by that, so other views of it stay usable: after `set(&mut s)`, a view of what `s.v` leads to is still good if `v` is a `[]u8`, but not if it is a `[]mut u8`.

### `from`: which parameter the result views

If a function returns a view and two or more parameters could be its source, write which one after the result.

```
fn temp(word: []u8, to: []mut u8) -> []u8 from to { return format(to, "{word}") }
```

| Written | Meaning |
|---|---|
| `from to` | It views `to`. The caller cannot change `to` until it has finished with the result; `word` may change |
| `from (a, b)` | It views one of them |
| `from static` | It views no parameter: a global variable or a fixed string |

With one candidate or none, it need not be written. The body is checked against what is written. Callers look only at the declaration, so after a change to one function, only that function and the way it is called need checking again.

`Error` contains a slice, so functions that return `Result<_, Error>` are covered as well. If the text is always a fixed string, write `from static`.

### `unsafe`

What nobody can check stands in an `unsafe { }`. It is a block like any other (chapter 7), and `unsafe { value }` is a value:

```
let status = unsafe { (0xFFD0 as *u8).* }
unsafe {
    let p = at as *u16
    p.* = 1
}
```

These need one:

- To reach what a `*T` leads to: `p.*`, `p.x`, `p[i]`, `p.push(x)`, and also `&p.*`, `&p[i]` and a part `p[a..b]`, since nobody could tell later where the view came from.
- To name an `unsafe fn` (below): to call it, or to use it as a value.
- To make a function out of a number: `0xF800 as fn()`.

Everything else is without: to make a `*T` (`at as *T`, `&x as *T`), to keep it, to compare it, and to add a number to it. Nobody follows a `*T`: to return or to store one that leads to a local variable is no error, and it is up to whoever uses it in an `unsafe { }` that something is still there.

**An `unsafe { }` switches no check off.** The rules of this chapter, those of `ref` (chapter 6) and the range checks (chapter 27) hold in it as anywhere. Where one of them stands in the way of something that is right all the same, go by a pointer. A view that was made from one, `&p.*` or `p[0..n]`, counts as a view of a global variable: it can be returned and stored, and that it lasts and that nobody else changes it is up to whoever wrote the `unsafe`. To read or write without a range check, take `let p = &a[0] as *u8`, and then `p[i]`.

- What is written in it is a promise: whatever is done with the function around it from outside, memory stays right. Where that depends on what the function is given, the function is an `unsafe fn`.
- `grep unsafe` shows all that has to be looked over.
- An `unsafe { }` with nothing in it that needs one is an error. `unsafe` at the top of a file is an error, too.
- A pointer made with `as` has to be an address where the type can lie when it is used. On the 6809 that is every address; on other machines not (chapter 3).

A string that ends in 0 comes from the OS or from assembly. `str.from` makes it a slice. It reads up to the next 0, wherever that is, so it is an `unsafe fn`. The arguments of `main` are slices from the start.

### `unsafe fn`

A function that breaks memory when it is given the wrong values is marked, so that nobody calls it by accident.

```
// at is an address that nobody else uses.
pub unsafe fn poke(at: usize, n: u8) { unsafe { (at as *u8).* = n } }

unsafe { poke(0x0400, 7) }
```

1. **To name an `unsafe fn` needs an `unsafe { }`**: to call it, as a value, in a table, in a closure. Behind `drop` it cannot stand.
2. **In its body the `unsafe { }` is written as well.** The mark in front of `fn` is for those who call it.
3. A function that gives nodes memory of your own (chapter 28) is named with `unsafe` in front, `new unsafe room.take`. Which memory a node gets is said there, and nobody checks that no other one has it.

The mark goes in front of `fn`, behind `pub`; a function in assembly always has one (chapter 20). A function pointer made from such a function has the same type as any other. **A function that takes a pointer and gives back a view needs the mark:** it can be given the address of any variable, and nobody knows how much is behind it. A function that gives back memory of your own, for it to be used for something else, needs the mark too (chapter 28). The library marks what needs it (`LIBRARY.md`, 18 and 20).

**Do not put values of owned types in raw memory such as an arena.** (The nodes of chapter 28 cannot hold any.) Only variables and the values inside them are cleaned up, so values in memory that an arena takes back are not. Also, `p.* = v` overwrites, so it first cleans up what was there before; in memory where nothing has been put yet, that would clean up a garbage value.

## 27. Range checks

If an index into an array, slice, list or string, or either end of a cut `[a..b]`, is out of range, the program always stops.

```
index out of range at $0146
```

The address is that of the call at the place that failed. Compare it with the output of `ku list` to see which function it is and where. The exit code is 255, the same as for `panic`.

1. The checks are made at every level of optimization. `-O2` does not remove them.
2. Where the compiler can tell that it is within the range, there is no check. It can tell only by the variables of the function that were not lent and that no closure uses, and by the lengths of the slices in them. A number or a length in a global variable, in a node or behind a reference is read again each time.
3. An `unsafe { }` has the same checks. Only what is reached through a `*T` is not checked (chapter 26).
4. What is known at compile time to be out of range (`a[8]`, `a[..9]`, `a[5..3]`) is an error before anything runs.

`s[i]` needs `i < s.len`; `s[a..b]` needs `a <= b` and `b <= s.len`. A negative index of type `i8` or `i16` counts as outside. For a list, the comparison is with the number of elements in it now, not with how many it can hold. In an empty slice `&s[0]` is outside too, so make sure the length is not 0 before giving the address to the OS. Numbers in an array that have not been set are not noticed (chapter 5).

### Turning the checks off

Compiling with `ku -R` (`--no-range-checks` in the Rust version) removes the checks from all files. It is separate from the levels and applies only when written. In a program made this way, anything may happen on a read or write out of range. Mistakes that can be seen at compile time are still errors.

## 28. Nodes: `new` and `Shared`

Trees and lists, whose parts lead to one another and of which each takes only the memory it needs, can be written without `unsafe { }`. The parts are called nodes here. Their memory comes from an arena (`LIBRARY.md`, 18), and it can be used again.

```
use arena
var trees: arena.Arena
enum Ex {
    line: u16                   // all of them have this
    Num(u16)
    Name(Shared<Var>)
    Bin(u8, Shared<Ex>, Shared<Ex>)
} new trees
struct Var { value: u16, uses: u8, next: Option<Shared<Var>> } new trees

fn value(e: Shared<Ex>) -> u16 {
    match e {
        Num(n) => return n
        Name(v) => {
            v.uses += 1
            return v.value
        }
        Bin(_, a, b) => return value(a) + value(b)
    }
}
fn sum(line: u16, a: u16, v: Shared<Var>) -> Shared<Ex> {
    return new Bin(line, '+', new Num(line, a), new Name(line, v))
}
fn main() {
    arena.start(&mut trees, 1000)
    ...
}
```

### Rules

1. **A `struct` or `enum` whose definition ends in `new` and the name of an arena is made of nodes.** The arena is a global variable of the type `arena.Arena`, also one of another file (`new room.trees`), and all nodes of the type lie in it. Such a type can be neither `own` nor have type parameters, and holds nothing that has an owner (chapter 13), because the nodes are not cleaned up one by one.
2. **A node is only reached by a `Shared`.** `Shared<T>` always leads to a node; one that may be missing is an `Option<Shared<T>>`, which is as large as a pointer. The type itself cannot be written for a variable, a parameter, a field or an element, nor behind `*` or in `sizeof`. A `Shared` is copied like a number, and any number of them may lead to one node.
3. **`new Variant(values)` and `new Struct(values)` make a node.** First all the values are worked out, from left to right. Then the memory is asked for, and then all of them are put there. Nothing else is done in between. So they may be read out of a node whose place is used for the new one: after `t = new T(t.b, t.a)` the two have changed places. Each variant takes only what it needs, not as much as the largest. What stands behind is asked of the `Shared`: `new Num(1, 3).line`.
4. Fields written in front of the variants are in all of them. They come first in `new`, are read and written by name (`e.line = 2`) without asking which variant it is, and do not appear in patterns. Only an `enum` made of nodes can have them.
5. What is in a variant is reached with `match`, `if let`, `while let` and `let ... else`, as in chapter 6. A plain name gets a copy; `ref n` and `ref mut n` give a reference to the value in the node (`Bin(_, ref mut a, _) => a.* = fold(a.*)`), by whatever `Shared` it is reached. Fields of a struct are read and written by name.
6. A `Shared` comes from `new` and from nowhere else. It is not calculated with, put in order, indexed or converted with `as`, and what it leads to is not replaced as a whole. So **a node stays the variant it was made as**, and to change a tree is to put another `Shared` in it. `a == b` tells whether both lead to the same node.
7. What is in a node is used like what is in a global variable (chapter 26, rules 3 to 5): it may change while it is viewed, and an `enum` or a list in it is only looked into for its integers, else by taking a copy and putting the changed value back (`if let Some(a) = c.args { c.args = Some(fold(a)) }`). A `[]mut T` in a node is used where it is, `f.events[i] = e`, lent, `&mut f.events[..]`, or taken out with `replace`. That does not depend on how the `Shared` was reached: behind a `&T`, too, what a `Shared` leads to can be changed.
8. Nodes stay when the function ends. So the address of a local variable, or a slice of it, is not put into one, and neither is a slice or a reference received as a parameter (chapter 26, rule 5).
9. `new` is a word of the language only there: in front of a name in an expression, and behind a definition. Elsewhere it can be used as a name. `Shared` is the name of a type that is there from the start, like `Option`: a type of the program with this name comes first.

### Using memory again

```
let m = arena.mark(&mut trees)
let a = new Num(1, 3)
arena.back(m)               // or the end of the block that m is in
let b = new Num(1, 5)       // may be put where a is
```

A mark is an owned value (chapter 13). **When it goes, the places of all nodes that the arena has given since are free for new nodes, each for one of the same kind.** The kind is the type, and in an `enum` the variant too: a place for a `Num` is for a `Num` again, never for a `Bin`.

- A `Shared` that is still there leads to what is in its place: first to the old values, later perhaps to those of a new node. Everything in them is of the right type, so nothing breaks, but it is another node. Two that were different can be equal, and a walk along old nodes may go round in a circle and not end.
- Marks can go in any order, be kept in any variable, and be left out. `arena.stay(m)` gives nothing back.
- Integers and texts that the arena gives (`arena.bytes`, `arena.text`) are given back by the same mark. They share their memory with each other, and never with nodes.
- While no mark is held, nodes of all kinds lie one behind the other. While one is, each kind gets places for four nodes at a time, or for one of 32 bytes or more, and **keeps them**. So the program can stop with "out of memory in the arena" although there are free places of other kinds. `arena.left` says what no kind has yet.
- `unsafe { arena.anew(&mut trees, low, high) }` gives back everything that was made since `arena.low(&trees)` and `arena.high(&trees)` were these two numbers, for nodes of whatever kind, and ends all marks of this arena. Who takes the two right after `arena.start` gives back all. The promise is that nobody uses any of it any more.
- A table of nodes is a list or an array, in a global variable or in a node: `var row: [..50]Shared<Ex>`.

### What the compiler finds

To use a `Shared` that was got while a mark was held after the mark has gone is nearly always a mistake. The compiler tells it where it can be seen within one function:

```
let m = arena.mark(&mut trees)
let a = new Num(1, 3)
arena.back(m)
con.putn(a.line)            // 'm' gives back what 'a' leads to, but that is used later
```

- "Got" is what `new`, a function or a node gave. That may be an older `Shared`, which would still be good; the compiler does not know that. Take such a one before the mark is made, or get it again when the mark went. A copy of a variable is as old as the variable, and a reference into a node (`ref n`, `&a.line`) as old as the `Shared` it was made from.
- It is enough that the node leads to one from that arena by the types of its fields: `b.of.v` would look there. Only a node that this function has just made counts by itself alone, until it gets a `Shared` from the time of the mark.
- It makes no difference how the mark goes: at the end of its block, by `return`, `break` or `continue`, when its variable gets a new value, or when a function gets it that gives back.
- What was put into a global variable, a struct, an array or an older node is not followed. In a function with more than eight marks only the first eight are. What gets by is a wrong value, never broken memory.

### Memory of your own

Nodes can also lie in memory that no arena gives, for example with something behind each of them whose length differs. Then the type ends in `new unsafe` and the name of a function in place of an arena. The function takes how many bytes are needed and is a `fn(usize) -> *u8`.

```
struct Ins { op: u8, next: Option<Shared<Ins>> } new unsafe room.take
```

- The `unsafe` is a promise: what the function gives is memory that nobody else has, at an address where any type can lie, whatever the number of bytes. When it gives the same memory again, for nodes of whatever kind, nobody uses the old ones any more.
- So what gives the memory back is an `unsafe fn`. An `own struct Mark { ... } drop back from unsafe take` is a mark for such memory: when it goes, what `take` has given since is given back, and the compiler looks for mistakes as above.
- For as long as the promise is kept, all rules hold for these nodes too. Both sorts can be in one program; which one a node is, its type says.

## 29. Interrupts: `interrupt fn` and `atomic`

On a machine without a system, a function of the program can take the interrupts. An interrupt comes at any time, so if it uses a global variable that the program is writing, it finds a value that is half new. With a slice or an enum that alone breaks memory. Two words keep this from happening.

```
use con
const TIMER = 0xFFDD as *u8
struct Ring { buf: [16]u8, put: u8, got: u8 }

interrupt fn add(r: &mut Ring, c: u8) {     // an interrupt may call it
    if r.put - r.got < 16 {
        r.buf[r.put & 15] = c
        r.put += 1
    }
}
fn take(r: &mut Ring) -> Option<u8> {       // any other function
    if r.put == r.got { return None }
    let c = r.buf[r.got & 15]
    r.got += 1
    return Some(c)
}

atomic var keys: Ring                       // shared with interrupts
atomic var ticks: u32

interrupt fn irq() {                        // runs when one comes
    unsafe { TIMER.* = 0x82 }
    ticks += 1
    add(&mut keys, 'a' + (u8(ticks) & 15))
}

fn main() {
    unsafe { TIMER.* = 2 }                  // lets the device send them
    var left = 20
    while left > 0 {
        if let Some(c) = atomic { take(&mut keys) } {
            con.putc(c)
            left -= 1
        }
    }
    let n = atomic { ticks }
    print(" {n}\n")
}
```

### Rules

Chapter 26 gets no new rule. Of rule 4 (what is in a global variable may change while it is viewed), what an interrupt changes is written like this.

1. **`interrupt fn irq()` and `interrupt fn firq()` run when that interrupt comes.** They take nothing and give nothing. As with `main`, nothing in the program uses them. There is one of each in a program, in any file; with several devices, it calls a function in the file of each. While one runs, no other interrupt comes. All of it is like the inside of an `atomic { }`.
2. **During an `atomic { }` no interrupt comes.** It is a block like others (chapter 7), and however it is left, by `return`, `?` or `break`, things are as before then. One may stand in another. With one value only, it may be part of an expression.
3. **A global variable that is shared with interrupts is an `atomic var`, and is used in `atomic { }` only.**
4. **A view of it does not last longer than the `atomic { }`.** It is neither returned nor stored. Lending it to a function is right. For a `ref` into it, it is a global variable like others (rule 3).
5. **An `atomic var` holds nothing that looks somewhere else**: no slice, reference, `Shared` or function, because what it looks at is not `atomic`. It may hold a `*T`, which takes `unsafe { }` to follow. It cannot be the arena of nodes.
6. **An `interrupt fn` uses only each `atomic var`, `let` and `const`, and calls only each other `interrupt fn`.** It uses no other `var`, no `new`, no `print` or `format`, and calls no function that it has as a value (`fn(..)`). It may call a parameter of type `&fn(..)`. What `drop` and `next` name has to be one too.
7. The program itself calls an `interrupt fn` like any other function.

```
atomic var n: u16
fn now() -> u16 { return n }                // error: write atomic { n }
fn all() -> []u8 { atomic { return keys.buf[..] } }     // error: used behind the atomic { }
interrupt fn up() { count += 1 }            // error: count is any other var
```

`interrupt` stands right before `fn` (`pub interrupt fn`, `unsafe interrupt fn`, `unsafe extern safe interrupt fn`). `interrupt` and `atomic` are words of the language in these places only.

- Interrupts come from the start of `main` on, when all variables have their first values. None comes before the device is told to send them. None comes after the end of `main` or after a `panic`.
- In a program without a function for interrupts, `atomic { }` does nothing. So a library for both can have it.
- Under a system, the system takes the interrupts. There, `interrupt fn irq()` is an error.

### What is left to the writer

- While an `atomic { }` works for long, interrupts are late. One that waits for what an interrupt changes never ends. Wait outside, as with `while atomic { n } == 0 {}`.
- It is no error to use the registers of a device (a `*T`, in `unsafe { }`) from both sides. Where the order matters, put the side of the program into `atomic { }`.
- A function for interrupts uses the stack below whatever function is running. Room for it is always left (chapter 19).
