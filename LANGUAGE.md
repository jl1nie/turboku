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

fn find(p: *u8, n: usize, key: u8) -> Option<usize> {
    for i in 0..n {
        if p[i] == key { return Some(i) }
    }
    return None
}

enum Shape {
    Dot
    Circle(u8)
    Rect(u8, u8)
}

fn area(s: *Shape) -> u16 {
    match s {
        Dot => return 0
        Circle(r) => return u16(r) * u16(r) * 3
        Rect(w, h) => return u16(w) * u16(h)
    }
}
```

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
| `Shared<T>` | Copied like a number. It counts nothing and frees nothing, and what it leads to can be changed (chapter 28) | `Rc<T>` counts and frees, is copied with `clone`, and is only for reading |
| `a == b` with two of them | Whether both lead to the same node | What they hold |
| `replace(&mut a[i], f())` | `f` first, then the place (chapter 7) | The place first |
| A value given away on one side of an `if` | On the other side it is cleaned up behind the `if` (chapter 13, rule 6) | At the end of its scope |
| `while pair().1 > 0 { ... }`, and `if` likewise | What is left of `pair()` is cleaned up behind the `{ }` (chapter 13, rule 10) | Before the `{ }` |
| `let (a, _) = t` with owners in it | What is behind `_` is cleaned up there (chapter 13, rule 5) | It stays in `t` until the end of its scope |

These have another way of writing. Whoever writes them as in Rust gets a message:

| Here | In Rust |
|---|---|
| `var x = 1`, also `let mut x = 1` | `let mut x = 1` |
| `P(1, 2)`, `Shape.Circle(3)` | `P { x: 1, y: 2 }`, `Shape::Circle(3)` |
| `[]u8`, `[]mut u8`, `[4]u8` | `&[u8]`, `&mut [u8]`, `[u8; 4]` |
| `*T`, `p.*` | `*mut T`, `*p` |
| `own struct File { ... } drop close` | `impl Drop for File` |
| `&T` only for parameters; `from` in place of lifetimes (chapter 26) | `&'a T` everywhere |
| `unsafe` for a whole file (chapter 26) | `unsafe { }` |
| No statements in the middle of an expression (chapter 7) | A block can stand anywhere |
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
| `*T` | A pointer. It always points at something; there is no `null` |
| `Option<*T>` | A pointer that may be missing (chapter 6) |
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
- A variable of type `*T`, or a struct or array that contains one, cannot be declared without a value. Global variables and arrays of `Option<*T>` start as `None`. `0 as *T` is an error.
- `as` converts between pointers and `usize`, and no other integer. It does not turn `Option<*T>` into `*T`: look inside with `if let` or `match`.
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
- `x = expr`, `+= -= *= /= %= &= |= ^= <<= >>=`. `p += 1` moves on by one element
- `if cond { } else if cond { } else { }`, `while cond { }`, `loop { }`, `break`, `continue`, `return expr`. `if`, `match`, `loop` and a block `{ }` can also be values (chapter 7)
- `for i in a..b { }` stops before b. So b may be one more than the type holds: `0..256` goes over every `u8` and `-128..128` over every `i8`, also with `.rev()`. `for v in array { }` gives the values of the elements, `for p in &array { }` pointers to read them, `for p in &mut array { }` pointers to change them. Slices, lists, and structs that name a `next` can be looped over too (chapter 18)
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
- Arrays, and structs that contain arrays, are filled element by element, so they are not checked. In them, slices, enums and `bool`s start as in a global variable: an empty slice, the first variant (`None` for an `Option`), `false`. Numbers are not set; what they are is undefined. Where the first variant holds a pointer, a `Shared` or a function, there is no such start, and leaving out the first value is an error, for a global variable too. Arrays of owned values are checked.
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
- `== None` works. An `Option` of a pointer is the same size as the pointer itself (its representation is in chapter 6 of `ABI-6809.md`).

### Using a value where it is: `ref n` and `ref mut n`

A name in a pattern gets a copy, or the value itself where that is not copied (an owned value, chapter 13; a `[]mut`, chapter 26). With `ref` in front it stands for the value inside the enum itself.

```
var is = next()                      // a variable of this function
match is {
    Num(ref mut n) => n += 1         // changes the enum
    Text(ref line, _) => show(&line) // reads it without a copy
    _ => {}
}
if let Some(ref f) = disk { con.write(name(&f)) }   // the file stays in `disk`
```

- `ref n` is for reading, `ref mut n` for changing, as with the parameters `&T` and `&mut T` (chapter 13). It works in `match`, `if let`, `while let` and `let ... else`. `Num(mut n)` without `ref` changes only the copy (chapter 5).
- `&n` in a pattern is an error. In Rust it means the opposite: a copy of what a pointer leads to.
- `ref` has this meaning only in a pattern, in front of a name. Elsewhere it is an ordinary name.
- Such a name cannot be kept, returned or given away. It can be lent on with `f(&n)` or `f(&mut n)`.
- **Until its last use, the enum around it may not change** (chapter 26), so it never turns into another variant under the name. Two names of one pattern are two places, and both may be written.
- **`ref` is for an enum in your own variable and for what is in a node (chapter 28). Elsewhere take a copy and put the changed value back**, because somebody could make another variant of it there unseen:

```
if let Num(n) = pool[e].is { pool[e].is = Num(n + 1) }
for p in &mut pool { if let Num(n) = p.is { p.is = Num(n + 1) } }
```

- An owned value stays where it is. Another name of the same pattern cannot take an owned value out.
- What is matched has to have a place: a variable, a field, an element. The result of a function has none.
- `ref mut n` needs something that can change, not a `let` variable or something lent with `&`.

Notes:

- "Your own variable" includes its fields and elements; in a closure it is one of the closure. A global variable, a parameter, a slice, what a pointer leads to (the `p` of `for p in &x` too) and an enum in a field of a node are "elsewhere".
- An enum that has nothing but integers in all its variants can be named into wherever it is, as no memory breaks whatever it becomes. A file in a global variable (`disk` above) is one. Structs and arrays of integers count too; a `bool`, a slice, a pointer or another enum is not an integer.
- An owned value, and one with a `[]mut` in it, is not copied. Take it out with `replace` and put it back: `if let Text(s, n) = replace(&mut t.is, No) { t.is = Text(s, n + 1) }`.

What an arm works out may itself change the enum: that is an error too. Take the value by name first and store the result afterwards.

## 7. Expressions

Precedence, strongest first: `f(x) a[i] s.f p.* e?` → `- ~ ! &` → `as` → `* / %` → `+ -` → `<< >>` → `&` → `^` → `|` → `== != < <= > >=` → `&&` → `||`

Comparison is weaker than `&` and `|`, so unlike in C, `x & 2 == 0` means what it says. Comparisons cannot be chained. What stands in front of a value comes before `as`: `-n as u16` is `(-n) as u16`.

`<`, `<=`, `>` and `>=` are for integers and for addresses (`*T`). A `bool`, an enum, a `Shared` and a function are only equal or not.

What compares where two things are, and looks as if it compared what they hold, is an error:

- `==` and `!=` between two `*u8`, and so between two strings, in an `Option` as well (`a == None` is right). `str.eq(a, b)` looks at the characters.
- `&a == &b`. Leave out the `&`.

To compare the addresses, write `as usize` behind both. Two `Shared` are equal when they lead to the same node (chapter 28).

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

## 9. Lending in parameters

Writing `&T` (read only) or `&mut T` (to change it) in place of `*T` makes a reference that cannot be kept (chapter 13). The speed is the same. The caller writes the same mark: `f(&x)` lends `x` to be read, `f(&mut x)` to be changed.

## 13. Owned types (affine types)

Things that must be "closed exactly once", such as files, are left to the compiler. The type names the function that closes it, and **a value that is still held when it leaves its scope is cleaned up by that function automatically**. Using a value after giving it away is an error at compile time.

```
own struct File { id: u8, pos: u16 } drop close

fn size(f: &File) -> u16 { ... }        // borrows to read; the caller keeps it
fn read(f: &mut File) -> u8 { ... }     // borrows, and changes it
fn close(f: File) { let File(id, _) = f ... }   // takes it; it ends here

fn first(name: *u8) -> Result<u8, u8> {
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
3. A parameter that borrows is written `&T` to read and `&mut T` to change. These can be written **only for parameters**. **The caller writes the same mark**, so that a line shows what may change in it: `size(&f)` for a `&T`, `read(&mut f)` for a `&mut T`. The other one of the two is an error. A `let` variable cannot be lent with `&mut`. Inside, `f` stands for the thing itself: with `&mut`, `f.pos += 1` changes the caller's value; with `&` it is an error. Lending it again follows the same rule: `read(&mut f)`, and what was borrowed with `&` cannot be lent with `&mut`. In the same way an array or a part of one is passed with `&mut` where the parameter is a `[]mut T`: `fill(&mut buf)`, `fill(&mut buf[..4])`. What is a `[]mut T` already is passed as it is, `fill(s)`. Where it is a `*T`, both marks are right. It cannot be kept, returned or given away. This works for types that are not owned, too. An array of owned values can only be lent as a whole or by element: `x[..]` is an error.
4. A value cannot be taken straight out of a field, an array element, a global variable, or through a pointer. Swap it with **`replace(&mut place, new value)`** and receive the old value.
5. A struct is taken apart with `let File(id, _) = f`. When `match` names a value, the value moves to that name. With `Some(_)` it does not move. Where a value is taken apart and an owned part of it is only `_`, that part is cleaned up right there. `let _ = open(name)` cleans up what the call gives at once. For a variable with an owner `let _ = f` is an error, as Rust would leave `f` as it is there; write `close(f)`.
6. A variable given away on only one side of a branch cannot be used after the branches meet. On the other side it is cleaned up where they meet, that is, at the end of the `if` or the `match`; if there are several, the one that was made first goes first. A variable from outside a loop can be given away inside it only if that turn leaves the loop or gives the variable a new value.
7. **A variable that is given away in an expression is used nowhere else in it**, and gets no new value there, also not in a closure that stands in it: `g(f, read(&f))`, `see(&f, close(f))` and `g(f, (0..n).any(|i| { f = open(i); true }))` are errors. Use two lines. Of the ways of an `if` or a `match` only one is taken, and what is looked at to choose it is done with before: `g(if size(&f) > 1 { eat(f) } else { 0 })` is right. So is `f = next(f)`, as the place is no part of what stands on the right.
8. An `own struct` must name the function that cleans it up with `drop name`. That function must be in the same file and take exactly one value of the type. Its result is thrown away (it cannot return an owned value). The type cannot have type parameters.
9. **A value still held when its variable goes out of scope is cleaned up by that function.** It does not matter whether the scope is left by the end of the block, `return`, `?`, `let ... else`, `break` or `continue`. The order is the reverse of the order of creation. When one value contains several, they go in the order of the fields or elements. In `if let Some(f) = open(n) && small(&f) { A } else { B }` the scope of `f` is the conditions after it and `A`: if `small` is false, `f` is closed before `B`. If several `let` have taken something by then, it goes in the reverse order here as well, and in a `while` before the loop is left. If the value was in a variable, that variable cannot be used in `B`, as it may have been given away (rule 6). The same holds for a parameter taken by value: give a file to `fn f(x: File) {}` and it is closed there.
10. A value that is overwritten, and a result that nobody receives, are cleaned up too. When overwriting, the new value is worked out first and then the old one is cleaned up. The value of a `return` is also worked out before the cleaning. When only a part is taken of a value that has no name, as in `pair().1` or `(open(n), 1).1`, the rest is cleaned up at the end of the statement; where that is in a way of an `if` or a `match`, or behind `&&` or `||`, at the end of that. An `if` and a `match` are one statement with all that is in their `{ }`, so what is left of their condition goes behind that. In a `while` it goes at the end of each turn.
11. The same holds when an expression is left halfway. If `take(f, g()?)` returns at the `?`, `f` has not been given away yet and is cleaned up. Here too the one that was made last goes first.
12. The cleaning function itself must end its value by taking it apart (`let File(id, _) = f`). Leaving it whole would call the function again, so it is an error.
13. `os.exit` and `panic` do not clean up. Values in global variables are not cleaned up at the end of the program. In both cases the OS closes the files.

### What gets past the checks

- If a global variable without an enum in it is lent with `&` and a function called meanwhile changes it, the borrower sees the new value. Memory is not damaged. With an enum it is an error (chapter 26).
- What is behind a `*T` is not checked, and neither is a pointer made from a number, as in `0x1234 as *File`. So both can be used only in files that say `unsafe` (chapter 26).

The hole that anybody could make a value with `File(3)` was closed when programs of several files came in. Making it, taking it apart and looking inside can be done **only in the file that defines the type** (chapter 16). It is the same for global variables: `var g: File` would be a value "just filled with zeros" that exists from the start, so it is an error. An `Option<File>` starts as `None`.

## 14. Function pointers, and closures that can only be passed

```
fn each(p: *u8, n: usize, f: &fn(u8)) {
    for i in 0..n { f(p[i]) }
}

var sum = 0
each(&text, 6, |c| { sum += u16(c) })     // reads and writes the outer sum in place
each(&text, 6, &putc)                     // a named function is lent with &

let modes: [2]fn(u8) -> u8 = [same, upper]    // tables work
putc(modes[1]('a'))
```

| | `fn(u8) -> bool` | `&fn(u8) -> bool` |
|---|---|---|
| Where it can be written | Anywhere: variables, tables, structs, results | Parameters only |
| What can be passed | The name of a function, or `\|x\| ...` that uses no outer variable | `&name`, `\|x\| ...`, or lending again what was borrowed with `&` |

- `|x| expr` returns the value of the expression, and `|x| { ... }` that of its last one (chapter 7). A `return` in `|x| { ... }` returns from the closure. The parameter types come from the declaration of what it is passed to.
- Something received as `&fn` can only be called or lent again. So it is never called after the outer variables are gone.
- An address made from a number can be called too: `(0xF800 as fn())()` jumps to a ROM routine.
- There are no generic functions, so `each` is written once for `u8`, once for `u16`, and so on.

### Ownership and moves

- A closure only **borrows** outer variables. It can read and write them and lend them with `&` and `&mut`, but it cannot give an owned value or a `[]mut` (chapter 26) away (nobody knows how often it will be called).
- Using a variable inside a closure of the same call that gives it away is an error.
- Owned values that a closure receives as parameters are treated as in any function.
- A closure cannot put a slice into an outer variable, unless it is one of a string or a global variable (chapter 26).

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
sum(p[0..n])         // from a pointer, the end must be written
sum("abc")           // the 3 characters; the 0 at the end is not counted
```

- `s.len` is the length (`usize`), and `s[i]` an element that can be read and written. An index or an end of a cut is a `usize`, or as it is a `u8`, `i8`, `u16` or `i16`. `s[1..]` cuts it further.
- `for x in s` gives values, `for p in &s` pointers to read the elements, `for p in &mut s` pointers to change them. The length is looked at once, at the start. Elements with an owner, or with a `[]mut` in them, are not copied, so for those only the two with `&` are there. In a chain they are `(&s)` and `(&mut s)`.
- Slices cannot be compared with `==`. It would not be clear whether the addresses or the contents are compared, so it is an error that points to `str.eq(a, b)`.
- Tables of strings can be written: `let words: [3][]u8 = ["if", "else", "while"]`.
- Strings as `*u8` remain. Which of the two `"abc"` is depends on the type wanted where it is used. They cannot be compared with `==` either (chapter 7).
- As with pointers, whether what it points at still exists is checked at compile time by the rules of chapter 26. Whether an index, or either end of a cut, is within the range is checked at run time (chapter 27).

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
if (&keys).any(|k| k.name == n) { ... }             // the elements are not copied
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
- `(&xs)` gives the addresses of the elements, like `for p in &xs`: of an array, a list, a slice or `&xs[a..b]`. To change the elements it is `(&mut xs)`. While such an address is in use, `xs` cannot change (chapter 26). What `find` or `fold` gives out of it is a plain pointer, and what that points at can only be used in an `unsafe` file; elsewhere take `position`, and then `xs[i]`.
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
pub extern fn swap(n: u16) -> u16
```
```
; low.s (a file of the same name)
swap:   exg a,b
        rts
```

- Only the declaration goes in the `.ku`; the body goes in the `.s` of the same name. One function runs from `name:` at the start of a line to the next name. Those not used are not included.
- A function must be complete in itself; it cannot call others. Jump targets are `1:` with `1b` and `1f`.
- To the caller it is an ordinary function, and it can be a function pointer. It is never inlined. If the wrong values break memory, write `pub unsafe extern fn` (chapter 26).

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
- Inside `{ }` is an expression. It can be an integer, a `bool`, or a string (`[]u8`, or a `*u8` that ends in 0). Any other type is an error at compile time.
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

## 26. Checking views, and `unsafe`

A slice or a `&x` is only a window onto memory somewhere else. If the window is used after the original has been changed or is gone, it quietly reads a different value. ku finds this at compile time. Nothing is added at run time, so speed and size do not change.

### What to remember

For memory to be safe there are nine things to remember. For everything else in this chapter it is enough to do what the message says.

| | To remember | Chapter |
|---|---|---|
| 1 | While a slice is in use, the original is not changed | 26 |
| 2 | A slice does not outlive the original | 26 |
| 3 | `[]mut T` to change what is there, `[]T` only to read it. A `[]mut T` is not copied: it moves, or `&mut s[..]` lends it | 26 |
| 4 | An owned value cannot be used once it was given away; one that is still held at the end of the block is cleaned up | 13 |
| 5 | `&T` lends for reading, `&mut T` for changing, and the caller writes the same mark | 13 |
| 6 | `ref n` in a pattern is for an enum in your own variable and for what is in a node. Elsewhere take a copy and put the changed value back | 6 |
| 7 | What a pointer leads to, and an `unsafe fn`, is only for a file that begins with `unsafe` | 26 |
| 8 | `new` makes a node and a `Shared` leads to it. It never becomes another variant | 28 |
| 9 | Once a mark went, a `Shared` that was got while it was held is not used | 28 |

### Rules

1. **While it is being viewed, the original is not changed.** "While" runs from the making of the window to its last use, not to the end of the variable's scope.

```
let x = format(&mut buf, "one")
let y = format(&mut buf, "two") // buf changes here
con.write(x)                    // error: x is still used
```

2. **A window does not outlive the original.** A slice that views a local variable cannot be returned or stored in a global variable. An array or a list that a function gives back is put in a variable before a part of it is taken (`f()[..]` is an error).
3. **A window you can write through is `[]mut T`; one you can only read is `[]T`.** `a[..]` and `&a` make a `[]T`, `&mut a[..]` and `&mut a` a `[]mut T`; that holds for a part of a `[]mut T` as well. From strings and `let` arrays only `[]T` can be made. A `[]mut T` can be passed or kept as a `[]T`, and `Some(s)` or a tuple with `s` in it is made as the place it goes to wants it. What is there already stays what it is: a variable with an `Option<[]T>` is never an `Option<[]mut T>`, nor the other way round. What can be written through can be written through a part of it as well, right where the part is taken: `s[1..][0] = 1`, `for p in &mut s[1..] { p.* = 0 }`. While a writable window is in use, the original cannot even be read.
4. A slice received as a parameter is not stored in a global variable, because the receiver does not know how long it will last. Only what `main` receives may be (chapter 20).
5. **While a function is lent an enum in a global variable, that global variable is not changed**, neither by it nor by what it calls.
6. **A `[]mut T` is not copied, it moves.** When it is assigned, returned or put into something, the variable it was in cannot be used any more, until it gets a new value. The same holds for every value with a `[]mut` in it: a struct, a tuple, an array, a list, an `Option` or another `enum`. That is as with owned values (chapter 13, rules 1, 2 and 4 to 7), but nothing is cleaned up. To let somebody else write there for a while, it is lent.

```
let t = s                       // moves: s cannot be used any more
fill(t)                         // to a parameter that is a []mut T: only lent
let head = &mut t[..4]          // a part is lent too, until the last use of head
w.out = &mut w.out[1..]         // goes on by one
let old = replace(&mut w.out, more)     // out of a field, an element, a global variable, a node
```

### The details

- A closure cannot put a slice into a variable from outside of it either: from there nobody sees when it is called. One of a string or a global variable can be kept there. The same holds for what a parameter of the closure leads to.
- A slice of what is lent with `&mut` is not stored in there itself (`d.s = d.a[..]`).
- The enums of rule 5 are those with values. The same holds while a pattern has named with `ref` what is in an enum of integers only.
- **What cleans up an owned value uses what is in it once more**: at the end of the block, at `return`, `break` and `continue`, and when the value is overwritten. So what an owned value looks at stays and is not changed until then, unless the value was given away or taken apart before. What that function does to global variables counts there too.
- Different fields of a struct are treated as different places. Elements of an array are not told apart.
- A `[]mut T` is lent where a parameter is a `[]mut T` or a `[]T`, and where a part of it is taken, `s[a..b]` or `&mut s[a..b]`. Until the last use of that, or of what the function gives back out of it, `s` is not used. As a `[]T` (`let k: []u8 = s`) it is only looked at: then `s` can still be read, but not written through. What has a `[]mut` in it is lent with `&` or `&mut`; passed without, it moves.
- **Behind `&T` and in a `[]S`, what a `[]mut` leads to is only read, too.** To write there, the parameter is a `&mut T`, or the slice a `[]mut S`. So a call with a `&T` changes nothing by way of it, and one value can be lent twice in it.
- It cannot be taken straight out of a field, an element, a global variable, a node or through a pointer. There it is used where it is (`w.out[0] = 1`), lent (`put(w.out)`, `&mut w.out[..]`), named with `ref` in a pattern where that is allowed (chapter 6), or taken out with `replace`. A struct or a tuple is taken apart as a whole: `let W(out, n) = w`.
- **In a global variable and in a node (chapter 28)** the same holds. What is kept there is not followed any further, though: after `a = &mut b[..]`, two global variables lead to the same place, and what is written through one is seen through the other. That is no error, and memory is not damaged.
- What is lent with `&mut` is the thing itself. What a `[]T` in it views does not change by that, so other views of it stay usable: after `set(&mut s)`, a view of what `s.v` leads to is still good if `v` is a `[]u8`, but not if it is a `[]mut u8`.
- For global variables, changes made inside the functions called are followed too, through all the calls beyond them; what a function does that never comes back (`-> !`) does not count. What a closure or function does that is handed over in a call counts as done by that call.

### `from`: which parameter the result views

If a function returns a slice (or a type that contains one) and two or more parameters could be its source, write which one after the result.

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

If the first line of a file (comments aside) is `unsafe`, that file can do the following.

- Read and write through pointers (`p.*`, `p[i]`, `p.x`), also where it is not written out: `match p`, `if let A(n) = p`, `p.push(x)`. Taking a part as a slice (`p[a..b]`, also in `for t in &p[..n]`) counts too, since nobody could tell later where the slice came from, and so does lending what is there (`f(&p[0])`). A pointer that was only just made, by `for p in &x`, `(&x)` in front of a chain or `let p = &x`, can be used in any file, and an index through it is checked like one into `x`. If `x` is not an array or a list but one thing, as with `let p = &a[0]`, it has no index and no parts, since nobody could check them; for more than one element take a slice (`a[0..]`). A pointer plus or minus a number can be made and compared in any file, but not used: where it leads nobody checked. Indexing a string on the spot, as in `"0123456789"[i]`, does not need it either: the length is visible, so an index written as a number that falls outside is an error. Once put in a variable with `let p = "abc"`, it is a plain pointer and needs it.
- Make pointers with `as`. The address has to be one where the new type can lie. On the 6809 that is every address; on other machines not (chapter 3).
- Declare assembly functions.
- Store a slice received as a parameter in a global variable.

Arrays, slices and lists are checked for their range there as everywhere (chapter 27). To read or write without a check, take a pointer: `let p: *u8 = &a[0]`, and then `p[i]`.

It is per file, not per function or block, so that `grep -l '^unsafe'` shows what has to be looked over, and ordinary files need not think about it. The checks on slices work in `unsafe` files as in any other. That what is behind a pointer is right is up to whoever writes it.

A string that ends in 0 comes from the OS or from assembly. `str.from` makes it a slice. It reads up to the next 0, wherever that is, so it is an `unsafe fn` (below). The arguments of `main` are slices from the start.

### `unsafe fn`

A function that breaks memory when it is given the wrong values is marked, so that no ordinary file calls it by accident.

```
unsafe
pub unsafe fn poke(at: usize, n: u8) { (at as *u8).* = n }
```

1. **An `unsafe fn` can only be used in a file that begins with `unsafe`.** To name it is to use it: as a value, in a table, in a closure or behind `drop` as well.
2. **The function behind the `new` of a node or the `from` of a mark (chapter 28) has to be in a file that begins with `unsafe`.** Which memory a node gets is said there, and nobody checks that no other one has it.

The mark goes in front of `fn` or `extern fn`, behind `pub`. A function pointer made from such a function has the same type as any other. A function without the mark, in a file that begins with `unsafe`, is a promise of whoever writes it: whatever an ordinary file does with it, memory stays right. **A function that takes a pointer and gives back a slice cannot promise that, so it needs the mark:** an ordinary file can give it the address of any variable, and nobody knows how much is behind it. Only the stack is left out of that: nowhere in the language is it checked. A function that calls itself too deeply, or arrays inside of functions that are too large, write over what lies below the stack, variables or memory from `os.memory`, and the program goes on. One that hands out a mark of an arena cannot promise all of that; then look over who uses it as well (chapter 28, "What gets past the checks"). The library marks what cannot promise that (`LIBRARY.md`, 18 and 20).

**Do not put values of owned types in raw memory such as an arena.** (The nodes of chapter 28 cannot hold any.) Only variables and the values inside them are cleaned up, so values in memory that an arena takes back are not. Also, `p.* = v` overwrites, so it first cleans up what was there before; in memory where nothing has been put yet, that would clean up a garbage value.

## 27. Range checks

If an index into an array, slice, list or string, or either end of a cut `[a..b]`, is out of range, the program always stops.

```
index out of range at $0146
```

The address is that of the call at the place that failed. Compare it with the output of `ku list` to see which function it is and where. The exit code is 255, the same as for `panic`.

1. The checks are made at every level of optimization. `-O2` does not remove them.
2. Where the compiler can tell that it is within the range, there is no check.
3. A file that begins with `unsafe` has the same checks. Only what is reached through a pointer is not checked (chapter 26).
4. What is known at compile time to be out of range (`a[8]`, `a[..9]`, `a[5..3]`) is an error before anything runs.

`s[i]` needs `i < s.len`; `s[a..b]` needs `a <= b` and `b <= s.len`. A negative index of type `i8` or `i16` counts as outside. For a list, the comparison is with the number of elements in it now, not with how many it can hold. In an empty slice `&s[0]` is outside too, so make sure the length is not 0 before giving the address to the OS. Numbers in an array that have not been set are not noticed (chapter 5).

### Turning the checks off

Compiling with `ku -R` (`--no-range-checks` in the Rust version) removes the checks from all files. It is separate from the levels and applies only when written. In a program made this way, anything may happen on a read or write out of range. Mistakes that can be seen at compile time are still errors.

## 28. Nodes: `new` and `Shared`

Trees and lists, whose parts lead to one another and of which each takes only the memory it needs, can be written in a file without `unsafe`. The parts are called nodes here.

```
use room
enum Ex {
    line: u16                   // all of them have this
    Num(u16)
    Name(Shared<Var>)
    Bin(u8, Shared<Ex>, Shared<Ex>)
} new room.take
struct Var { value: u16, uses: u8, next: Option<Shared<Var>> } new room.take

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
```

### Rules

1. **A `struct` or `enum` whose definition ends in `new` and the name of a function is made of nodes.** The function gives the memory: it takes how many bytes are needed and is a `fn(usize) -> *u8`. What it gives has to be an address where any type can lie, whatever the number of bytes, which can be an odd one. Such a type can be neither `own` nor have type parameters, and holds nothing that has an owner (chapter 13), because the nodes are thrown away without looking at each.
2. **A node is only reached by a `Shared`.** `Shared<T>` always leads to a node; one that may be missing is an `Option<Shared<T>>`, which is as large as a pointer. The type itself cannot be written for a variable, a parameter, a field or an element, nor behind `*` or in `sizeof`. A `Shared` is copied like a number, and any number of them may lead to one node.
3. **`new Variant(values)` and `new Struct(values)` make a node.** The values are worked out first, from left to right, then the memory is asked for, then they are put there. Each variant takes only what it needs, not as much as the largest. What stands behind is asked of the `Shared`: `new Num(1, 3).line`.
4. Fields written in front of the variants are in all of them. They come first in `new`, are read and written by name (`e.line = 2`) without asking which variant it is, and do not appear in patterns. Only an `enum` made of nodes can have them.
5. What is in a variant is reached with `match`, `if let`, `while let` and `let ... else`, as in chapter 6. A plain name gets a copy; `ref n` and `ref mut n` stand for the value in the node (`Bin(_, ref mut a, _) => a = fold(a)`), by whatever `Shared` it is reached. Fields of a struct are read and written by name.
6. A `Shared` comes from `new` and from nowhere else. It is not calculated with, put in order, indexed or converted with `as`, and what it leads to is not replaced as a whole. So **a node stays the variant it was made as**, and to change a tree is to put another `Shared` in it. `a == b` tells whether both lead to the same node.
7. An `enum` that is a value in a node (an `Option` too) can become another variant, by way of any `Shared` that leads there. So take a copy of what is in it and put the changed value back (chapter 6; `if let Some(a) = c.args { c.args = Some(fold(a)) }`). All nodes of one type are looked at as one global variable (chapter 26): while an enum of integers in a node is named into, nothing may be done that changes an `enum` in a node of that type, also not in the functions called. A `[]mut T` in a node is used like one in a global variable as well (chapter 26, rule 6): `f.events[i] = e` where it is, `&mut f.events[..]` to lend it, `replace` to take it out. That does not depend on how the `Shared` was reached: behind a `&T`, too, what a `Shared` leads to can be changed.
8. Nodes stay when the function ends. So the address of a local variable, or a slice of it, is not put into one, and neither is a slice received as a parameter (except in a file with `unsafe`).
9. `new` is a word of the language only there: in front of a name in an expression, and behind a definition. Elsewhere it can be used as a name. `Shared` is the name of a type that is there from the start, like `Option`: a type of the program with this name comes first.
10. **An `own struct` whose definition ends in `from` and the name of a function is a mark. Once it went, a `Shared` that was got while it was held cannot be used:**

```
let m = arena.mark(&mut trees)
let a = new Num(1, 3)
arena.back(m)               // or the end of the block that m is in
con.putn(a.line)            // 'm' gives back what 'a' leads to, but that is used later
```

### The details of marks

- `own struct Mark { ... } drop back from take` says that a value of `Mark`, when it goes, gives back the memory that `take` has given since it was made.
- The mistake is shown at the line where the `Shared` was got. It is one no matter how the mark goes: at the end of its block, by `return`, `break` or `continue`, when its variable gets a new value or is lent with `&mut`, or when a function gets it that comes to the one behind `drop`. A function that does not come there lets the nodes stay, as `arena.stay(m)`.
- Only nodes from the same memory count: the function behind the `new` of the node has to come to the one behind the `from` of the mark, and to change the global variable that was lent when the mark was made (or that the function that made it changes). So a mark of one arena has nothing to do with the nodes of another.
- "Got" is what `new`, a function or a node gave. That may be an older `Shared`, which would still be good; the compiler does not know that. Take such a one before the mark is made, or get it again when the mark went. A copy of a variable is as old as the variable.
- It is enough that the node leads to such memory by the types of its fields: `b.of.v` would look there. Only a node that this function has just made counts by itself alone, until it gets a `Shared` from the time of the mark.
- The function behind `from` gives a `*u8`. A mark cannot have `next`.
- **A function can have at most eight marks.** Count the places where one is put: each variable, and each name in a pattern, that gets a mark. A variable counts once however often it gets a new one, and so does a `let` in a loop; those in different blocks, or on different sides of an `if`, are added up. A closure has eight of its own. With more, the line where the function begins is told: `more than 8 marks in one function; split it`. Put a part of it in a function of its own, or use a variable again: `m = trees.mark()`, where the mark that was in `m` goes.
- Some places without a name count as well: two for a `replace` of a mark; one for an `if`, a `match` or a `{ }` that has a mark as its value, besides the variable that gets it; one for `let _ =`. A parameter, a mark in an `Option`, and one that goes straight to a function, as in `arena.back(trees.mark())`, do not count.

### What gets past the checks

When memory is taken back and given out again, a `Shared` that was kept shows what is there now, as if it were still the old node. **Rule 10 finds common mistakes; it does not show that a program has none.** The most usual thing that it does not see is a node that was there before and gets a new one:

```
let list = new Node(1, None)
let m = arena.mark(&mut trees)
list.next = Some(new Node(2, None))
arena.back(m)               // nothing is said, but list.next leads to memory that is gone
```

Lists and trees are often built that way. Then it is up to you that nothing leads there any more when the mark goes.

Neither does it find a `Shared` that gets away in between

- into a global variable, a struct, a tuple or an array;
- as a slice of an array in a node, or as the address of a part of it (`ref mut n` of a pattern counts, `&a.line as *u16` does not);
- through a closure that changes a variable outside.

And it does not look at these marks: one that is a parameter, that is in an `Option`, a struct or a global variable, or that went from one variable to another; one of an arena that is a parameter; and one that was made by a function out of a table that was filled where it is declared. A function that gets a mark and only lets it end, without calling the one behind `drop`, counts as if the nodes stayed. Giving an arena new memory (`trees = arena.new(&mut room)`), or a copy of what it was before, counts as nothing at all.

You can rely on the rule where all of this holds. For the core of the language that was proven; for the rest, such as `return`, closures and giving a mark away, there are only tests.

1. Each `Shared` is in a local variable, a parameter or a result, or was given to `new`.
2. What goes into a field of an older node, or into a global variable, leads only to nodes whose memory has no marks.
3. Each arena is a global variable that is not passed on, copied, or filled anew, except to the functions of `arena`.
4. A mark stays in the variable that it was made for, and the one that was made last goes first.

All of that is up to whoever takes back. As the function that gives the memory works with pointers, it is in an `unsafe` file; keep what takes back next to it, and give back only when nothing leads there any more. With `arena` of the library the function behind `new` is one line, `pub fn take(n: usize) -> *u8 { return arena.take(&mut nodes, n) }`, and `arena.mark(&mut nodes)` gives the memory back at the end of a block (`LIBRARY.md`, 18).
