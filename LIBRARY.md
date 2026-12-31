# The standard library of ku

[日本語](docs/ja/LIBRARY.md)

These are ordinary files written in ku, not rules of the language. Those in `lib/`, such as `str` and `mem`, work in every environment; `os`, `proc` and the like are in `targets/`, one set per environment.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

## 18. Strings, memory, tables

Read with `use`. If you have a file of the same name, yours is used. **Functions that are not used do not end up in the program.**

| File | Contents |
|---|---|
| `str` | `eq` `starts` `find` `number` (from a string to a number), `until` (up to that byte, or all if it is not there; `str.until(&name, 0)` is the string held in an array), `from` (from a string that ends in 0; an `unsafe fn`, chapter 26) |
| `mem` | `copy` (the two may overlap), `fill`, `move` (from one place of an array to another; it stops when that is outside) |
| `arena` | A region whose memory is given back all at once, for nodes too (chapter 28). `new` `left`; `take` `bytes` for what goes soon, `mark` `back` `stay`; `keep` `text` for what stays, `kept` `forget` |
| `names` | A table from names to numbers. `new` `find` `put` |

The full list, with the rest of the standard library, is in chapter 24.

### `arena`

`arena` takes the place of growing arrays and of freeing things one by one. A program has as many as it likes, for instance one for each kind of thing. An arena is a global variable that gets its memory once. **In which one a node lies is said by its type:** behind `new` stands a function of one line that takes the bytes from there. What has to be right for that goes into a small file that begins with `unsafe`. The rest of the program does without, but where it holds a mark, look over what is said below.

```
// trees.ku
unsafe
use arena
var nodes: arena.Arena
var room: [1000]u8
pub fn start() { nodes = arena.new(&mut room) }     // or all that is free: os.memory(1024)
pub fn take(n: usize) -> *u8 { return arena.take(&mut nodes, n) }
pub fn mark() -> arena.Mark { return arena.mark(&mut nodes) }
```
```
// main.ku
use trees
struct Node { value: u16, next: Option<Shared<Node>> } new trees.take

fn main() {
    trees.start()
    for line in lines {
        let nodes = trees.mark()         // what is taken from here on goes with this
        let l = Some(new Node(1, None))
        ...
    }                                    // here, in every turn
}
```

A second arena is two more lines, `var texts: arena.Arena` and `pub fn text(n: usize) -> *u8 { return arena.take(&mut texts, n) }`. Nodes of one type are all in the same arena.

**`arena.mark(&mut nodes)` gives a value with an owner (chapter 13), and when that goes, everything taken from that arena since is given back.** So it cannot be forgotten: it happens at the end of the block, and also at an early `return`, `break`, `continue` or `?`. Give the value a name; one that nobody receives goes at once. A mark knows which arena it is of, so others are not touched. `back(m)` does it earlier. `stay(m)` lets the mark go without giving anything back, for a try that was good:

```
let m = trees.mark()
let e = parse(&t)
if good(e) { arena.stay(m) }        // otherwise all of it goes
```

Each arena is used from both ends, so that what stays and what goes soon can share one room, and neither needs a size of its own.

| | From the end, for what goes soon | From the start, for what stays |
|---|---|---|
| Bytes, for the function behind `new` | `take(&mut a, n)` | `keep(&mut a, n)` |
| As a slice | `bytes(&mut a, n)`, of which nothing is set | `text(&mut a, s)`, a copy of a string |
| Gives back | `mark(&mut a)`, `back(m)`, `stay(m)` | `kept(&mut a)`, `forget(k)` |

`left(&a)` says how many bytes are free. When there is not enough, the program stops with "out of memory in the arena"; an arena without `new` has no bytes at all. `arena.new(arena.bytes(&mut a, 200))` makes a small one inside of another.

`new`, `bytes`, `text`, `mark` and `kept` are `unsafe fn` (`LANGUAGE.md`, 26). Whoever calls them sees to these:

- Nothing may be used after its memory was given back. For a `Shared` in a variable the compiler finds that (`LANGUAGE.md`, 28, rule 10). For one that was put somewhere else, and for bytes and strings, it does not: they show what is there then.
- `new` gets a global array or what the system gives, not an array of a function that ends before the arena is done with. A mark may not outlive the arena that it is of; for one in a global variable that cannot happen.
- Several marks of one arena go in the reverse order of how they were made, as variables do. Do not give back an outer one while an inner one is still held. Marks of different arenas have nothing to do with each other.

The example `slope` works out derivatives with trees. `trees.ku` there has 11 lines and begins with `unsafe`; `main.ku` does without.

### `names`

`names` is a compiler's name table as it stands. The keys are always strings, so it could be written without type parameters. Names and their `value` (a number for the user's purposes) are piled up in an arena of its own, `names.new(&mut heads, arena.new(&mut room))`; the array of heads is passed in by the user. `put` gives `None` when that is full. `new` and `put` are `unsafe fn`, since they write into that arena. The number of heads is a power of 2.

The example `words` uses `lex` (an iterator), `names`, `arena` and a list to count new names in a text and how often they occur. It is a small version of the first stage of a compiler.

## 20. OS calls (FUZIX)

### Files

Used with `use os`. `File` is an owned type (`drop close`), so if you do not close it, it is closed when the variable goes out of scope. Using it after closing is an error at compile time.

```
match os.open("data", os.READ) {
    Ok(f) => {
        match os.read(&f, &mut buf) {
            Ok(n) => con.write(buf[..n])    // 0 is the end
            Err(e) => con.write(os.strerror(e))
        }
        let _ = os.close(f)
    }
    Err(e) => return e
}
```

| Name | What it does |
|---|---|
| `open(name, how)` | `how` is `os.READ` (read), `os.WRITE` (write over what is there) or `os.APPEND` (add at the end). Returns `Result<File, u8>` |
| `creat(name)` | Empties it and writes. Makes it if it is not there |
| `read(&f, place)` `write(&f, contents)` | Take slices. Return the number of bytes read or written |
| `lseek(&f, position, origin)` | `origin` is `os.SEEK_SET` (the start), `os.SEEK_CUR` (here) or `os.SEEK_END` (the end). Returns the new position from the start (32 bits) |
| `close(f)` `unlink(name)` `rename(old, new)` | Close, delete, rename |
| `stat(name, &mut s)` | Fills an `os.Stat` with the kind and permissions (`mode`), the size (`size`), times and so on |
| `is_there(name)` `is_folder(name)` | Whether it exists, whether it is a folder. Short forms of `stat` |
| `chmod(name, mode)` `mkdir(name, mode)` | Change permissions (`0x1ed` for a program), make a folder (usually `0x1ff`) |
| `readdir(&d, &mut name)` | Open a folder with `open` and take out the names in it one at a time. `Result<[]u8, u8>`; an empty name is the end |
| `sys(call, a, b, c)` | Any call of FUZIX by its number. An `unsafe fn`: addresses are handed over as numbers |
| `memory(leave)` | Takes all the free memory, leaving that much for the stack. Nothing stops the program when the stack needs more: it writes over this memory |
| `stdin()` `stdout()` `stderr()` | The three that are open from the start. `close` does not really close them |
| `dup(&f)` `dup2(&f, &to)` | Hold the same file under one more number; make `to` that file |
| `redirect(&f)` | From here on, output to the screen goes to `f`, including that of programs started. Returns the former destination as a `File`; pass that in to go back |
| `getpid()` | The number of this program |
| `ticks()` | How long this program has used the processor, in 1/50 s (`u32`); take the difference of two. FUZIX does not count while it waits. On OS-9 it is the clock |
| `execv(name, args)` | Replaces this program with another. Returns only if it could not. `args` is a `[][]u8`, as in `proc`, with what the program is called first: at most 64 of them, and 494 bytes together, counting one more for each. Beyond that it is `Err(os.E2BIG)`; with a 0 inside of one, `Err(os.EINVAL)`. It needs 624 bytes of stack |
| `exit(code)` | Ends on the spot |
| `strerror(number)` | A few words for an error number |
| `sys(number, a, b, c)` | Calls any other function of FUZIX directly |

`close`, `unlink`, `rename`, `chmod`, `stat`, `mkdir`, `dup2`, `execv` and `tty.start` return a `Result<usize, u8>` only to tell a failure: the number in `Ok` means nothing.

Names and arguments follow the UNIX calls. Only four are not in UNIX: `is_there`, `is_folder`, `redirect` and `memory`, which are short forms of common combinations.

Errors are the OS's own numbers. The numbers differ between OSes, so compare with the names: `os.ENOENT` (not there), `os.EACCES` (not permitted), `os.EEXIST` (already there), `os.ENOSPC` (full), `os.ENAMETOOLONG` (name too long), `os.E2BIG` (too much to give to a program). A file name can be up to 127 bytes.

The environment of UNIX (`PATH` and the like) cannot be read: at the start the arguments of `main` take its place (chapter 20 of `ABI-6809.md`). Programs that are started get an empty one.

### Other programs

Used with `use proc`. `Child` is an owned type (`drop wait`), so if you do not call `wait`, the program waits for it to end when the variable goes out of scope.

```
var list: [..8][]u8
list.push("/bin/ls")
list.push("-l")
let c = proc.listen(&list)? "cannot start ls"
while let Ok(n) = proc.read(&c, &mut buf) && n != 0 { con.write(buf[..n]) }
let e = proc.wait(c)                    // e.code and e.signal
```

| Name | What it does |
|---|---|
| `start(args)` | Starts it. `args` is a `[][]u8`: the file of the program, then its arguments. It shares the screen and the keys. `Result<Child, u8>` |
| `listen(args)` | Starts it, and its output is read here |
| `read(&c, place)` | Reads its output. `Result<usize, u8>`; 0 is the end |
| `wait(c)` | Waits for the end. `code` is the exit code, `signal` the signal that stopped it (0 if none) |
| `stops(yes or no)` | Whether control-C ends this program too |

`start` and `listen` succeed even if the program is not found, or gets more arguments than `os.execv` takes: the child writes "cannot start it" and ends with 127. With no `args` at all they return `Err(os.EINVAL)`. FUZIX has no threads that share memory, so they cannot be made. `fork`, which copies the program itself, is called directly with `os.sys(32, 0, 0, 0)`.

### The terminal

`tty` handles only the settings. `start()` remembers the current ones (`Err` if there is no terminal), `raw()` switches to reading key by key, and `normal()` goes back. `read(place)` returns the number of bytes typed, or 0 if there were none for 0.1 to 0.2 seconds; after `waits(false)`, called before `raw()`, it does not wait at all. `write(contents)` writes to the screen. `term` is built on it: between `begin()` and `end()` you can use `go(row, column)`, `putc`, `write`, `reverse`, `clear`, `scroll`, `key()` and others. The screen of TurboKu is written with it. The frames and the names of key combinations belong to TurboKu (`tku/src/frame.ku`, `keys.ku`). Characters are those of code page 437, key sequences those of xterm.

The example `copy.ku` is a tool that copies 512 bytes at a time. With the header and its messages it is 1,231 bytes.

## 24. The standard library, listed

All are ordinary `.ku` files read with `use`. Text is passed as `[]u8`; so are the arguments of `main` and those for other programs. A `*u8` that ends in 0 is only for `unsafe` files, at the border with the OS and with assembly. Failure is returned as `Result`, absence as `Option`. **Only the functions used end up in the program.** If you have a file of the same name, yours is used.

| File | Contents | Where |
|---|---|---|
| `con` | Screen and keys. `putc` `write` `putn` `puthex`, and `getc`, which waits for a key (`Option<u8>`; `None` is the end of the input) | `targets/`, per environment |
| `os` | Files, folders, OS calls (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `proc` | Starts other programs, reads their output, waits for them (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `tty` `term` | Setting the terminal to read key by key, a VT100 screen, arrow and function keys (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `fmt` | The parts behind `print` and `format`. Not used directly | `lib/` |
| `str` `mem` `arena` `names` | Strings, memory, a region given back all at once, a name table (chapter 18) | `lib/` |

Only `Option`, `Result` and `Error` can be used without `use` (chapter 19).
