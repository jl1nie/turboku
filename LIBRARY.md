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
| `arena` | A region whose memory is used again all at once, for nodes too (chapter 28). `start` `left` `bytes` `text`, `mark` `back` `stay`, `give` `low` `high` `anew` |
| `names` | A table from names to numbers. `new` `find` `put` |

The full list, with the rest of the standard library, is in chapter 24.

### `arena`

`arena` takes the place of growing arrays and of freeing things one by one. An arena is a global variable of the type `arena.Arena`, and a program has as many as it likes. **In which one a node lies is said by its type** (`LANGUAGE.md`, 28). Nothing of this needs an `unsafe { }`.

```
use arena
var nodes: arena.Arena
struct Node { value: u16, next: Option<Shared<Node>> } new nodes

fn main() {
    arena.start(&mut nodes, 1000)
    for line in lines {
        let m = arena.mark(&mut nodes)   // what is made from here on goes with this
        let l = Some(new Node(1, None))
        ...
    }                                    // here, in every turn
}
```

| | |
|---|---|
| `start(&mut a, n)` | Gives the arena n bytes of what the system has. Once for each arena; a second time the program stops |
| `mark(&mut a)` `back(m)` | From here on, and back to there: the memory of what was made in between is used again |
| `stay(m)` | Lets the mark go without giving anything back, for a try that was good |
| `bytes(&mut a, n)` | A `[]mut u8` of which nothing is set |
| `text(&mut a, s)` | A copy of a string |
| `left(&a)` | How many bytes have not been given to anything yet |
| `give(&mut a, &mut room)` | In place of `start`: a global array of your own. An `unsafe fn`: nobody else uses that array any more |
| `low(&a)` `high(&a)` | Where bytes and strings end now, and where the nodes begin |
| `anew(&mut a, low, high)` | Gives back everything that was made since these two were that, for whatever comes next, and ends all marks. An `unsafe fn`: nobody uses any of it any more |

**`arena.mark(&mut nodes)` gives a value with an owner (chapter 13), and when that goes, the memory of everything that was made in that arena since is used again.** So it cannot be forgotten: it happens at the end of the block, and also at an early `return`, `break`, `continue` or `?`. Give the value a name; one that nobody receives goes at once. A mark knows which arena it is of, so others are not touched. Marks may go in any order.

```
let m = arena.mark(&mut nodes)
let e = parse(&t)
if good(e) { arena.stay(m) }        // otherwise all of it goes
```

- The memory of a node goes only to nodes of the same kind, and that of bytes and strings only to bytes and strings. So an old one shows what is there now, and nothing breaks (`LANGUAGE.md`, 28).
- Places that a kind got while a mark was held stay with it (`LANGUAGE.md`, 28). When there is no room for a new node, the program stops with "out of memory in the arena", and so does an arena without `start`. What stays and what goes soon can be in two arenas.
- In a program that has `arena.mark` nowhere, an arena costs nothing but its variable. Otherwise, on the 6809, there are 7 bytes for each kind of node, and for each mark 10 for every kind of which nodes were made while it was held.

The example `slope` works out derivatives with trees.

### `names`

`names` is a compiler's name table as it stands. The keys are always strings, so it could be written without type parameters. The names are nodes in an arena of their own, `names.all`, and `value` is a number for the user's purposes. The array of heads is passed in by the user; the number of heads is a power of 2.

```
var heads: [16]Option<Shared<names.Name>>
arena.start(&mut names.all, 400)
var table = names.new(&mut heads)
names.put(&mut table, "let").value = 1000
```

`find` gives an `Option<Shared<names.Name>>`, `put` a `Shared<names.Name>`, the old one if the name is there. The program stops when the arena is full.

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
| `at(&file)` | What is in an `Option<File>`, also in a global variable: an `Option<&File>` |
| `stat(name, &mut s)` | Fills an `os.Stat` with the kind and permissions (`mode`), the size (`size`), times and so on |
| `is_there(name)` `is_folder(name)` | Whether it exists, whether it is a folder. Short forms of `stat` |
| `chmod(name, mode)` `mkdir(name, mode)` | Change permissions (`0x1ed` for a program), make a folder (usually `0x1ff`) |
| `readdir(&d, &mut name)` | Open a folder with `open` and take out the names in it one at a time. `Result<[]u8, u8>`; an empty name is the end |
| `sys(call, a, b, c)` | Any call of FUZIX by its number. An `unsafe fn`: addresses are handed over as numbers |
| `memory(leave)` | Takes all the free memory, leaving that much for the stack, or more if the program surely needs more. Functions that call themselves stop with `stack overflow` before they reach this memory: how deep they get depends on `leave` |
| `need()` `floor(end)` | For who gets memory with `sys`: how much has to stay free below the stack here, and where the memory in use ends from now on, for functions that look at the stack. `memory` and `heap` do this themselves. `floor` is an `unsafe fn` |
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

An interrupt may call (`interrupt fn`, chapter 29 of `LANGUAGE.md`) all of `str` and `mem`, and `putc` `getc` `write` `putn` `puthex` of `con`.
