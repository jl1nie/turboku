# The standard library of ku

[日本語](docs/ja/LIBRARY.md)

These are ordinary files written in ku, not rules of the language. Those in `lib/`, such as `str` and `mem`, work in every environment; `os`, `proc` and the like are in `targets/`, one set per environment.

The chapter numbers are numbers of topics, shared with the other documents that were split from `SPEC.md`: the same topic has the same number everywhere. A topic whose number is missing here is in another document (see the index in `SPEC.md`).

## 18. Strings, memory, tables

Read with `use`. If you have a file of the same name, yours is used. **Functions that are not used do not end up in the program.**

| File | Contents |
|---|---|
| `str` | `eq` `starts` `find` `number` (from a string to a number), `until` (up to that byte, or all if it is not there; `str.until(&name, 0)` is the string held in an array), `from` (from a string that ends in 0) |
| `mem` | `copy` (the two may overlap), `fill` |
| `arena` | A region that is thrown away as a whole. `new` `take` `keep` (keeps a copy of a string) `left`; `mark` and `back` return to a point on the way |
| `names` | A table from names to numbers. `new` `find` `put` |

The full list, with the rest of the standard library, is in chapter 24.

`arena` takes the place of growing arrays and of freeing things one by one. The idea is to pile up a syntax tree and a list of types, and throw everything away with `back` once a function has been compiled.

```
match arena.take(&a, sizeof(Node)) {
    Some(p) => { let n = p as *Node
                 ... }
    None => panic("out of memory")
}
```

`names` is a compiler's name table as it stands. The keys are always strings, so it could be written without type parameters. Names and their `value` (a number for the user's purposes) are piled up in an `arena`; the array of heads is passed in by the user. The number of heads is a power of 2.

The example `words` uses `lex` (an iterator), `names`, `arena` and a list to count new names in a text and how often they occur. It is a small version of the first stage of a compiler.

## 20. OS calls (FUZIX)

### Files

Used with `use os`. `File` is an owned type (`drop close`), so if you do not close it, it is closed when the variable goes out of scope. Using it after closing is an error at compile time.

```
match os.open("data", os.READ) {
    Ok(f) => {
        match os.read(&f, &buf) {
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
| `stat(name, &s)` | Fills an `os.Stat` with the kind and permissions (`mode`), the size (`size`), times and so on |
| `is_there(name)` `is_folder(name)` | Whether it exists, whether it is a folder. Short forms of `stat` |
| `chmod(name, mode)` `mkdir(name, mode)` | Change permissions (`0x1ed` for a program), make a folder (usually `0x1ff`) |
| `readdir(&d, &name)` | Open a folder with `open` and take out the names in it one at a time. `Result<[]u8, u8>`; an empty name is the end |
| `memory(leave)` | Takes all the free memory, leaving that much for the stack |
| `stdin()` `stdout()` `stderr()` | The three that are open from the start. `close` does not really close them |
| `dup(&f)` `dup2(&f, &to)` | Hold the same file under one more number; make `to` that file |
| `redirect(&f)` | From here on, output to the screen goes to `f`, including that of programs started. Returns the former destination as a `File`; pass that in to go back |
| `getpid()` | The number of this program |
| `ticks()` | How long this program has used the processor, in 1/50 s (`u32`); take the difference of two. FUZIX does not count while it waits. On OS-9 it is the clock |
| `execv(name, args)` | Replaces this program with another. Returns only if it could not. `args` has the same form as in `proc` |
| `exit(code)` | Ends on the spot |
| `strerror(number)` | A few words for an error number |
| `sys(number, a, b, c)` | Calls any other function of FUZIX directly |

`close`, `unlink`, `rename`, `chmod`, `stat`, `mkdir`, `dup2`, `execv` and `tty.start` return a `Result<u16, u8>` only to tell a failure: the number in `Ok` means nothing.

Names and arguments follow the UNIX calls. Only four are not in UNIX: `is_there`, `is_folder`, `redirect` and `memory`, which are short forms of common combinations.

Errors are the OS's own numbers. The numbers differ between OSes, so compare with the names: `os.ENOENT` (not there), `os.EACCES` (not permitted), `os.EEXIST` (already there), `os.ENOSPC` (full), `os.ENAMETOOLONG` (name too long). A file name can be up to 127 bytes.

### Other programs

Used with `use proc`. `Child` is an owned type (`drop wait`), so if you do not call `wait`, the program waits for it to end when the variable goes out of scope.

```
var list: [3]Option<*u8>
list[0] = Some("/bin/ls")
list[1] = Some("-l")
list[2] = None                          // marks the end
let c = proc.listen(&list)? "cannot start ls"
while let Ok(n) = proc.read(&c, &buf) && n != 0 { con.write(buf[..n]) }
let e = proc.wait(c)                    // e.code and e.signal
```

| Name | What it does |
|---|---|
| `start(args)` | Starts it. It shares the screen and the keys. `Result<Child, u8>` |
| `listen(args)` | Starts it, and its output is read here |
| `read(&c, place)` | Reads its output. `Result<u16, u8>`; 0 is the end |
| `wait(c)` | Waits for the end. `code` is the exit code, `signal` the signal that stopped it (0 if none) |
| `stops(yes or no)` | Whether control-C ends this program too |

`start` and `listen` succeed even if the program is not found: the child writes "cannot start it" and ends with 127. FUZIX has no threads that share memory, so they cannot be made. `fork`, which copies the program itself, is called directly with `os.sys(32, 0, 0, 0)`.

### The terminal

`tty` handles only the settings. `start()` remembers the current ones (`Err` if there is no terminal), `raw()` switches to reading key by key, and `normal()` goes back. `read(place)` returns the number of bytes typed, or 0 if there were none for 0.1 to 0.2 seconds; after `waits(false)`, called before `raw()`, it does not wait at all. `write(contents)` writes to the screen. `term` is built on it: between `begin()` and `end()` you can use `go(row, column)`, `putc`, `write`, `reverse`, `clear`, `scroll`, `key()` and others. The screen of TurboKu is written with it. The frames and the names of key combinations belong to TurboKu (`tku/src/frame.ku`, `keys.ku`). Characters are those of code page 437, key sequences those of xterm.

The example `copy.ku` is a tool that copies 512 bytes at a time. With the header and its messages it is 994 bytes.

## 24. The standard library, listed

All are ordinary `.ku` files read with `use`. Text is passed as `[]u8`; a `*u8` that ends in 0 is used only at the border with the OS (`str.from` makes it a slice). Failure is returned as `Result`, absence as `Option`. **Only the functions used end up in the program.** If you have a file of the same name, yours is used.

| File | Contents | Where |
|---|---|---|
| `con` | Screen and keys. `putc` `write` `putn` `puthex`, and `getc`, which waits for a key (`Option<u8>`; `None` is the end of the input) | `targets/`, per environment |
| `os` | Files, folders, OS calls (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `proc` | Starts other programs, reads their output, waits for them (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `tty` `term` | Setting the terminal to read key by key, a VT100 screen, arrow and function keys (chapter 20). Only for `fuzix`, whose programs run on OS-9 too (`OS9.md`) | `targets/fuzix` |
| `fmt` | The parts behind `print` and `format`. Not used directly | `lib/` |
| `str` `mem` `arena` `names` | Strings, memory, a region thrown away as a whole, a name table (chapter 18) | `lib/` |

Only `Option`, `Result` and `Error` can be used without `use` (chapter 19).
