# Trying it on FUZIX on the board

[日本語](docs/ja/FUZIX.md)

The steps to get `ku` and `tku` running on FUZIX on the Tang Nano 20K ([nano6809](https://github.com/jl1nie/nano6809)). They start with small things, one after another, so that you can tell where it stopped. Its programs `nano6809` and `nano6809-cli` were called `tn20k-gui` and `tn20k` before.

What "should appear" here was checked in an environment that imitates the calls of FUZIX; sizes change a little from version to version. On the board, both `ku` and `tku` run from the single disk with `ku` on it ([DEMO.md](DEMO.md)) (27 December 2026).

## What was checked in the documents

The source of the Multicomp09 version of FUZIX (776bfc9) and the documents of nano6809 were read and compared with what ku assumes.

| | Result |
|---|---|
| Form of executables, from `$0100` to `$E000` | Fits |
| Numbers of the calls and how values are passed, `fork`, `execve`, `pipe` | Fits |
| Reading a folder with `read` (F3 in `tku`) | Works |
| The screen (reverse, moving part of the lines, frames of code page 437) | HDMI and the app `nano6809` fit. In the command `tn20k` up to v0.1.4 the frames become `?` |
| Ctrl+F9, Alt+F5 | `tn20k` and `tn20k-gui` from before 27 December 2026 do not send them. Use F4 and F12 |
| Ctrl+arrows, Ctrl+Home, Ctrl+End | `nano6809` sends them as the keys without Ctrl. Use `^A` `^F`, `^Q R` `^Q C` |
| Ctrl+V | Pastes in `nano6809`. Use Ins to switch between overwriting and inserting |
| Delete | Sends 127. With FUZIX's initial setting (`erase` is `^H`) it works as it is |

One thing about reading keys is a concern. This kernel takes in one byte per 20-millisecond interrupt. An arrow is 3 bytes, so holding one down gives about 16 per second at most, and it may go on moving for a while after it is released.

## 1. Make a disk

It goes on a second disk (`/dev/hda2`). FUZIX mounts that at `/usr/games` when it starts, so neither the kernel nor the first disk has to change. Do this on Linux or WSL.

The tools that make FUZIX disks are in `fuzix6809-source.tar.gz`, in the releases of `nano6809`.

```
tar xzf fuzix6809-source.tar.gz
make -C fuzix6809-source/Standalone mkfs ucp fsck
```

In the folder of `turboku`, prepare what goes on it.

```
cargo build --release
ku=$PWD/target/release/ku
$ku kit kit
(cd tku && $ku build --size --no-inline)
$ku build --target fuzix examples/hello.ku -o hello
```

Save the following as `mkdisk.sh` and run it in the same folder, as in `sh mkdisk.sh ku.img ../fuzix6809-source/Standalone`. The second argument is where the tools made above are.

```
set -e
img=$1
tools=$2
# copy a local folder to the disk under a name
tree() {
    (cd $1 && find . -type d ! -path '*/build*') | sed "s|^\.|mkdir /$2|"
    (cd $1 && find . -type f ! -path '*/build/*') | sed 's|^\./||' | while read f; do
        echo "cd /$2/$f" | sed 's|/[^/]*$||'
        echo "bget $1/$f"
    done
}
prog() {
    echo "cd $2"
    echo "bget $1"
    echo "chmod 0755 $(basename $1)"
}
$tools/mkfs -X $img 32 8192
{
    tree kit kit
    for p in ku ku-lex ku-parse ku-borrow ku-lower ku-opt ku-gen ku-gen2 ku-cache ku-link ku-list ku-pack ku-debug; do echo "cd /kit"; echo "chmod 0755 $p"; done
    prog kit/ku /
    prog tku/build/tku /
    prog hello /
    echo "mkdir /demo"
    echo "cd /demo"
    echo "bget examples/hello.ku"
    echo "mkdir /src"
    tree tku src/tku
    tree self src/self
    echo "exit"
} > $img.txt
$tools/ucp $img < $img.txt
$tools/fsck $img
```

If `fsck` ends without repairing anything, the disk is ready.

## 2. Start

In `nano6809`, start with `fuzix6809-system.img` and with `ku.img` as the second disk. Log in as `root`. If `ls /usr/games` shows `ku`, `tku`, `hello`, `kit`, `demo` and `src`, it is mounted.

If they are not there, type `mount /dev/hda2 /usr/games`.

## 3. Try the small things first

Go on to each one only when the one before it works.

**1. A program compiled on the PC**

```
/usr/games/hello
```

After `Hello, 6809!` come a greatest common divisor, the position of a letter and two areas (`21`, `2`, `42`, `75`), one per line with a description. This shows that the form of the executable and the basics of the calls are right.

**2. Compile on FUZIX**

```
cd /usr/games/demo
/usr/games/ku -L /usr/games/kit -o hello0 hello.ku
./hello0
```

One line starting with `686 bytes` appears, and `./hello0` writes the same as 1. The stages run one after another, each taking the place of the last, so this tests `execve` and file reading and writing widely.

**3. The optimizing stages**

```
/usr/games/ku -O1 -L /usr/games/kit -o hello1 hello.ku
/usr/games/ku -O2 -L /usr/games/kit -o hello2 hello.ku
```

`683 bytes` and `623 bytes`. `-O2` also makes `hello2.o`. Type the same again and it says `... functions are as before`: the earlier result is used.

**4. A project**

```
cd /usr/games/src/self/link
/usr/games/ku -L /usr/games/kit
```

It says `8960 bytes` and makes `build/ku-link`. You have compiled the last stage of the compiler on the board.

**5. TurboKu**

```
cd /usr/games/demo
/usr/games/tku -L /usr/games/kit hello.ku
```

1. Do the frames and characters appear without being garbled?
2. Do the arrows, PgDn, BackSpace and Delete do what you expect?
3. Compile with F9 and run with F4. A key brings the screen back.
4. Make a mistake on purpose and press F9. Does it jump to that line?
5. Can you move between folders in F3?
6. End with Alt+X. Can you type normally in the shell?

**6. Move it to where it will be used** (once everything so far works)

```
mkdir /usr/lib/ku
mkdir /usr/lib/ku/lib /usr/lib/ku/heads
cp /usr/games/kit/ku* /usr/games/kit/parts /usr/games/kit/code /usr/games/kit/facts /usr/lib/ku
cp /usr/games/kit/lib/* /usr/lib/ku/lib
cp /usr/games/kit/heads/* /usr/lib/ku/heads
cp /usr/games/ku /usr/games/tku /usr/bin
sync
```

Now `ku` and `tku` alone work in any folder, and the second disk is no longer needed.

To end, type `reboot`, and stop after `CamelForth` appears.

## 4. When it stops

| What appears or happens | Likely reason |
|---|---|
| `hello` gives `exec format error` or `not found` | It was damaged when copied to the disk, or the `chmod` is missing. Look at the size (621 bytes) and the `x` with `ls -l` |
| `cannot start the next stage` | The folder for `-L` is wrong, or the programs in `kit` have no `x` |
| `out of memory by` | The kernel refused to extend the memory. Note the number and which step it was |
| `cannot open a file` | A place that cannot be written. See with `mount` whether `/usr/games` is mounted read-only |
| `tku needs a terminal` | The settings of the terminal cannot be read. See whether `stty` works |
| The screen is garbled | Are you looking at `nano6809` or HDMI? Note the key pressed just before |
| Back in the shell, what you type is not visible | `tku` ended halfway and the settings were not put back. Type `stty sane` even though you cannot see it |
| It goes silent in the middle | `nano6809-cli`, and `--fpga` of rs6809, show the address where it is stopped |

When it stops, three things are enough to follow it in the imitated environment: the number of the step, what appeared, and the commit from which the `ku.img` was made.

## 5. A new version, in one command

`demo/board/make.sh` makes a second disk with a new `ku` and `tku` that tries them by itself. The first disk stays as it is.

```
cargo build --release
sh demo/self.sh kit
sh demo/board/make.sh kit ../fuzix6809-source/Standalone ku-check.img
```

In `nano6809` choose it as the second disk and start FUZIX. Log in as `root`, then:

```
# sh /usr/games/check
```

It compiles `sieve.ku` with `-O0` and with `-O2`, a program with what is new, and one with a mistake, and compares what comes out. For the sieve it also says how long that took by the clock, and more than ten seconds is wrong. All of it takes about 30 seconds. The last line is `=== all ok`, or it names those that are wrong, with what they should have written above it. With `/usr/games/tku -L /usr/games/kit /usr/games/check.d/sieve.ku` you can try the new TurboKu too.
