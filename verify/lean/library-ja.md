# 標準ライブラリの一覧と約束

`rebuild` の 2757de0。11ファイル、関数111個(公開98)、型9つ。約束は `Library.lean`、下の表は `library/library.py` がソースから作った。ソースの関数の形が変わるか、`unsafe` を使う物が増えると、道具が止まって名前を言う。

ライブラリに、公開のイテレータの型は無い。鎖の段(`map` `filter` `enumerate` `zip` `rev` `step_by` `follow`)と終わり(`sum` `count` `fold` `any` `all` `find` `position`)、リストの `push` `pop` `clear`、`replace` `min` `max` `abs` `panic` `assert` は、言語が知っている物なので、定義の担当の側。`print` と `format` は、`fmt` と `con.write` の呼び出しに直されるので、下の表の物だけで足りる。

## 1. 3つに分かれる

| 扱い | 数 | 何をするか |
|---|---|---|
| モデルを通す | 56 | `unsafe` が無い。普通のプログラムと同じ。約束は書かない |
| 約束(中で `unsafe` を使う) | 44 | `Library.lean` の `promises` |
| 約束(自分では使わないが、使う物に番地を渡す) | 11 | `rooms`(ノードの場所をくれる `take` と `keep`)と `through`(下) |

**約束の形。** `pre` は、呼ぶ側が守る事。残りは、呼ぶ側が頼ってよい事: どの引数の先の数が変わりうるか、結果がどんな値か、止まりうるか。**それ以外は何も変わらない**、も約束の一部。`Promise.run` は、約束が許す一番悪い事をする1歩で、機械の「呼び出し」の代わりに置ける。証明した事は1つ: `fills_only`(書くために渡した物の、中の数しか変わらない。消える物も、別の種類になる物も無い)。

**普通のファイルから呼べる物は、`pre` が空。** 普通のファイルには何も頼めないため。`#guard` で確かめている。

## 2. 見つけた事

どれも、いま普通のファイルからメモリを壊せる形ではない。

1. **`unsafe fn` にすべき、公開でない関数が3つある。** `mem.bytes`(ポインタ2つと長さ)、`names.look`(ポインタ)、`os.named`(番地2つ)。どれも呼ぶ側に頼み事があるのに、印が無い。そのため `mem.copy`、`mem.move`、`os.stat` など9つは、`unsafe` を1つも書かずに、引数の先を書いている。3つに `unsafe` を付ければ、呼ぶ所に `unsafe { }` が付いて、「`unsafe` が無ければモデルを通すだけでよい」が本当になる。今は、この9つにも約束を書いた。
2. **書くのに `&` で渡している所が12か所ある。** `os.sys(7, 0, (&c) as usize, 1)` のように、システムが書き込む変数を、読むだけの `&` で渡す。`con.getc`、`os.lseek`、`os.kind`、`os.ticks`、`proc.begin`(2つ)、`proc.wait`、`tty.start`、`tty.take`、`tty.read` と `os.read` と `proc.read` の `&to[0]`。コンパイラは「見ただけ」と見る。書く先は、自分の変数か、外から見えないグローバルか、`[]mut` で受けた物だけなので、今は壊れない。`&mut` と書けば、出来事にも「変える」と出て、約束と機械で照らせる。
3. **説明書の見本が、`arena.new` の前提を守っていない。** `pub fn start() { nodes = arena.new(&mut room) }` は、普通のファイルから2度呼べる。2度目で、前のノードの上に新しいノードが作られる(動かして確かめた: `1` が `7` に見える)。28章の「検査できないもの」にある事。機械の側は、アリーナが丸ごと書かれたら、そのノードを消す形になっていて、合っている。
4. `os.memory(0)` はスタックの場所までくれるはずだが、FUZIXが、スタックから512バイト以内は断る。

## 3. 前に見つかった穴を、約束で防げるか

| 穴 | 約束では | |
|---|---|---|
| `str.from`(v0.2.0、どのファイルからも呼べた) | 前提 `zero`(終わりの0がある)がある。普通の関数だと `#guard` で落ちる。`example` で示した | 防げる |
| `arena.mark`、`arena.new` をどのファイルからも呼べた | 前提 `outlives`、`alone` がある。同じく落ちる | 防げる |
| 関数の表や、渡したクロージャの中で、印を作る、終わらせる | 約束は `prim := .back` と言うだけ。どこから呼ばれるかは、判断の側 | 約束の仕事ではない |
| 印を受け取って返す、`Option` に入れる | 同じ | 約束の仕事ではない |
| `os.close` などの、持ち主の片付け | 結果は `own`。中の数だけ | 関係しない |

## 4. 約束が中身と合うかの確かめ方

| | 方法 | どこまでした |
|---|---|---|
| 1 | **形と `unsafe` の有無を、ソースと照らす**(`library.py`) | した。全部合う |
| 2 | **コンパイラが見た読み書きと、約束を照らす。** 判断の途中で、関数ごとに「引数の先を読む、書く」「グローバルを替える」を印字し、表に入れた。約束より多ければ約束が間違い。約束の方が多い物は、`unsafe` の中で起きる事で、表に「コンパイラには見えない」と出る | した。約束より多い物は無い。見えない物は表のとおり |
| 3 | **`unsafe` の中を、1行ずつ読む。** 番地と長さが、受け取った物の中に収まるか | 44個を読んだ。`Mode` は20バイト、`Stat` は34バイトで、システムが書く数と同じ |
| 4 | **端の値で動かし、周りが変わらない事を見る** | `mem.copy` と `mem.move` は、12バイトの中の全部の組(1,107通り、重なる物も)で、1つずつ写すのと同じ。`os.execv` は、64個と65個、494バイトの両側で、`E2BIG` の境目が合い、隣の変数は変わらない。残りは5で見る |
| 5 | **メモリ全体を、呼び出しの前と後で比べる。** エミュレーターで、約束に無い番地(スタックの使う所と、`own` に書いたグローバルを除く)が変わったら落とす。約束の表から、呼び出しの例を作れる | まだ。作り方だけ |
| 6 | **システムの呼び出し。** `system` に、番号ごとに、どの番地を何バイト読む、書くかを書いた。エミュレーターのFUZIX(`src/fuzix.rs`)と、ライブラリの呼び出し全部を、読んで照らした | 合う。**本物のFUZIXとOS-9の核は見ていない**。約束の外側の前提として残る |
| 7 | **中身を証明する。** `mem.bytes` と `os.execv` の番地の計算は小さいので、Leanに写せる | まだ |

まだ見ていない物: `os.s`、`start.s`、`panic.s` と、OS-9の `kur.s` の機械語。`sys` の約束は、これらが正しい事を前提にしている。

## 5. 定義の担当へ

- `Prim.outside` は、結果の値を1つ返すだけで、引数の先を書かない。`os.read(&f, &mut buf)` が書くのを見落とす。`Fun` に「約束の1歩」(`List Val → St → Got (Val × St)`)を1つ持たせて、`Promise.run` を入れられる形にしてほしい。
- `Out.make` は、印とアリーナの番号の付け方を、今の `Make.mark` に合わせていない所があるかもしれない。`take` `keep` `mark` `kept` `back` `forget` は、`Prim` の側に任せ、`Library.lean` では名前だけを持つ。

## 6. 表

「読む」「書く」は、引数の先か、グローバル。コンパイラが見た物から出した。基板用の `con` は、別の環境なので、読み書きは空のまま。

### `lib/arena.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `Arena` | `struct Arena { low: usize, high: usize }` | | | | |  | 型 |
| `new` | `unsafe fn new(room: []mut u8) -> Arena` |  |  |  |  | `unsafe fn` | 約束 |
| `left` | `fn left(a: &Arena) -> usize` | a |  |  |  |  | モデルを通す |
| `take` | `fn take(a: &mut Arena, n: usize) -> *u8` |  | a |  |  |  | 約束 |
| `keep` | `fn keep(a: &mut Arena, n: usize) -> *u8` |  | a |  |  |  | 約束 |
| `full` | `fn full() -> !` |  |  |  |  |  | モデルを通す |
| `bytes` | `unsafe fn bytes(a: &mut Arena, n: usize) -> []mut u8 from static` |  | a |  | もらったメモリ | `unsafe fn` | 約束 |
| `text` | `unsafe fn text(a: &mut Arena, s: []u8) -> []u8 from static` | s | a |  | もらったメモリ | `unsafe fn` | 約束 |
| `Mark` | `own struct Mark { of: *Arena, was: usize } drop back from unsafe take` | | | | | 持ち主あり | 型 |
| `mark` | `unsafe fn mark(a: &mut Arena) -> Mark` | a |  |  |  | `unsafe fn` | 約束 |
| `back` | `fn back(m: Mark)` |  |  | m |  | 中で使う | 約束 |
| `stay` | `fn stay(m: Mark)` |  |  | m |  |  | モデルを通す |
| `Kept` | `own struct Kept { of: *Arena, was: usize } drop forget from unsafe keep` | | | | | 持ち主あり | 型 |
| `kept` | `unsafe fn kept(a: &mut Arena) -> Kept` | a |  |  |  | `unsafe fn` | 約束 |
| `forget` | `fn forget(k: Kept)` |  |  | k |  | 中で使う | 約束 |

### `lib/fmt.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `shaped` | `fn shaped(from: u8, minus: bool, shape: u16) -> []u8` |  | fmt.room |  | グローバル fmt.room |  | モデルを通す |
| `hex` | `fn hex(n: u8, how: u8) -> u8` |  |  |  |  |  | モデルを通す |
| `digits` | `fn digits(n: u16, shape: u16) -> []u8` |  | fmt.room |  | グローバル fmt.room |  | モデルを通す |
| `long` | `fn long(n: u32, shape: u16) -> []u8` |  | fmt.room |  | グローバル fmt.room |  | モデルを通す |
| `yes` | `fn yes(b: bool) -> []u8` |  |  |  | 固定の文字列 |  | モデルを通す |
| `one` | `fn one(c: u8, wide: u16) -> []u8` |  | fmt.room |  | グローバル fmt.room |  | モデルを通す |
| `fill` | `fn fill(s: []u8, wide: usize) -> []u8` | s | fmt.room |  | 引数、グローバル fmt.room |  | モデルを通す |
| `add` | `fn add(to: []mut u8, at: usize, s: []u8) -> usize` | s | to |  |  |  | モデルを通す |
| `end` | `fn end(to: []mut u8, at: usize) -> []u8` |  | to |  | 引数 |  | モデルを通す |

### `lib/mem.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `bytes` | `fn bytes(to: *u8, from: *u8, n: usize)` |  |  |  |  | 中で使う | 約束 |
| `copy` | `fn copy(to: []mut u8, from: []u8)` | from | to(コンパイラには見えない) |  |  |  | 約束 |
| `fill` | `fn fill(to: []mut u8, x: u8)` |  | to |  |  |  | モデルを通す |
| `move` | `fn move(all: []mut u8, to: usize, from: usize, n: usize)` |  | all(コンパイラには見えない) |  |  |  | 約束 |

### `lib/names.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `Name` | `struct Name { next: Option<*Name>, value: u16, text: []u8 }` | | | | |  | 型 |
| `Names` | `struct Names { heads: []mut Option<*Name>, room: arena.Arena }` | | | | |  | 型 |
| `new` | `unsafe fn new(heads: []mut Option<*Name>, room: arena.Arena) -> Names` |  | heads |  |  | `unsafe fn` | 約束 |
| `place` | `fn place(t: &Names, s: []u8) -> *Option<*Name>` | s, t |  |  |  |  | モデルを通す |
| `look` | `fn look(first: Option<*Name>, s: []u8) -> Option<*Name>` |  |  |  |  | 中で使う | 約束 |
| `find` | `unsafe fn find(t: &Names, s: []u8) -> Option<*Name>` | t |  |  |  | `unsafe fn` | 約束 |
| `put` | `unsafe fn put(t: &mut Names, s: []u8) -> Option<*Name>` |  | t |  |  | `unsafe fn` | 約束 |

### `lib/str.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `eq` | `fn eq(a: []u8, b: []u8) -> bool` | a, b |  |  |  |  | モデルを通す |
| `starts` | `fn starts(s: []u8, with: []u8) -> bool` | s |  |  |  |  | モデルを通す |
| `find` | `fn find(s: []u8, c: u8) -> Option<usize>` | s |  |  |  |  | モデルを通す |
| `until` | `fn until(s: []u8, c: u8) -> []u8` | s |  |  | 引数 |  | モデルを通す |
| `from` | `unsafe fn from(p: *u8) -> []u8` |  |  |  | もらったメモリ | `unsafe fn` | 約束 |
| `number` | `fn number(s: []u8) -> Option<u16>` | s |  |  |  |  | モデルを通す |

### `targets/fuzix/con.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `write` | `fn write(s: []u8)` |  |  |  |  | 中で使う | 約束 |
| `putc` | `fn putc(c: u8)` |  |  |  |  | 中で使う | 約束 |
| `getc` | `fn getc() -> Option<u8>` |  |  |  |  | 中で使う | 約束 |
| `putn` | `fn putn(n: u16)` |  |  |  |  |  | モデルを通す |
| `puthex` | `fn puthex(n: u16)` |  |  |  |  |  | モデルを通す |
| `failed` | `fn failed(text: []u8, code: u16) -> u8` |  |  |  |  |  | モデルを通す |

### `targets/fuzix/os.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `sys` | `unsafe extern fn sys(call: u16, a: usize, b: usize, c: usize) -> Result<usize, u8>` |  |  |  |  | `unsafe fn` | 約束 |
| `File` | `own struct File { fd: u8 } drop close` | | | | | 持ち主あり | 型 |
| `named` | `fn named(call: u16, name: []u8, b: usize, c: usize) -> Result<usize, u8>` | name |  |  |  | 中で使う | 約束 |
| `open` | `fn open(name: []u8, how: u16) -> Result<File, u8>` |  |  |  |  |  | 約束 |
| `creat` | `fn creat(name: []u8) -> Result<File, u8>` |  |  |  |  |  | モデルを通す |
| `stdin` | `fn stdin() -> File` |  |  |  |  |  | モデルを通す |
| `stdout` | `fn stdout() -> File` |  |  |  |  |  | モデルを通す |
| `stderr` | `fn stderr() -> File` |  |  |  |  |  | モデルを通す |
| `read` | `fn read(f: &File, to: []mut u8) -> Result<usize, u8>` | f | to(コンパイラには見えない) |  |  | 中で使う | 約束 |
| `write` | `fn write(f: &File, from: []u8) -> Result<usize, u8>` | f |  |  |  | 中で使う | 約束 |
| `lseek` | `fn lseek(f: &File, at: i32, base: u16) -> Result<u32, u8>` | f |  |  |  | 中で使う | 約束 |
| `dup` | `fn dup(f: &File) -> Result<File, u8>` | f |  |  |  | 中で使う | 約束 |
| `dup2` | `fn dup2(f: &File, to: &File) -> Result<usize, u8>` | f, to |  |  |  | 中で使う | 約束 |
| `redirect` | `fn redirect(f: &File) -> Result<File, u8>` | f |  |  |  |  | モデルを通す |
| `close` | `fn close(f: File) -> Result<usize, u8>` |  |  | f |  | 中で使う | 約束 |
| `unlink` | `fn unlink(name: []u8) -> Result<usize, u8>` |  |  |  |  |  | 約束 |
| `rename` | `fn rename(from: []u8, to: []u8) -> Result<usize, u8>` | to |  |  |  |  | 約束 |
| `chmod` | `fn chmod(name: []u8, mode: u16) -> Result<usize, u8>` |  |  |  |  |  | 約束 |
| `Stat` | `struct Stat {` | | | | |  | 型 |
| `stat` | `fn stat(name: []u8, s: &mut Stat) -> Result<usize, u8>` |  | s(コンパイラには見えない) |  |  |  | 約束 |
| `kind` | `fn kind(name: []u8) -> u16` |  |  |  |  |  | 約束 |
| `is_there` | `fn is_there(name: []u8) -> bool` |  |  |  |  |  | モデルを通す |
| `is_folder` | `fn is_folder(name: []u8) -> bool` |  |  |  |  |  | モデルを通す |
| `mkdir` | `fn mkdir(name: []u8, mode: u16) -> Result<usize, u8>` |  |  |  |  |  | 約束 |
| `readdir` | `fn readdir(d: &File, to: &mut [NAME]u8) -> Result<[]u8, u8> from to` | d | to |  | fromは to |  | モデルを通す |
| `memory` | `fn memory(keep: usize) -> []mut u8` |  |  |  | もらったメモリ | 中で使う | 約束 |
| `ticks` | `fn ticks() -> u32` |  |  |  |  | 中で使う | 約束 |
| `getpid` | `fn getpid() -> u16` |  |  |  |  | 中で使う | 約束 |
| `execv` | `fn execv(name: []u8, args: [][]u8) -> Result<usize, u8>` | args |  |  |  | 中で使う | 約束 |
| `exit` | `fn exit(code: u8) -> !` |  |  |  |  | 中で使う | 約束 |
| `strerror` | `fn strerror(e: u8) -> []u8` |  |  |  | 固定の文字列 |  | モデルを通す |

### `targets/fuzix/proc.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `Child` | `own struct Child { id: u16, from: u8, to: u8 } drop wait` | | | | | 持ち主あり | 型 |
| `End` | `struct End { code: u8, signal: u8 }` | | | | |  | 型 |
| `close` | `fn close(fd: u16)` |  |  |  |  | 中で使う | 約束 |
| `start` | `fn start(args: [][]u8) -> Result<Child, u8>` |  |  |  |  |  | モデルを通す |
| `listen` | `fn listen(args: [][]u8) -> Result<Child, u8>` |  |  |  |  |  | モデルを通す |
| `guide` | `fn guide(args: [][]u8) -> Result<Child, u8>` |  |  |  |  |  | モデルを通す |
| `begin` | `fn begin(args: [][]u8, listens: bool, tells: bool) -> Result<Child, u8>` | args |  |  |  | 中で使う | 約束 |
| `read` | `fn read(c: &Child, to: []mut u8) -> Result<usize, u8>` | c | to(コンパイラには見えない) |  |  | 中で使う | 約束 |
| `tell` | `fn tell(c: &Child, s: []u8)` | c |  |  |  | 中で使う | 約束 |
| `wait` | `fn wait(c: Child) -> End` |  |  | c |  | 中で使う | 約束 |
| `stops` | `fn stops(yes: bool)` |  |  |  |  | 中で使う | 約束 |

### `targets/fuzix/term.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `flush` | `fn flush()` |  | term.n |  |  |  | モデルを通す |
| `putc` | `fn putc(c: u8)` |  | term.buf, term.n |  |  |  | モデルを通す |
| `write` | `fn write(s: []u8)` | s | term.buf, term.n |  |  |  | モデルを通す |
| `number` | `fn number(k: u8)` |  | term.buf, term.n |  |  |  | モデルを通す |
| `go` | `fn go(row: u8, col: u8)` |  | term.buf, term.n |  |  |  | モデルを通す |
| `reverse` | `fn reverse(yes: bool)` |  | term.buf, term.n, term.on |  |  |  | モデルを通す |
| `clear` | `fn clear()` |  | term.buf, term.n, term.on |  |  |  | モデルを通す |
| `scroll` | `fn scroll(top: u8, end: u8, up: bool)` |  | term.buf, term.n |  |  |  | モデルを通す |
| `times` | `fn times(c: u8, k: u8)` |  | term.buf, term.n |  |  |  | モデルを通す |
| `begin` | `fn begin()` |  | term.buf, term.n, term.on |  |  |  | モデルを通す |
| `end` | `fn end()` |  | term.buf, term.n, term.on |  |  |  | モデルを通す |
| `more` | `fn more() -> bool` |  | term.from, term.to |  |  |  | モデルを通す |
| `byte` | `fn byte() -> u16` |  | term.from, term.keys, term.to |  |  |  | モデルを通す |
| `key` | `fn key() -> u16` |  | term.from, term.keys, term.n, term.to |  |  |  | モデルを通す |
| `named` | `fn named(last: u8, k: u8) -> u16` |  |  |  |  |  | モデルを通す |

### `targets/fuzix/tty.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `Mode` | `struct Mode { iflag: u16, oflag: u16, cflag: u16, lflag: u16, c: [12]u8 }` | | | | |  | 型 |
| `start` | `fn start() -> Result<usize, u8>` |  | tty.ours, first, ours(コンパイラには見えない) |  |  | 中で使う | 約束 |
| `erase` | `fn erase() -> u8` |  |  |  |  |  | モデルを通す |
| `raw` | `fn raw()` |  |  |  |  | 中で使う | 約束 |
| `normal` | `fn normal()` |  |  |  |  | 中で使う | 約束 |
| `take` | `fn take()` |  | theirs(コンパイラには見えない) |  |  | 中で使う | 約束 |
| `give` | `fn give()` |  |  |  |  | 中で使う | 約束 |
| `lend` | `fn lend()` |  | tty.theirs |  |  |  | モデルを通す |
| `waits` | `fn waits(yes: bool)` |  | tty.ours |  |  |  | モデルを通す |
| `read` | `fn read(to: []mut u8) -> Result<usize, u8>` |  | to(コンパイラには見えない) |  |  | 中で使う | 約束 |
| `write` | `fn write(s: []u8)` | s |  |  |  | 中で使う | 約束 |

### `targets/multicomp/con.ku`

| 名前 | 形 | 読む | 書く | 終わらせる | 結果の参照の元 | `unsafe` | 扱い |
|---|---|---|---|---|---|---|---|
| `putc` | `fn putc(c: u8)` |  |  |  |  | 中で使う | 約束 |
| `getc` | `fn getc() -> Option<u8>` |  |  |  |  | 中で使う | 約束 |
| `write` | `fn write(s: []u8)` |  |  |  |  |  | モデルを通す |
| `putn` | `fn putn(n: u16)` |  |  |  |  |  | モデルを通す |
| `puthex` | `fn puthex(n: u16)` |  |  |  |  |  | モデルを通す |
| `failed` | `fn failed(text: []u8, code: u16) -> u8` |  |  |  |  |  | モデルを通す |
