# ku 標準ライブラリ

[English](../../LIBRARY.md)

標準ライブラリはkuで書いた普通のファイルで、言語仕様の一部ではない。`str` や `mem` など `lib/` にあるものは、どの環境でも使える。`os` や `proc` などは、`targets/` の中に環境ごとに用意している。

章番号は話題ごとに付けてあり、`SPEC.md` から分割したほかの文書と共通。同じ話題には同じ番号を使う。この文書にない番号の話題は、ほかの文書にある（`SPEC.md` の索引を参照）。

## 18. 文字列、メモリ、名前表

`use` で読み込む。同じ名前のファイルを自分で用意すると、そちらが優先される。**使わない関数は、実行ファイルに入らない。**

| ファイル | 内容 |
|---|---|
| `str` | `eq` `starts` `find` `number`（文字列から数値への変換）、`until`（指定したバイトの手前まで。なければ全体。`str.until(&name, 0)` で、配列に入った0終端の文字列を取り出せる）、`from`（0で終わる文字列からスライスを作る） |
| `mem` | `copy`（領域が重なっていてもよい）、`fill`、`move`（1つの配列の中で写す。範囲の外なら止まる） |
| `arena` | まとめて捨てられるメモリ領域。ノードも置ける（28章）。`new` `left`、すぐ捨てるもの用の `take` `bytes` と `mark` `back` `stay`、残すもの用の `keep` `text` と `kept` `forget` |
| `names` | 名前から数値を引く表。`new` `find` `put` |

ほかの標準ライブラリも含めた一覧は、24章にある。

### `arena`

`arena` は、可変長配列や、個別のメモリ解放の代わりに使う。アリーナは、たとえば役割ごとに、いくつでも作れる。アリーナはグローバル変数にして、使うメモリを最初に渡す。**ノードをどのアリーナに置くかは、型ごとに決まる。** `new` の後ろに、そのアリーナからメモリを取る1行の関数を書く。この部分は、`unsafe` で始まる小さなファイルに分ける。ほかのファイルに `unsafe` は要らないが、印を使う所では、下に書いたことを守る。

```
// trees.ku
unsafe
use arena
var nodes: arena.Arena
var room: [1000]u8
pub fn start() { nodes = arena.new(&mut room) }     // 空きメモリ全部なら os.memory(1024)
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
        let nodes = trees.mark()         // これ以降に確保したものは、この値と一緒に消える
        let l = Some(new Node(1, None))
        ...
    }                                    // 毎回、ここで捨てられる
}
```

アリーナを増やすには、`var texts: arena.Arena` と `pub fn text(n: usize) -> *u8 { return arena.take(&mut texts, n) }` の2行を足す。同じ型のノードは、すべて同じアリーナに置かれる。

**`arena.mark(&mut nodes)` は所有型の値（13章）を返し、その値がなくなると、それ以降にそのアリーナから確保したメモリがまとめて戻る。** ブロックの終わりだけでなく、途中の `return`、`break`、`continue`、`?` でも戻るので、戻し忘れがない。値は必ず変数で受け取る。受け取らないと、その場で消える。印は自分のアリーナを覚えているので、ほかのアリーナには影響しない。もっと早く戻すには `back(m)` を呼ぶ。`stay(m)` は、メモリを戻さずに印だけを手放す。うまくいった試行の結果を残すときに使う。

```
let m = trees.mark()
let e = parse(&t)
if good(e) { arena.stay(m) }        // それ以外では、全部捨てる
```

1つのアリーナは両端から使える。残すものとすぐ捨てるものが同じ領域を分け合うので、それぞれのサイズを決めなくて済む。

| | 末尾から：すぐ捨てるもの | 先頭から：残すもの |
|---|---|---|
| バイト（`new` の後ろの関数用） | `take(&mut a, n)` | `keep(&mut a, n)` |
| スライス | `bytes(&mut a, n)`（初期化されていない） | `text(&mut a, s)`（文字列のコピー） |
| 戻す | `mark(&mut a)`、`back(m)`、`stay(m)` | `kept(&mut a)`、`forget(k)` |

`left(&a)` は空きのバイト数を返す。足りないときは「out of memory in the arena」と表示して止まる。`new` でメモリを渡す前のアリーナは、空きが0バイトになる。`arena.new(arena.bytes(&mut a, 200))` とすれば、アリーナの中に小さいアリーナを作れる。

`new`、`bytes`、`text`、`mark`、`kept` は `unsafe fn`（`LANGUAGE.md` の26章）。呼ぶ側が、次のことを守る。

- メモリを戻した後は、そこにあったものを使ってはいけない。変数にある `Shared` なら、コンパイラがこの誤りを見つける（`LANGUAGE.md` の28章、規則10）。ほかの場所に入れた `Shared` や、バイト列、文字列は見つけられず、そのときそこにある内容が見える。
- `new` に渡すのは、グローバル変数の配列か、OSから受け取った領域。アリーナを使い終わる前に終わる関数の、ローカル変数の配列は渡さない。また、印を、そのアリーナより長く残してはいけない。アリーナがグローバル変数なら、その心配はない。
- 1つのアリーナに印が複数あるときは、変数と同じで、作った順の逆に消える。内側の印を持ったまま、外側の印で戻してはいけない。別々のアリーナの印は、互いに関係しない。

サンプルの `slope` は、式の木を作って微分を計算する。`unsafe` で始まるのは11行の `trees.ku` だけで、`main.ku` には要らない。

### `names`

`names` は、コンパイラの名前表と同じもの。キーは文字列だけなので、型引数なしで書けた。名前と `value`（使う側が決める番号）は、`names.new(&mut heads, arena.new(&mut room))` のように渡した、名前表だけのアリーナに置く。いっぱいになると `put` は `None` を返す。`new` と `put` は、渡されたアリーナに書くので `unsafe fn`。ハッシュ表の配列は使う側が渡し、その要素数は2の累乗にする。

サンプルの `words` は、`lex`（イテレータ）、`names`、`arena`、リストを使って、文中に出てきた単語とその回数を数える。コンパイラの最初のステージを小さくしたような構成になっている。

## 20. OSの呼び出し（FUZIX）

### ファイル

`use os` で使う。`File` は所有型（`drop close`）なので、明示的に閉じなくても、変数のスコープを抜けるときに閉じられる。閉じた後に使うと、コンパイルエラーになる。

```
match os.open("data", os.READ) {
    Ok(f) => {
        match os.read(&f, &mut buf) {
            Ok(n) => con.write(buf[..n])    // 0ならファイルの終わり
            Err(e) => con.write(os.strerror(e))
        }
        let _ = os.close(f)
    }
    Err(e) => return e
}
```

| 名前 | 機能 |
|---|---|
| `open(名前, モード)` | モードは `os.READ`（読み込み）、`os.WRITE`（既存の内容に上書き）、`os.APPEND`（末尾に追記）。`Result<File, u8>` を返す |
| `creat(名前)` | 空の状態で書き込み用に開く。なければ作成する |
| `read(&f, バッファ)` `write(&f, データ)` | スライスで渡す。読み書きしたバイト数を返す |
| `lseek(&f, 位置, 起点)` | 起点は `os.SEEK_SET`（先頭）、`os.SEEK_CUR`（現在位置）、`os.SEEK_END`（末尾）。先頭から数えた新しい位置を返す（32ビット） |
| `close(f)` `unlink(名前)` `rename(前, 後)` | 閉じる、削除する、名前を変更する |
| `stat(名前, &mut s)` | `os.Stat` に、種類とアクセス権（`mode`）、サイズ（`size`）、時刻などを入れる |
| `is_there(名前)` `is_folder(名前)` | 存在するかどうか、フォルダかどうか。`stat` の簡易版 |
| `chmod(名前, モード)` `mkdir(名前, モード)` | アクセス権を変更する（プログラムなら `0x1ed`）、フォルダを作る（通常は `0x1ff`） |
| `readdir(&d, &mut 名前)` | `open` で開いたフォルダから、中の名前を1つずつ取り出す。`Result<[]u8, u8>` を返し、空の名前なら終わり |
| `sys(番号, a, b, c)` | 番号を指定して、FUZIXのシステムコールを直接呼ぶ。アドレスを数値で渡すので `unsafe fn` |
| `memory(残す量)` | スタック用に指定した量だけ残し、空いているメモリをすべて確保する。スタックがそれより多く要っても止まらず、このメモリを書き換える |
| `stdin()` `stdout()` `stderr()` | 標準入力、標準出力、標準エラー出力。`close` しても、実際には閉じない |
| `dup(&f)` `dup2(&f, &先)` | ファイル記述子を複製する、`先` を同じファイルに向ける |
| `redirect(&f)` | これ以降の標準出力を `f` に切り替える。起動した子プロセスにも適用される。それまでの出力先を `File` で返すので、もう一度渡せば元に戻る |
| `getpid()` | 実行中のプログラムのプロセス番号 |
| `ticks()` | このプログラムがCPUを使った時間。1/50秒単位（`u32`）で、2回の差を取って使う。FUZIXでは、待っている間は数えない。OS-9では時計の時刻 |
| `execv(名前, 引数)` | 実行中のプログラムを、別のプログラムに置き換える。戻ってくるのは失敗したときだけ。`引数` の形式は `proc` と同じ |
| `exit(番号)` | すぐに終了する |
| `strerror(番号)` | エラー番号を短いメッセージに変換する |
| `sys(番号, a, b, c)` | FUZIXのほかのシステムコールを直接呼ぶ |

`close`、`unlink`、`rename`、`chmod`、`stat`、`mkdir`、`dup2`、`execv` と `tty.start` が `Result<usize, u8>` を返すのは、失敗を知らせるためだけで、`Ok` の中の数に意味はない。

関数名と引数は、UNIXのシステムコールに合わせてある。UNIXにないのは `is_there`、`is_folder`、`redirect`、`memory` の4つだけで、よく使う組み合わせを簡単に書けるようにしたもの。

エラーには、OSのエラー番号をそのまま使う。番号はOSごとに違うので、`os.ENOENT`（存在しない）、`os.EACCES`（権限がない）、`os.EEXIST`（すでに存在する）、`os.ENOSPC`（空き容量がない）、`os.ENAMETOOLONG`（名前が長すぎる）の定数と比べる。ファイル名は127バイトまで。

### 子プロセス

`use proc` で使う。`Child` は所有型（`drop wait`）なので、`wait` を呼ばなくても、変数のスコープを抜けるときに子プロセスの終了を待つ。

```
var list: [3]Option<*u8>
list[0] = Some("/bin/ls")
list[1] = Some("-l")
list[2] = None                          // 引数の終わり
let c = proc.listen(&list)? "cannot start ls"
while let Ok(n) = proc.read(&c, &mut buf) && n != 0 { con.write(buf[..n]) }
let e = proc.wait(c)                    // e.code と e.signal
```

| 名前 | 機能 |
|---|---|
| `start(引数)` | 起動する。画面とキーボードは親と共有する。`Result<Child, u8>` を返す |
| `listen(引数)` | 起動し、その標準出力を親が読めるようにする |
| `read(&c, バッファ)` | 子の出力を読む。`Result<usize, u8>` を返し、0なら終わり |
| `wait(c)` | 終了を待つ。`code` は終了コード、`signal` は子を終了させたシグナル（なければ0） |
| `stops(bool)` | Ctrl+Cで、親のプログラムも終了するかどうかを設定する |

プログラムが見つからないときも、`start` と `listen` は成功を返す。その場合、子プロセスが「cannot start it」と表示し、終了コード127で終了する。FUZIXにはメモリを共有するスレッドがないので、スレッドは作れない。`fork` は、`os.sys(32, 0, 0, 0)` で直接呼べる。

### 端末

`tty` は、端末の設定だけを担当する。`start()` で現在の設定を保存し（端末でなければ `Err`）、`raw()` でキーを1つずつ読むモードに切り替え、`normal()` で元に戻す。`read(バッファ)` は入力されたバイト数を返し、0.1〜0.2秒間入力がなければ0を返す。`raw()` の前に `waits(false)` を呼ぶと、まったく待たない。`write(データ)` は画面に出力する。`term` は `tty` を利用した画面制御のライブラリで、`begin()` と `end()` の間で、`go(行, 桁)`、`putc`、`write`、`reverse`、`clear`、`scroll`、`key()` などが使える。TurboKuの画面も、これを使って描いている。ウィンドウの枠と、修飾キーとの組み合わせの名前は、TurboKu側で定義している（`tku/src/frame.ku`、`keys.ku`）。文字コードはコードページ437、キーのコードはxtermに合わせている。

サンプルの `copy.ku` は、512バイトずつファイルをコピーするツール。ヘッダとメッセージを含めて994バイトになる。

## 24. 標準ライブラリの一覧

どれも普通の `.ku` ファイルで、`use` で読み込む。文字列は `[]u8` で受け渡しし、0で終わる `*u8` は、OSとの受け渡しにだけ使う（`str.from` でスライスに変換できる）。失敗は `Result`、値がないことは `Option` で表す。**使った関数だけが、実行ファイルに入る。** 同じ名前のファイルを自分で用意すると、そちらが優先される。

| ファイル | 内容 | 場所 |
|---|---|---|
| `con` | 画面とキーボード。`putc` `write` `putn` `puthex` と、キー入力を待つ `getc`（`Option<u8>` を返し、入力の終わりは `None`） | `targets/` の環境ごとのフォルダ |
| `os` | ファイル、フォルダ、システムコール（20章）。`fuzix` だけ（そのプログラムはOS-9でも動く。`OS9.md`） | `targets/fuzix` |
| `proc` | 子プロセスの起動、出力の読み取り、終了待ち（20章）。`fuzix` だけ（そのプログラムはOS-9でも動く。`OS9.md`） | `targets/fuzix` |
| `tty` `term` | キーを1つずつ読むための端末設定、VT100の画面制御、矢印やファンクションキー（20章）。`fuzix` だけ（そのプログラムはOS-9でも動く。`OS9.md`） | `targets/fuzix` |
| `fmt` | `print` と `format` の内部で使う関数。直接は使わない | `lib/` |
| `str` `mem` `arena` `names` | 文字列、メモリ、まとめて捨てられる領域、名前表（18章） | `lib/` |

`Option`、`Result`、`Error` だけは `use` なしで使える（19章）。
