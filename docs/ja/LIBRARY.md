# ku の標準ライブラリ

[English](../../LIBRARY.md)

ku で書いた普通のファイルで、言語の規則ではない。`str` と `mem` のような `lib/` のものはどの環境でも使え、`os` や `proc` は `targets/` の環境ごとにある。

この文書の章の番号は話題の番号で、`SPEC.md` から分けたほかの文書と共通。同じ話題なら同じ番号になる。飛んでいる番号の話題は、ほかの文書にある（`SPEC.md` の索引）。

## 18. 文字列、メモリ、表

`use` で読む。同じ名前のファイルを自分で置けば、そちらが使われる。**使わない関数は出来上がりに入らない。**

| ファイル | 中身 |
|---|---|
| `str` | `eq` `starts` `find` `number`（文字列から数へ）、`until`（そのバイトの手前まで。なければ全部。`str.until(&name, 0)` は配列に入れた文字列）、`from`（0で終わる文字列から） |
| `mem` | `copy`（重なっていてもよい）、`fill` |
| `arena` | まとめて捨てる領域。`new` `take` `keep`（文字列を写して取っておく）`left`、`mark` と `back` で途中まで戻す |
| `names` | 名前から数を引く表。`new` `find` `put` |

ほかの標準ライブラリも合わせた一覧は24章。

`arena` は、伸びる配列や1つずつの解放の代わり。構文木や型の一覧を積み、関数を1つ訳し終えたら `back` で全部捨てる使い方を考えている。

```
match arena.take(&a, sizeof(Node)) {
    Some(p) => { let n = p as *Node
                 ... }
    None => panic("out of memory")
}
```

`names` は、コンパイラの名前の表そのもの。キーは文字列だけなので、型引数なしで書けた。名前と `value`（使う側の番号）を `arena` に積み、見出しの配列は使う側が渡す。見出しの数は2の累乗にする。

例の `words` は、`lex`（イテレータ）、`names`、`arena`、リストを使って、文中の新しい名前と回数を数える。コンパイラの1段目を小さくしたもの。

## 20. OSの呼び出し（FUZIX）

### ファイル

`use os` で使う。`File` は所有する型（`drop close`）なので、閉じなくても、変数の範囲を抜けるときに閉じる。閉じたあとの使用はコンパイル時にエラーになる。

```
match os.open("data", os.READ) {
    Ok(f) => {
        match os.read(&f, &buf) {
            Ok(n) => con.write(buf[..n])    // 0なら終わり
            Err(e) => con.write(os.strerror(e))
        }
        os.close(f)
    }
    Err(e) => return e
}
```

| 名前 | 働き |
|---|---|
| `open(名前, 開き方)` | 開き方は `os.READ`（読む）、`os.WRITE`（いまある中身に上書きする）、`os.APPEND`（後ろに書き足す）。`Result<File, u8>` を返す |
| `creat(名前)` | 空にして書く。なければ作る |
| `read(&f, 場所)` `write(&f, 中身)` | スライスで渡す。読み書きしたバイト数を返す |
| `lseek(&f, 位置, 起点)` | 起点は `os.SEEK_SET`（先頭）、`os.SEEK_CUR`（いまの場所）、`os.SEEK_END`（終わり）。先頭から数えた新しい位置を返す（32ビット） |
| `close(f)` `unlink(名前)` `rename(前, 後)` | 閉じる、消す、名前を変える |
| `stat(名前, &s)` | `os.Stat` に、種類と許可（`mode`）、大きさ（`size`）、時刻などを入れる |
| `is_there(名前)` `is_folder(名前)` | あるかどうか、フォルダかどうか。`stat` の短い形 |
| `chmod(名前, 許可)` `mkdir(名前, 許可)` | 許可を変える（プログラムなら `0x1ed`）、フォルダを作る（ふつうは `0x1ff`） |
| `readdir(&d, &名前)` | フォルダを `open` で開いて、中の名前を1つずつ取り出す。`Result<[]u8, u8>` で、空の名前が終わり |
| `memory(残す量)` | 空いているメモリを全部もらう。スタックの分だけ残す |
| `stdin()` `stdout()` `stderr()` | 最初から開いている3つ。`close` しても実際には閉じない |
| `dup(&f)` `dup2(&f, &先)` | 同じファイルをもう1つの番号で持つ、`先` をそのファイルにする |
| `redirect(&f)` | このあとの画面への出力を、起動したプログラムの分も含めて `f` へ書く。前の行き先を `File` で返すので、もう一度渡せば元に戻る |
| `getpid()` | このプログラムの番号 |
| `execv(名前, 引数)` | このプログラムを、別のプログラムに入れ替える。できなかったときだけ戻る。`引数` の形は `proc` と同じ |
| `exit(番号)` | その場で終わる |
| `strerror(番号)` | エラーの番号を短い言葉に |
| `sys(番号, a, b, c)` | FUZIXのほかの機能を直接呼ぶ |

名前と引数はUNIXの呼び出しに合わせてある。UNIXにないのは `is_there`、`is_folder`、`redirect`、`memory` の4つだけで、よく使う組み合わせの短い形。

エラーはOSの番号のまま。番号はOSごとに違うので、`os.ENOENT`（ない）、`os.EACCES`（許可がない）、`os.EEXIST`（もうある）、`os.ENOSPC`（いっぱい）、`os.ENAMETOOLONG`（名前が長い）の名前で比べる。ファイル名は127バイトまで。

### ほかのプログラム

`use proc` で使う。`Child` は所有する型（`drop wait`）なので、`wait` を呼ばなければ、変数の範囲を抜けるときに終わりを待つ。

```
var list: [3]Option<*u8>
list[0] = Some("/bin/ls")
list[1] = Some("-l")
list[2] = None                          // 終わりの印
let c = proc.listen(&list)? "cannot start ls"
while let Ok(n) = proc.read(&c, &buf) && n != 0 { con.write(buf[..n]) }
let e = proc.wait(c)                    // e.code と e.signal
```

| 名前 | 働き |
|---|---|
| `start(引数)` | 起動する。画面とキーは一緒に使う。`Result<Child, u8>` |
| `listen(引数)` | 起動し、出力をこちらで読む |
| `read(&c, 場所)` | 出力を読む。`Result<u16, u8>` で、0なら終わり |
| `wait(c)` | 終わりを待つ。`code` は終了コード、`signal` は止めたシグナル（なければ0） |
| `stops(はい・いいえ)` | control-Cでこのプログラムも終わるかどうか |

プログラムが見つからないときも、`start` と `listen` は成功する。子が「cannot start it」と書いて127で終わる。メモリを共有するスレッドは、FUZIXにないので作れない。自分自身を写す `fork` は、`os.sys(32, 0, 0, 0)` で直接呼ぶ。

### 端末

`tty` は設定だけを受け持つ。`start()` で今の設定を覚え（端末がなければ `Err`）、`raw()` でキーごとに読む形にし、`normal()` で元に戻す。`read(場所)` は打たれたバイト数を返し、0.1〜0.2秒なければ0。`write(中身)` は画面に出す。`term` はその上にあり、`begin()` と `end()` の間で、`go(行, 桁)`、`putc`、`write`、`reverse`、`clear`、`scroll`、`key()` などが使える。TurboKuの画面はこれで書いてある。枠と、同時に押すキーの名前はTurboKuのもの（`tku/src/frame.ku`、`keys.ku`）。文字はコードページ437、キーの並びはxtermのもの。

例題の `copy.ku` は、512バイトずつ写す道具。見出しとメッセージを含めて994バイトになる。

## 24. 標準ライブラリの一覧

どれも普通の `.ku` のファイルで、`use` で読む。文章は `[]u8` で受け渡しし、0で終わる `*u8` はOSとの境目だけで使う（`str.from` でスライスになる）。失敗は `Result`、ないことは `Option` で返す。**使った関数だけが出来上がりに入る。** 同じ名前のファイルを自分で置けば、そちらが使われる。

| ファイル | 中身 | 置き場所 |
|---|---|---|
| `con` | 画面とキー。`putc` `write` `putn` `puthex`、キーを待つ `getc`（`Option<u8>` で、入力の終わりは `None`） | `targets/` の環境ごと |
| `os` | ファイル、フォルダ、OSの呼び出し（20章）。`fuzix` だけ | `targets/fuzix` |
| `proc` | ほかのプログラムを起動し、出力を読み、終わりを待つ（20章）。`fuzix` だけ | `targets/fuzix` |
| `tty` `term` | 端末をキーごとに読む設定、VT100の画面、矢印やファンクションキー（20章）。`fuzix` だけ | `targets/fuzix` |
| `fmt` | `print` と `format` の部品。直接は使わない | `lib/` |
| `str` `mem` `arena` `names` | 文字列、メモリ、まとめて捨てる領域、名前の表（18章） | `lib/` |

`Option`、`Result`、`Error` だけは `use` なしで使える（19章）。
