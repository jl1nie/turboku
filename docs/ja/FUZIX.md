# 実機のFUZIXで試す

[English](../../FUZIX.md)

Tang Nano 20K（[nano6809](https://github.com/jl1nie/nano6809)）のFUZIXで `ku` と `tku` を動かすまでの手順。どこで問題が起きたか分かるように、小さいものから順に試す。付属のプログラム `nano6809` と `nano6809-cli` は、以前は `tn20k-gui` と `tn20k` という名前だった。

ここに書いた出力例は、FUZIXのシステムコールをエミュレートする環境で確認したもので、サイズは版によって少し変わる。実機では、`ku` 入りのディスクイメージ（[DEMO.md](DEMO.md)）で、`ku` も `tku` も動作を確認している（2026年12月27日）。

## 事前に資料で確認したこと

FUZIX（776bfc9）のMulticomp09版のソースと、nano6809の資料を読み、kuが前提としている条件と照合した。

| 項目 | 結果 |
|---|---|
| 実行ファイルの形式、使えるアドレス範囲（`$0100` から `$E000` まで） | 一致 |
| システムコールの番号と引数の渡し方、`fork`、`execve`、`pipe` | 一致 |
| `read` によるディレクトリの読み取り（`tku` のF3で使う） | できる |
| 画面（反転表示、部分スクロール、コードページ437の罫線） | HDMIとアプリの `nano6809` では正しく表示される。v0.1.4までのコマンド版 `tn20k` では、罫線が `?` になる |
| Ctrl+F9、Alt+F5 | 2026年12月27日より前の `tn20k` と `tn20k-gui` では送れない。代わりにF4とF12を使う |
| Ctrl+矢印、Ctrl+Home、Ctrl+End | `nano6809` は、Ctrlなしのキーとして送る。代わりに `^A` `^F`、`^Q R` `^Q C` を使う |
| Ctrl+V | `nano6809` では貼り付けになる。上書きと挿入の切り替えには、Insを使う |
| Delete | コード127が送られる。FUZIXの初期設定（`erase` が `^H`）なら、そのまま使える |

キー入力には、1つ懸念がある。このカーネルは、20ミリ秒ごとの割り込みで、キー入力を1バイトずつしか取り込まない。矢印キーは3バイトなので、押し続けたときに処理できるのは毎秒16回ほどが上限で、キーを離したあともカーソルがしばらく動き続ける可能性がある。

## 1. ディスクイメージを作る

2台目のディスク（`/dev/hda2`）として使うイメージを作る。FUZIXは起動時にこれを `/usr/games` にマウントするので、カーネルや1台目のディスクを変更する必要はない。作業はLinuxかWSLで行う。

FUZIXのディスクイメージを作るツールは、`nano6809` のリリースにある `fuzix6809-source.tar.gz` に入っている。

```
tar xzf fuzix6809-source.tar.gz
make -C fuzix6809-source/Standalone mkfs ucp fsck
```

`turboku` のフォルダで、ディスクに入れるファイルを用意する。

```
cargo build --release
ku=$PWD/target/release/ku
$ku kit kit
(cd tku && $ku build --size --no-inline)
$ku build --target fuzix examples/hello.ku -o hello
```

次のスクリプトを `mkdisk.sh` という名前で保存し、同じフォルダで `sh mkdisk.sh ku.img ../fuzix6809-source/Standalone` のように実行する。2番目の引数は、上でビルドしたツールの場所。

```
set -e
img=$1
tools=$2
# 手元のフォルダを、指定した名前でディスクにコピーする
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

`fsck` が何も修正せずに終われば完成。

## 2. 起動する

`nano6809` で、1台目に `fuzix6809-system.img`、2台目に `ku.img` を選んで起動する。`root` でログインし、`ls /usr/games` で `ku`、`tku`、`hello`、`kit`、`demo`、`src` が表示されれば、正しくマウントされている。

表示されないときは、`mount /dev/hda2 /usr/games` を実行する。

## 3. 小さいものから試す

それぞれ、前の手順がうまくいってから次に進む。

**1. PCでコンパイルしたプログラム**

```
/usr/games/hello
```

`Hello, 6809!` に続いて、最大公約数、文字の位置、2つの面積（`21`、`2`、`42`、`75`）が、説明付きで1行ずつ表示される。これで、実行ファイルの形式と基本的なシステムコールが正しいことが分かる。

**2. FUZIX上でのコンパイル**

```
cd /usr/games/demo
/usr/games/ku -L /usr/games/kit -o hello0 hello.ku
./hello0
```

`686 bytes` で始まる行が表示され、`./hello0` の出力は手順1と同じになる。コンパイラは複数のプログラムを順に入れ替えながら動くので、`execve` とファイルの読み書きも同時に確認できる。

**3. 最適化**

```
/usr/games/ku -O1 -L /usr/games/kit -o hello1 hello.ku
/usr/games/ku -O2 -L /usr/games/kit -o hello2 hello.ku
```

`-O1` では `683 bytes`、`-O2` では `623 bytes` のように表示される。`-O2` では `hello2.o` もできる。同じコマンドをもう一度実行すると `... functions are as before` と表示され、前回のコンパイル結果が再利用される。

**4. プロジェクト**

```
cd /usr/games/src/self/link
/usr/games/ku -L /usr/games/kit
```

`8960 bytes` のように表示され、`build/ku-link` ができる。これで、コンパイラの最後のステージを実機でビルドできたことになる。

**5. TurboKu**

```
cd /usr/games/demo
/usr/games/tku -L /usr/games/kit hello.ku
```

1. 枠と文字が正しく表示されるか。
2. 矢印、PgDn、BackSpace、Deleteが正しく動作するか。
3. F9でコンパイルし、F4で実行できるか。何かキーを押すと、編集画面に戻るか。
4. わざとエラーを1つ作ってF9を押すと、その行に移動するか。
5. F3でフォルダを移動できるか。
6. Alt+Xで終了したあと、シェルで普通に入力できるか。

**6. 標準の場所へのインストール**（ここまで動いてから行う）

```
mkdir /usr/lib/ku
mkdir /usr/lib/ku/lib /usr/lib/ku/heads
cp /usr/games/kit/ku* /usr/games/kit/parts /usr/games/kit/code /usr/games/kit/facts /usr/lib/ku
cp /usr/games/kit/lib/* /usr/lib/ku/lib
cp /usr/games/kit/heads/* /usr/lib/ku/heads
cp /usr/games/ku /usr/games/tku /usr/bin
sync
```

これで、どのフォルダからでも `ku` と `tku` だけで起動できる。2台目のディスクも不要になる。

終了するときは、`reboot` を実行し、`CamelForth` と表示されてから止める。

## 4. うまくいかないとき

| 表示や症状 | 考えられる原因と対処 |
|---|---|
| `hello` の実行で `exec format error` や `not found` と出る | コピー中にファイルが壊れたか、`chmod` を忘れている。`ls -l` で、サイズ（621バイト）と実行権限（`x`）を確認する |
| `cannot start the next stage` | `-L` に指定した場所が違うか、`kit` のプログラムに実行権限がない |
| `out of memory by` | カーネルがメモリの拡張を拒否した。表示された数字と、どの手順で起きたかを記録する |
| `cannot open a file` | 書き込めない場所を使っている。`mount` で、`/usr/games` が読み取り専用になっていないか確認する |
| `tku needs a terminal` | 端末の設定を取得できない。`stty` が動くか確認する |
| 画面が乱れる | `nano6809` かHDMIで表示しているか確認する。乱れる直前に押したキーを記録する |
| シェルに戻ったあと、入力した文字が見えない | `tku` が異常終了し、端末の設定が元に戻っていない。見えないまま `stty sane` と入力する |
| 何も表示されずに止まる | `nano6809-cli` とrs6809の `--fpga` で、停止しているアドレスを調べられる |

問題が起きたときは、手順の番号、表示された文字、`ku.img` を作ったときのコミットの3つを記録しておけば、エミュレータで同じ状況を再現して調べられる。

## 5. 新しい版を、1つのコマンドで確かめる

`demo/board/make.sh` は、新しい `ku` と `tku` の入った2台目のディスクを作る。1台目のディスクは変わらない。

```
cargo build --release
sh demo/self.sh kit
sh demo/board/make.sh kit ../fuzix6809-source/Standalone ku-check.img
```

`nano6809` で2台目のディスクに選び、FUZIXを起動する。`root` でログインしてから、次を実行する。

```
# sh /usr/games/check
```

`sieve.ku` を `-O0` と `-O2` で、新しい書き方を使うプログラムと、誤りのあるプログラムを1回ずつコンパイルし、結果を正しいものと比べる。`sieve.ku` は、かかった時間も時計で測って出し、10秒を超えたら違うとみなす。全部で約30秒かかる。最後の行は、すべて合っていれば `=== all ok`。違うものがあれば、その名前が出る。正しい出力と実際の出力は、その上に並ぶ。`/usr/games/tku -L /usr/games/kit /usr/games/check.d/sieve.ku` で、新しいTurboKuも試せる。
