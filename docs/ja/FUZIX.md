# 実機のFUZIXで試す手順

[English](../../FUZIX.md)

Tang Nano 20K（[rs6809-fpga](https://github.com/jl1nie/rs6809-fpga)）のFUZIXで、`ku` と `tku` を動かすまでの手順。小さいものから順に試し、どこで止まったかが分かるようにしてある。

ここに書いた「出るはずのもの」は、FUZIXの呼び出しをまねた環境で確かめた値で、版が変わると大きさは少し変わる。実機では、`ku` の入った1枚のディスク（[DEMO.md](DEMO.md)）で、`ku` も `tku` も動いている（2026年12月27日）。

## 資料で確かめたこと

FUZIX（776bfc9）のMulticomp09版のソースと、rs6809-fpgaの資料を読んで、kuの前提と比べた。

| | 結果 |
|---|---|
| 実行ファイルの形、`$0100` から `$E000` まで | 合う |
| 呼び出しの番号と渡し方、`fork`、`execve`、`pipe` | 合う |
| フォルダを `read` で読む（`tku` のF3） | できる |
| 画面（反転、行の一部の移動、コードページ437の枠） | HDMIと `tn20k-gui` は合う。コマンドの `tn20k` では、枠が `?` になる |
| Ctrl+F9、Alt+F5 | 2026年12月27日より前の `tn20k` と `tn20k-gui` は送らない。F4とF12を使う |
| Ctrl+矢印、Ctrl+Home、Ctrl+End | `tn20k-gui` は、Ctrlの付かないキーとして送る。`^A` `^F`、`^Q R` `^Q C` を使う |
| Ctrl+V | `tn20k-gui` では貼り付けになる。上書きと挿入の切り替えはInsを使う |
| Delete | 127が来る。FUZIXの始めの設定（`erase` が `^H`）なら、そのまま使える |

キーの読み取りで1つ気になる点がある。このカーネルは、キーを20ミリ秒の割り込みごとに1バイトだけ取り込む。矢印は3バイトなので、押し続けると1秒に16回くらいが上限で、離した後もしばらく動き続けるかもしれない。

## 1. ディスクを作る

2枚目のディスク（`/dev/hda2`）に入れる。FUZIXが起動のときに `/usr/games` へつなぐので、カーネルや1枚目のディスクは変えなくてよい。LinuxかWSLで行う。

FUZIXのディスクを作る道具は、`rs6809-fpga` のリリースにある `fuzix6809-source.tar.gz` に入っている。

```
tar xzf fuzix6809-source.tar.gz
make -C fuzix6809-source/Standalone mkfs ucp fsck
```

`turboku` のフォルダで、入れるものを用意する。

```
cargo build --release
ku=$PWD/target/release/ku
$ku kit kit
(cd tku && $ku build --size --no-inline)
$ku build --target fuzix examples/hello.ku -o hello
```

次を `mkdisk.sh` という名前で保存し、同じフォルダで `sh mkdisk.sh ku.img ../fuzix6809-source/Standalone` のように動かす。2つ目は、上で作った道具の場所。

```
set -e
img=$1
tools=$2
# 手元のフォルダを、名前を付けてディスクに写す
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
    for p in ku ku-lex ku-parse ku-borrow ku-lower ku-opt ku-gen ku-gen2 ku-cache ku-link; do echo "cd /kit"; echo "chmod 0755 $p"; done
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

`fsck` が何も直さずに終われば、できている。

## 2. 起動する

`tn20k-gui` で、`fuzix6809-system.img` に、2枚目として `ku.img` を選んで起動する。`root` でログインし、`ls /usr/games` に `ku`、`tku`、`hello`、`kit`、`demo`、`src` が並べば、つながっている。

見えないときは `mount /dev/hda2 /usr/games` と打つ。

## 3. 小さいものから試す

どれも、前のものが動いてから次へ進む。

**1. PCで訳したプログラム**

```
/usr/games/hello
```

`Hello, 6809!` のあとに、最大公約数、文字の位置、2つの面積（`21`、`2`、`42`、`75`）が、説明つきで1行ずつ出る。実行ファイルの形と、呼び出しの基本が合っていることが分かる。

**2. FUZIXの上で訳す**

```
cd /usr/games/demo
/usr/games/ku -L /usr/games/kit -o hello0 hello.ku
./hello0
```

`743 bytes` で始まる1行が出て、`./hello0` は1と同じものを出す。5つのプログラムが順に入れ替わりながら動くので、`execve` とファイルの読み書きを広く確かめられる。

**3. 最適化の段**

```
/usr/games/ku -O1 -L /usr/games/kit -o hello1 hello.ku
/usr/games/ku -O2 -L /usr/games/kit -o hello2 hello.ku
```

それぞれ `705 bytes` と `630 bytes`。`-O2` では `hello2.o` もできる。もう一度同じように打つと、`... functions are as before` と出て、前に訳した結果が使われる。

**4. プロジェクト**

```
cd /usr/games/src/self/link
/usr/games/ku -L /usr/games/kit
```

`3515 bytes` と出て、`build/ku-link` ができる。コンパイラの最後の段を、実機で訳したことになる。

**5. TurboKu**

```
cd /usr/games/demo
/usr/games/tku -L /usr/games/kit hello.ku
```

1. 枠と文字がくずれずに出るか。
2. 矢印、PgDn、BackSpace、Deleteが、思ったとおりに働くか。
3. F9で訳し、F4で動かす。キーを押すと画面が戻る。
4. わざと間違いを1つ書いてF9を押し、その行へ飛ぶか。
5. F3でフォルダを移れるか。
6. Alt+Xで終わり、シェルで普通に打てるか。

**6. いつも使う場所へ移す**（ここまで動いてから）

```
mkdir /usr/lib/ku
mkdir /usr/lib/ku/lib
cp /usr/games/kit/ku* /usr/games/kit/parts /usr/lib/ku
cp /usr/games/kit/lib/* /usr/lib/ku/lib
cp /usr/games/ku /usr/games/tku /usr/bin
sync
```

これで、どのフォルダでも `ku` と `tku` だけで動く。2枚目のディスクもなくてよい。

終わるときは、`reboot` と打って、`CamelForth` が出てから止める。

## 4. 止まったとき

| 出たもの、起きたこと | 考えられること |
|---|---|
| `hello` が `exec format error` や `not found` | ディスクに写したときに壊れたか、`chmod` が抜けた。`ls -l` で大きさ（607バイト）と `x` を見る |
| `cannot start the next stage` | `-L` の場所が違うか、`kit` のプログラムに `x` が付いていない |
| `out of memory by` | カーネルが、メモリを広げるのを断った。出た数字と、どの手順かを控える |
| `cannot open a file` | 書けない場所。`/usr/games` が読み出しだけでつながっていないか、`mount` で見る |
| `tku needs a terminal` | 端末の設定を読めない。`stty` が動くか見る |
| 画面がくずれる | `tn20k-gui` かHDMIで見ているか。くずれる直前に押したキーを控える |
| シェルに戻っても、打った文字が見えない | `tku` が途中で終わり、設定が戻っていない。見えないまま `stty sane` と打つ |
| 途中で黙ったまま | `tn20k` とrs6809の `--fpga` で、止まっている番地を見られる |

止まったら、手順の番号、出た文字、使った `ku.img` を作ったときのコミットの3つが分かれば、同じことをまねた環境で追える。
