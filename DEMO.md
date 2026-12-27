# デモ: 6809が、自分のコンパイラを自分で訳す

Tang Nano 20K（[rs6809-fpga](https://github.com/jl1nie/rs6809-fpga)）のFUZIXで、`ku` と TurboKu を使い、最後にコンパイラ自身を訳すまでの筋書き。上から順にやっても、好きな場面だけでもよい。

画面の表示は、同じディスクをエミュレータ `rs6809` で動かし、本物のFUZIXのカーネルの上で確かめたもの。実機では、microSDとUSBのどちらからも起動し、`ku` と `tku` が動いた。5の自己コンパイルも、`-O0` で9つとも一致した（2026年12月27日）。

## 用意するもの

- 書き込みの済んだ Tang Nano 20K と、`tn20k-gui`（2026年12月26日の夜より新しいもの。前のものはファンクションキーを送らない）
- `ku` の入ったFUZIXのディスク `fuzix6809-turboku.img`。作り方は[最後](#ディスクの作り方)に

| ディスクの中 | |
|---|---|
| `/usr/bin/ku` `/usr/bin/tku` | コンパイラと、TurboKu |
| `/usr/lib/ku` | コンパイラの各段（`ku-lex` など）と、標準ライブラリ |
| `/usr/src/ku/examples` | 例題 |
| `/usr/src/ku/tku` | TurboKuのソース |
| `/usr/src/ku/self` | コンパイラのソース。全部kuで書いてある |
| `/usr/src/ku/selfhost.sh` | コンパイラを2回訳して比べる |
| `/usr/src/ku/race` | Cとの競走 |

## 0. 起動

`tn20k-gui` で **Add...** からディスクを選び、**Boot**。`login:` に `root` と打つ。パスワードはない。

## 1. コマンドで訳す

```
# cd /usr/src/ku/examples
# ku hello.ku
743 bytes, memory up to 03E7
# ./hello
Hello, 6809!
gcd(1071, 462) = 21
the first l in hello: at 2
area of Rect(6, 7) = 42
area of Circle(5) = 75
# ku -O2 hello.ku
630 bytes, memory up to 0376
```

**見どころ**: 全部6809の上で起きている。64KBに入らないので、コンパイラは8つのプログラムに分かれ、順に入れ替わって動く。

| 使い方 | |
|---|---|
| `ku FILE.ku` | 訳す。プログラムは `.ku` を取った名前になる |
| `ku` | `ku.toml` のあるフォルダで、プロジェクトを訳す。`build/` にできる |
| `-O0` `-O1` `-O2` | 訳すのが速い（何も書かないとき）、中間、できるものが速い |
| `-o NAME` | できるものの名前 |
| `-R` | 添字が範囲の外でも止まらないようにする |

## 2. TurboKuで直しながら動かす

```
# tku hello.ku
```

1. 名前の窓が出る。何かキーを押すと消える。
2. **F9** で訳す。下の窓に `743 bytes ...` と出る。
3. **F4** で動かす。何かキーを押すと、編集の画面へ戻る。
4. 5行目の `return gcd(b, a % b)` を `return gcd(b, true)` に直して **F9**。`hello.ku:5: expected u16, found bool` と出て、カーソルがその行へ飛ぶ。
5. 元に戻して、もう一度 **F9**。
6. **Alt+X** で終わる。

| キー | |
|---|---|
| F2 / F3 | 保存 / 開く |
| F9 / F4 | 訳す / 動かす |
| F8 | 次の間違いへ |
| F10 か Alt+頭文字 | メニュー |
| F1 | キーの一覧 |

## 3. TurboKuで、TurboKuを訳す

```
# cd /usr/src/ku/tku
# tku
```

`ku.toml` のあるフォルダなので、プロジェクト全体が相手になる。

1. **F3** で `src/box.ku` を開き、`^Q F` で `an editor` を探す。
2. その文を、同じ長さまでの好きな文に書きかえる（例: `made on this very machine`）。
3. **F9**。`31461 bytes ...` と出れば（文によって少し変わる）、`build/tku` ができている。
4. **Alt+X** で終わり、できたものを動かす。

```
# build/tku
```

**見どころ**: 起動の窓に、いま書いた文が出る。エディタが、自分の新しい版を作った。

## 4. 変えたところだけ訳す

```
# ku -O2
27438 bytes, memory up to 7BE2
# ku -O2
190 of 190 functions are as before
27438 bytes, memory up to 7BE2
```

`src/box.ku` の文をもう一度変えてから `ku -O2` とすると、`189 of 190 functions are as before` になる。

**見どころ**: 2回目からは、変わった関数だけを訳す。できるものは、最初から全部訳したときと1バイトも違わない。

## 5. コンパイラが、自分自身を訳す

```
# cd /usr/src/ku
# time sh selfhost.sh
=== 1: made by /usr/lib/ku
ku-lex (self/lex)
14038 bytes, memory up to 3D5E
...
=== 2: made by /usr/src/ku/new1
...
=== are they the same?
ku
Files are identical
ku-lex
Files are identical
...
```

1. ディスクにあるコンパイラが、10個のプログラムを全部訳して `new1` に置く。
2. **いまできたコンパイラ**が、同じソースをもう一度訳して `new2` に置く。
3. 2つを比べる。10個とも `Files are identical` と出れば、成功。

**見どころ**: ディスクに初めからあるコンパイラは、PCのRust版が作ったもの。`new2` は、6809の上でできたコンパイラだけで作った。それが `new1` と同じになるので、もうPCは要らない。

新しいコンパイラは、そのまま使える。

```
# cd examples
# /usr/src/ku/new2/ku -L /usr/src/ku/new1 -o h2 hello.ku
# ./h2
```

`sh selfhost.sh -O2` とすると、最適化した版で同じことをする。

## 6. Cと競走する

同じ計算を、kuとCで書いた6組。Cは、FUZIX自身を作るのに使うGCC 4.6.4の `-O2` で、PCの上で訳したもの（GCCは6809の64KBでは動かない）。kuは、**その場で6809が訳す**。

```
# cd /usr/src/ku/race
# sh race.sh
```

6つと、競走させるプログラム（これもku）を訳してから、1組ずつ走らせ、棒で比べる。2つの答えが同じかどうかも見る。

| 秒（1MHzに直したもの） | GCC `-O2` | ku `-O2` | 何倍速いか |
|---|---|---|---|
| `sieve` 素数のふるい、10回（BYTE誌のベンチマーク） | 16.2 | **8.8** | 1.8 |
| `queens` 8クイーンの全部の解、5回 | 6.3 | **4.7** | 1.3 |
| `life` 32×32のライフゲーム、40世代 | 18.5 | **15.5** | 1.2 |
| `sort` 2,000個のシェルソート、5回 | 35.2 | **22.2** | 1.6 |
| `crc` 16KBのCRC-32（32ビットの計算） | 19.1 | **13.8** | 1.4 |
| `mandel` マンデルブロ集合（固定小数点） | 130.8 | **39.5** | 3.3 |

本物のFUZIXのカーネルをエミュレータで動かし、プログラム自身の時間（`user`）を測った。実機はこの約6倍速い。

GCCを `-O3` にすると、`queens` だけは3.0秒でkuより速い。再帰を何段も埋め込むため。ほかの5つは `-O3` でもkuが速い。

**見どころ**: `mandel` を、目で比べる。同じ絵が、上から出てくる速さが違う。

```
# time ./c/mandel
# time ./mandel
```

## かかる時間

Tang Nano 20Kで、microSDから動かしたとき。測ったのは「実測」の2つで、ほかは、`tku` を訳したその速さ（計算は毎秒約610万サイクル、FUZIXの処理は約460万サイクル）と、下の表の計算の量から出した見積もり。

| | `-O0` | `-O1` | `-O2` |
|---|---|---|---|
| `tku` を訳す | **1分12秒**（実測） | 約1分40秒 | 約3分30秒。2回目からは約1分50秒 |
| `ku` の9つを訳す（1回分。`ku-borrow` ができる前） | 約8分半 | 約11分 | 約19分 |
| `selfhost.sh`（2回分と比較） | **16分55秒**（実測） | 約22分 | 約38分 |

（実測は、範囲の終わりでの片づけと、標準ライブラリでのファイルの読み書きを入れる前の版。いまの版は計算が約1割多い。）

`selfhost.sh` の実測は `real 16:55.0`、`user 8:13.4`、`sys 8:20.3`。`time` を付けて動かすと測れる。`user` は計算、`sys` はFUZIXの処理で、`real` との差がディスクなどの待ち時間になる。

エミュレータで数えた計算の量（FUZIXの処理も含む、100万サイクル）と、ディスクの読み書き（512バイトのセクタ）:

| | サイクル | 読む | 書く |
|---|---|---|---|
| `ku hello.ku` | 23 | 420 | 86 |
| `ku`（`self/link`） | 58 | 669 | 153 |
| `ku`（`tku`） | 379 | 2,644 | 775 |
| `ku -O2`（`tku`、初めて） | 1,182 | 3,551 | 1,016 |
| `sh selfhost.sh` | 5,829 | 39,840 | 10,665 |
| `sh selfhost.sh -O1` | 7,791 | 44,686 | 11,837 |
| `sh selfhost.sh -O2` | 14,423 | 52,262 | 13,622 |

急ぐときは、5の代わりに、いちばん小さい段だけを訳す。

```
# cd /usr/src/ku/self/link
# time ku
3515 bytes, memory up to 1412
```

## 終わり方

```
# reboot
```

`CamelForth` が出たら **Stop** を押す。書いたものはディスクに残る。始めからやり直すときは、元のイメージをコピーし直す。

## ディスクの作り方

LinuxかWSLで行う。`ucp` と `fsck` の作り方は [FUZIX.md](FUZIX.md) の1にある。

```
cargo build --release
sh demo/disk.sh fuzix6809-system.img ../fuzix6809-source/Standalone fuzix6809-turboku.img
```

Cとの競走も入れるときは、`rs6809-fpga` の `fuzix6809/build.sh` でFUZIXを作ったあと、`sh demo/race/c/build.sh FUZIXのソース race-c` とし、`disk.sh` の最後に `race-c` を付ける。

元のイメージは変えない。`ku` とソースで約0.9MBを使い、4.6MBが空いている。
