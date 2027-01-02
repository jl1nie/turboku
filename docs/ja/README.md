# TurboKu

[English](../../README.md)

![Tang Nano 20KのFUZIXで動くTurboKu](../tku.jpg)

**もし、6809にもTurbo Pascalがあったら。**

当時憧れたTurbo Pascalの使い心地と、モダンなプログラミング言語を6809に。6809の上でコンパイルでき、コンパイラ自身もコンパイルできる。

当時は6809が好きで、ワンボードコンピュータを自作して遊んでいた。ところが、CP/M（Z80）で動くTurbo Pascalがあまりに便利で、6809のボードはほったらかしになってしまった。

TurboKuは、その6809の供養として作った、あのころ欲しかった開発環境である。プログラムを書いたら、**F9** でコンパイル、**F4** で実行。エラーがあれば、カーソルがその行に飛ぶ。そのすべてが、64KBの6809の上で動く。

- **エディタもコンパイラも、6809の上で動く。** 動作環境は、FPGA上の6809と、UNIX風の小さなOSであるFUZIX。NitrOS-9 Level 2でも動く。クロスコンパイルは不要で、ディスクを用意すれば、あとはPCなしで開発できる。
- **セルフコンパイルできる。** エディタもコンパイラも、独自の言語 `ku` で書いてある。実機の6809でコンパイラ全体をソースからビルドし、できたコンパイラでもう一度ビルドすると、結果は1バイトも違わず一致した。かかった時間は2回分で17分。
- **ネイティブコードだから速い。** インタプリタでもPコードでもなく、6809の機械語を直接生成する。おなじみのベンチマーク6本（BYTE誌の「エラトステネスのふるい」、8クイーン、ライフゲーム、シェルソート、CRC-32、マンデルブロ集合）の実行時間は、実機で合計16.2秒。同じプログラムをCで書き、GCC 4.6.4の `-O2` でコンパイルすると34.0秒で、kuはその半分以下で終わる（[RESULTS.md](RESULTS.md)）。
- **言語はモダン、サイズは当時のまま。** 型推論、`enum`、`match` を備え、`null` はない。ファイルは自動で閉じられ、配列の添字は範囲チェックされる。GCも大きなランタイムもなく、実行ファイルに含まれるのは使った機能だけ。`hello.ku` は `-O2` で635バイトに収まる。

```
fn gcd(a: u16, b: u16) -> u16 {
    if b == 0 { return a }
    return gcd(b, a % b)
}
fn main() {
    print("gcd(1071, 462) = {gcd(1071, 462)}\n")
}
```

## 使ってみる

**6809で動かす。** 小型のFPGAボード、Tang Nano 20Kが必要。[nano6809のリリース](https://github.com/jl1nie/nano6809/releases)に、このボードを6809マシンにするためのファイルと、TurboKu入りのFUZIXのディスクイメージがある。起動したら `root` でログインし、次のように入力する。

```
# cd /usr/src/ku/examples
# tku hello.ku
```

初めてのコンパイルからセルフコンパイルまでの手順は、[DEMO.md](DEMO.md) で順を追って説明している。

**手持ちのFUZIXやNitrOS-9 Level 2で動かす。** このリポジトリの[リリース](https://github.com/jl1nie/turboku/releases)に、それぞれのOS用のコンパイラとTurboKuがある。ディスクにコピーして使う。

**PCで試す。** ボードがなくても、Rustの入ったLinuxかmacOSがあれば、実機とまったく同じTurboKuを、6809のエミュレータを使ってターミナルで動かせる。

```
cargo run --release --bin tku hello.ku
```

**OS-9でも動く。** Multicomp用のNitrOS-9 Level 2で、コンパイラもTurboKuも、FUZIXと同じ実行ファイルのまま動く（[OS9.md](OS9.md)）。CoCo 3では試していない。

## このプロジェクトについて

`ku` は、機械語を直接生成する、型推論つきの小さな言語。名前と文法は仮のもので、今後変わる可能性がある。現在の対象は6809で、68000版も予定している。

コンパイラは2つある。1つはRustで書いたPC用で、依存しているのは6809エミュレータの [rs6809](https://github.com/jl1nie/rs6809) だけ。もう1つはku自身で書いたもので、メモリ64KBの6809で動く。

```
cargo install --path .                    # ku コマンドをインストールする
ku new hello && cd hello && ku run        # プロジェクトを作り、rs6809で実行する
ku test                                   # プロジェクトのテストを実行する
ku build                                  # build/ に実行ファイルを作る
ku new tool --target fuzix                # FUZIX向けのプロジェクト

ku run examples/hello.ku                  # 1つのファイルだけを実行する
ku list examples/hello.ku                 # 生成したコードを見る
ku run --target fuzix examples/copy.ku -- FROM TO    # FUZIXのシステムコールをエミュレートして実行する
ku build examples/hello.ku -o hello.bin --org 1000

# kuで書いたコンパイラを、FUZIXのシステムコールをエミュレートする環境で動かす
ku kit k
ku run --max 9000000000 k/ku -- -O2 -L k -o hello examples/hello.ku
ku run hello

cargo run --release --bin tku hello.ku    # TurboKuをこのターミナルで試す

cargo test --release --test rules         # 言語規則ごとのテスト（tests/rules）
KU_COMPARE=1000 KU_SEED=5000 cargo test --release --test compare    # ランダムなプログラムで比べるテストを、シード5000から1000本実行する
cargo run --release --bin bench           # ベンチマークを測定する
cargo run --release --bin stages 0 1 2    # kuで書いたコンパイラの性能を、最適化レベルごとに測定する
cargo run --release --bin dis FILE        # FUZIX向けの実行ファイルを逆アセンブルする
```

主なオプションは次のとおり。

- `--size`: 速度よりコードサイズを優先する
- `--plain`: 最適なレジスタ割り当ての探索を省く
- `--no-inline`: 関数をインライン展開しない
- `--no-range-checks`: 添字の範囲チェックを省く（通常は、範囲外になりうる添字だけをチェックする）

インストールせずに使う場合は、`ku` を `cargo run --release --` に読み替える。

### ドキュメントとフォルダ

- [SPEC.md](SPEC.md): 仕様書の入口。各章への索引
  - [LANGUAGE.md](LANGUAGE.md): 言語仕様
  - [ABI-6809.md](ABI-6809.md): 6809でのデータのサイズと配置、引数の渡し方、OSとの取り決め
  - [M68K.md](../../M68K.md): NetBSDで動く68020・68040向けに用意したもの（kuのコード生成はまだない）。NetBSDとCとの取り決めは [ABI-M68K.md](../../ABI-M68K.md)（どちらも英語）
  - [LIBRARY.md](LIBRARY.md): 標準ライブラリの関数
  - [IMPLEMENTATION.md](IMPLEMENTATION.md): コンパイラの構造、制限、測定結果
  - [DESIGN.md](DESIGN.md): 設計上の判断とその理由、検討中の案、未決事項
  - [CONFORMANCE.md](CONFORMANCE.md): 2つのコンパイラが共通して守る仕様と、そのテスト
- [TESTING.md](TESTING.md): コンパイラをどう確かめているか。動かし方と、わかることの限界
- [BUGS.md](BUGS.md): コンパイラで見つかったバグ。何が見つけたかと、まだ残っているもの
- [proofs.md](proofs.md): メモリの安全の規則のうち4つの、Leanによる証明
- [RESULTS.md](RESULTS.md): Cコンパイラとの比較
- [examples/](../../examples): サンプルプログラム。`notes` は別のプロジェクト（`ring`）に依存する例、`words` は字句解析と名前表の例、`slope` はアリーナに置いた木で微分を計算する例、`copy.ku` はFUZIX用のファイルコピー。FUZIXとNitrOS-9の画面で遊べるものは、コンピューターと対戦するオセロの `reversi.ku`（同じ探索をBASIC09で書いた `reversi.b09` との比較は [OS9.md](OS9.md)）と、CHIP-8のプログラムを動かす `chip8.ku`（小さなゲーム入り）
- [self/](../../self): kuで書いたコンパイラ（[IMPLEMENTATION.md](IMPLEMENTATION.md) の22章）。FUZIXで動き、セルフコンパイルできる。`ku kit FOLDER` を実行すると、必要なファイルが1つのフォルダに揃う
- [FUZIX.md](FUZIX.md): 実機のFUZIXで `ku` と `tku` を使う手順
- [DEMO.md](DEMO.md): FUZIXでのセルフコンパイルのデモと所要時間
- [tku/](../../tku): TurboKu本体。編集、コンパイル、実行ができる統合開発環境。使い方は [tku.md](tku.md)
- [OPTIMIZE.md](OPTIMIZE.md): `-O2` 用のコード生成（ku-gen2）の最適化計画
- [OS9.md](OS9.md): OS-9 Level 2での動作
- [lib/](../../lib): 標準ライブラリ（`fmt` `str` `mem` `arena` `names`）。一覧は [LIBRARY.md](LIBRARY.md)
- [targets/](../../targets): 動作環境ごとのスタートアップコード、コンソール、ファイル入出力。`multicomp`（OSなし）と `fuzix` がある
- [bench/](../../bench): ベンチマークプログラム

### Rust版コンパイラのソース

| ファイル | 役割 |
|---|---|
| `src/lexer.rs` `parser.rs` `ast.rs` | 字句解析と構文解析（先読みは1トークン） |
| `src/modules.rs` `project.rs` | `use` の解決、`ku.toml` の処理、`ku` コマンド |
| `src/sema.rs` | 型推論、型チェック、中間表現への変換 |
| `src/moves.rs` `borrow.rs` | 所有権のチェックと、ビューの検査（借用チェック） |
| `src/inline.rs` | 小さい関数とクロージャのインライン展開 |
| `src/opt.rs` | 中間表現の最適化 |
| `src/codegen.rs` `peephole.rs` | 6809のコード生成 |
| `src/asm.rs` `link.rs` `runtime.rs` | アセンブル、リンク、ランタイム（乗算と除算） |
| `src/run.rs` | rs6809での実行処理 |
| `src/fuzix.rs` `screen.rs` | FUZIXのシステムコールと端末のエミュレーション |
| `src/interp.rs` `text.rs` | テストと比較に使うインタプリタとアセンブラ |
