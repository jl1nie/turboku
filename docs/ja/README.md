# TurboKu

[English](../../README.md)

![Tang Nano 20KのFUZIXで動くTurboKu](../tku.jpg)

**もし、6809にもTurbo Pascalがあったら。**

当時憧れたTurbo Pascalの使い心地で、今風のプログラミング言語を6809に。その機械の上でコンパイルでき、コンパイラ自身も訳せる。

当時、6809が好きで、ワンボードのコンピュータを作って遊んでいた。ところが、Z80のCP/MのTurbo Pascalが便利すぎて、6809のほうはほったらかしになってしまった。

TurboKuは、その供養として作った。あのころ6809に欲しかったものである。プログラムを書いて、**F9** で訳し、**F4** で動かす。間違いがあれば、カーソルがその行へ飛ぶ。これが全部、64KBの6809の上で動く。

- **エディタもコンパイラも、その機械の上で動く。** FPGAに載せた6809と、UNIX風のOSのFUZIXで動く。ディスクさえ作れば、PCは要らない。
- **自分自身を訳せる。** エディタもコンパイラも、自分の言語 `ku` で書いてある。実機の6809がコンパイラ全部を2回作り直し、17分で終わって、2回とも1バイトも違わなかった。
- **本物の機械語で、速い。** インタプリタでもPコードでもない。おなじみのベンチマーク6本（BYTE誌のふるい、8クイーン、ライフゲーム、シェルソート、CRC-32、マンデルブロ集合）の合計は、実機で16.2秒。同じものをCで書いてGCC 4.6.4の `-O2` で訳すと34.0秒で、その半分の時間で終わる（[RESULTS.md](RESULTS.md)）。
- **言語は今風、大きさは当時のまま。** 型推論、`enum` と `match` があり、`null` はない。ファイルは自動で閉じ、配列の添字は範囲を調べる。GCも常駐ライブラリもなく、プログラムに入るのは使ったものだけ。`hello.ku` は630バイト。

```
fn gcd(a: u16, b: u16) -> u16 {
    if b == 0 { return a }
    return gcd(b, a % b)
}
fn main() {
    print("gcd(1071, 462) = {gcd(1071, 462)}\n")
}
```

## 試す

**6809で。** [rs6809-fpgaのリリース](https://github.com/jl1nie/rs6809-fpga/releases)に、TurboKuの入ったFUZIXのディスクがある。FPGAボードのTang Nano 20Kで動く。`root` でログインして、次のように打つ。

```
# cd /usr/src/ku/examples
# tku hello.ku
```

最初のF9から、コンパイラが自分自身を訳すところまでは、[DEMO.md](DEMO.md) に筋書きがある。

**PCで。** Rustがあれば、同じTurboKuが、まねた6809の上で、手元の端末に出る（エディタはLinuxとmacOS）。

```
cargo run --release --bin tku hello.ku
```

**CoCoやOS-9では。** まだ動かない。いま動くOSはFUZIXだけ。OS-9 Level 2で動かす設計（[OS9.md](OS9.md)）はあるが、まだ作っていない。

## このプロジェクトについて

`ku`（名前と書き方は仮）は、機械語を直接出す、型推論つきの小さな言語。いまの対象は6809で、68000版はこれから作る。

コンパイラは2つある。Rustで書いたもの（依存は [rs6809](https://github.com/jl1nie/rs6809) だけ）と、ku自身で書いた、64KBのメモリの6809で動くもの。

```
cargo install --path .                    # ku コマンドを入れる
ku new hello && cd hello && ku run        # プロジェクトを作って、rs6809で動かす
ku test                                   # プロジェクトのテスト
ku build                                  # build/ に実行ファイルを作る
ku new tool --target fuzix                # FUZIX向けのプロジェクト

ku run examples/hello.ku                  # 1ファイルだけ動かす
ku list examples/hello.ku                 # 生成したコードを見る
ku run --target fuzix examples/copy.ku -- FROM TO    # FUZIXの呼び出しをまねて動かす
ku build examples/hello.ku -o hello.bin --org 1000

# kuで書いたコンパイラを、FUZIXの呼び出しをまねた環境で動かす
ku kit k
ku run --max 9000000000 k/ku -- -O2 -L k -o hello examples/hello.ku
ku run hello

cargo run --release --bin tku hello.ku    # TurboKuの画面を、この端末で試す

cargo test --release                      # コンパイラのテスト、乱数テスト
cargo test --release --test rules         # 言語の規則を1つずつ（tests/rules）
cargo run --release --bin bench           # 比較用プログラムの測定
cargo run --release --bin stages 0 1 2    # kuで書いたコンパイラの、最適化のレベルごとの速さ
cargo run --release --bin dis FILE        # FUZIX向けの実行ファイルを逆アセンブルする
```

`--size` は小ささ優先、`--plain` は置き方の探索なし、`--no-inline` は関数の埋め込みなし、`--no-range-checks` は添字の範囲検査なし（普段は、外れるかもしれない添字だけを調べる）。入れずに使うなら `ku` を `cargo run --release --` に置き換える。

- [SPEC.md](SPEC.md): 仕様の入口と、章の索引
  - [LANGUAGE.md](LANGUAGE.md): 言語の規則
  - [ABI-6809.md](ABI-6809.md): 6809での大きさ、置き方、渡し方、OSとの約束
  - [LIBRARY.md](LIBRARY.md): 標準ライブラリの関数
  - [IMPLEMENTATION.md](IMPLEMENTATION.md): コンパイラの作り、制限、測定
  - [DESIGN.md](DESIGN.md): 決めたことの理由、候補、未定のこと
  - [CONFORMANCE.md](CONFORMANCE.md): 2つのコンパイラが守る共通の仕様と、その試験
- [RESULTS.md](RESULTS.md): Cコンパイラとの比較
- [examples/](../../examples): 例題。`notes` は依存先（`ring`）つきのプロジェクト、`words` は字句と名前の表、`copy.ku` はFUZIX向けのファイルの写し
- [self/](../../self): kuで書いたコンパイラ（[IMPLEMENTATION.md](IMPLEMENTATION.md) の22章）。FUZIXの上で動き、自分自身を訳せる。`ku kit FOLDER` で必要なものが1つのフォルダに揃う
- [FUZIX.md](FUZIX.md): 実機のFUZIXで `ku` と `tku` を試す手順
- [DEMO.md](DEMO.md): FUZIXの上で、コンパイラが自分自身を訳すデモと、かかる時間
- [tku/](../../tku): TurboKu。ソースを書いて訳して動かす画面。使い方は [tku.md](tku.md)
- [OPTIMIZE.md](OPTIMIZE.md): `-O2` の段（ku-gen2）の最適化の計画
- [OS9.md](OS9.md): OS-9 Level 2で動かす設計（まだ作っていない）
- [lib/](../../lib): 標準ライブラリ（`fmt` `str` `mem` `arena` `names`）。一覧は [LIBRARY.md](LIBRARY.md)
- [targets/](../../targets): 環境ごとの起動部分、コンソール、ファイル。`multicomp`（OSなし）と `fuzix`
- [bench/](../../bench): 比較用プログラム

| ファイル | 役割 |
|---|---|
| `src/lexer.rs` `parser.rs` `ast.rs` | 字句と構文。先読みは1語 |
| `src/modules.rs` `project.rs` | `use` の解決、`ku.toml` とkuコマンド |
| `src/sema.rs` | 型推論、検査、中間表現への変換 |
| `src/moves.rs` `borrow.rs` | 所有する値と、スライスなど「見えるもの」の検査 |
| `src/inline.rs` | 小さい関数とクロージャの埋め込み |
| `src/opt.rs` | 中間表現の最適化 |
| `src/codegen.rs` `peephole.rs` | 6809のコード生成 |
| `src/asm.rs` `link.rs` `runtime.rs` | 機械語への変換、配置、掛け算と割り算 |
| `src/run.rs` | rs6809での実行 |
| `src/fuzix.rs` `screen.rs` | FUZIXの呼び出しと端末をまねる環境 |
| `src/interp.rs` `text.rs` | テストと比較のためのインタプリタ、アセンブラ |
