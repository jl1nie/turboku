# 規則の例

[English](../../tests/rules/README.md)

`LANGUAGE.md` の規則を1つずつ、短いプログラムで確かめる。答えは `LANGUAGE.md` から決める。コンパイラの出力を写してはいけない。合わなければ、コンパイラか `LANGUAGE.md` のどちらかを直す。

```
cargo test --release --test rules                        # Rust版、4通りの設定
cargo test --release --test selfhost what_the_spec_says  # ku版、-O0 -O1 -O2
```

どのコンパイラも使える。読む部分は `tests/common/rules.rs`。

## 書き方

ファイル名の頭の数は `LANGUAGE.md` の章。中身は次の行の並び。

| 行 | 意味 |
|---|---|
| `# 13.9 ...` | ここからの例が確かめる規則 |
| `# rust: 6.8 ...` | 同じ。まだRust版にしかない規則 |
| `= 文字 [3]` | 訳せて動き、`文字` を書いて3で終わる。`[0]` は省ける。`\n` は改行。`$` があれば、そこまでを比べる |
| `! 4 moved` | 4行目に、`moved` という種類の間違いがある |
| `! a:2 private` | ファイル `a.ku` の2行目に間違いがある |
| `@ a` | ここからはファイル `a.ku` |
| ほかの行 | プログラム。`fn main(` がなければ、全体を `fn main() { }` で包む（行番号は変わらない） |

間違いは行と種類だけを比べる。文章はコンパイラごとに違ってよい。種類と、それぞれが使う言葉の対応は `rules.rs` の `KINDS`。

違ってよいものの一覧は `CONFORMANCE.md` の22章。

## ここにない規則

| 規則 | 確かめるところ |
|---|---|
| デバイスの読み書き（3章） | `tests/common/device.rs` |
| 整数の境界のすべての組み合わせ（25章） | `tests/selfhost.rs` の `edges_of_integers`、`tests/programs.rs` |
| 見えるものの検査（26章）の細かい例 | `tests/common/views.rs` |
| 範囲の検査が消えるとき（27章） | `tests/ranges.rs`、`tests/common/ranges.rs` |
| OSの呼び出し（20章） | `tests/fuzix.rs` |
| 自分自身を訳して同じになること（11章） | `tests/selfhost.rs` の `compiles_itself` |
