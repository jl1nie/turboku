# 言語規則のテスト

[English](../../tests/rules/README.md)

`LANGUAGE.md` の規則を、1つずつ短いプログラムで確かめる。期待する結果は `LANGUAGE.md` をもとに決め、コンパイラの出力を写してはいけない。一致しない場合は、コンパイラか `LANGUAGE.md` のどちらかを直す。

```
cargo test --release --test rules                        # Rust版、4通りの設定
cargo test --release --test selfhost what_the_spec_says  # ku版、-O0 -O1 -O2
```

テストのファイルは、どのコンパイラにも使える。読み込み処理は `tests/common/rules.rs` にある。

## 書き方

ファイル名の先頭の数字は、`LANGUAGE.md` の章番号。内容は、次の形式の行からなる。

| 行 | 意味 |
|---|---|
| `# 13.9 ...` | ここから後の例が確かめる規則 |
| `= 文字列 [3]` | コンパイルに成功し、`文字列` を出力して、終了コード3で終わる。`[0]` は省略できる。`\n` は改行。`$` があれば、そこまでを比較する |
| `! 4 moved` | 4行目に、`moved` という種類のエラーがある |
| `! 4 moved \| 6 borrow` | 誤りが2つあり、どちらを先に言ってもよい |
| `! a:2 private` | ファイル `a.ku` の2行目にエラーがある |
| `@ a` | ここから後はファイル `a.ku` の内容 |
| それ以外の行 | プログラム。`fn main(` がなければ、全体を `fn main() { }` で囲む（行番号は変わらない） |

エラーは、行番号と種類だけを比較する。メッセージの文言は、コンパイラごとに違ってよい。種類と、それぞれのメッセージに含まれる語句の対応は、`rules.rs` の `KINDS` にある。

認められる違いの一覧は、`CONFORMANCE.md` の22章にある。

## ほかの場所でテストしている規則

| 規則 | テストの場所 |
|---|---|
| デバイスの読み書き（3章） | `tests/common/device.rs` |
| 整数演算の境界値のすべての組み合わせ（25章） | `tests/selfhost.rs` の `edges_of_integers`、`tests/programs.rs` |
| ビューの検査（26章）の細かい例 | `tests/common/views.rs` |
| 範囲チェックが省かれる条件（27章） | `tests/ranges.rs`、`tests/common/ranges.rs` |
| システムコール（20章） | `tests/fuzix.rs` |
| セルフコンパイルの結果が一致すること（11章） | `tests/selfhost.rs` の `compiles_itself` |
