# NumLink.lean（2027-01-01 朝）

**終わり。** `sorry` なし、255行。`tri_num_of` は、`tri_there` の文を仮定に取る形で `[propext, Classical.choice, Quot.sound]` だけ。`tri_num` はそれに Moves.lean の `tri_there` を入れた物なので、`tri_there` が済めば `sorryAx` が消える。`num_span` は「判定の範囲に入る」。共通の定義は変えていない。

## 元の文は、2か所で成り立たなかった（前提を足した。例は NumLink.lean の最後）
1. **`Settled`: 変数に `.junk`（だれも知らない数）が無い。** `.junk` は聞くたびに違う数になるので、「その変数の数」が1つに決まらない。
2. **`Counts`: `.len x` は、`x` の中の配列やリストの個数でもある。** `numOf` はスライスだけを言っている。`l.len < 5` から判定が `.len l` を覚えるので、`numOf` の2つ目を `Counts` に替えるか、足す必要がある。

## 1は、本当のプログラムで定理1の反例になる
`junk-in-names.txt`。判定は通し、機械は `outside` で壊れる（60通りのうち7つ）:
```
struct P { a: u8, b: u8 }
var t: [10]u8
fn main() { var ps: [4]P
 let P(c, d) = ps[0]
 if c < 10 { print("{t[c]}") } }
```
- 6809 では壊れない（`c` は1度読んだ数のまま）。モデルの側だけの話。
- 出る所は `Mean.names`（パターンの名前）。`define` は「A number that nobody knows is one number from here on」で `.num` にしているが、`names` は `.take` のまま。グローバルの構造体、`enum` の中の数でも同じ。`replace` は、次の `define` で決まるので壊れない。`.swap` の古い値を入れる名前は `.junk` のままなので、`Settled` を保つには、そこも要る。
- **今まで出なかった理由:** `Loaded.runs` の `small`。64個より長い配列が1つでもあるか、種が奇数だと、`check` の失敗を「壊れた」でなく「止まった」に数える（くわしくは partial-ja.md）。`small` を切って動かす物が `runs-strict.lean`。`tests/rules` の1,283個では、切っても、判定が通して `outside` になる物は0だった。
- **直し方の案:** `names` で、整数の名前を `.num (.cut 範囲 (.at_ p))` にする。上の例は全部直る。ただし、そのままだと判定の `num` が `there p` を `names` なしで呼ぶので、`enum` の中の数で「R4 nobody knows which variant」が5個以上出る（`06-match` の197, 243, 405, 764, 864 ほか）。`part` の `.num e` に `names` を渡せば消えるはず（試していない）。
