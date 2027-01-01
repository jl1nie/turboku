# 満たせない前提: `Call.firm` が深さを見ない（2027-01-02、G の入口で見つけた）

## 何が起きるか
F の2つの約束が、受理されて正しく動く普通のプログラムで同時に成り立たない。

- `Rely.shown`: `outs y d k` が大域変数かノードに届くなら `g.firm y`（どの深さかは見ない）。
- `ApartEntry.noin`（`Apart.noin`）: `g.firm x` なら、どの深さ d でも `(.out x d, m) ∉ g.inner`。

例（firm-depth-examples.txt の1つ目。判定は受理、機械は壊れない）:

    var g: [4]u8
    fn ss(s: [][]u8) { for q in s { print("{q.len} ") } }
    fn sh(p: &[..3][]u8) { ss(p[..]) }
    fn main() { var l: [..3][]u8 = []
     l.push(g[..])
     sh(&l) }

`sh` の入口で、`out p 1` は main の `l`、`out p 2` は大域変数 `g`。だから `shown` から `firm p`。一方 `sh` は `p[..]` でリストの中への参照を作るので、要約の `inner` に `(out p 1, CELLS)` がある。`noin` が偽になる。2つ目（文字列）は `firm` の定めに文字列を入れるかによる。3つ目は、同じ事が深さ2（`inner` に `(out p 2, CELLS)`、大域変数は深さ3）で起きる例なので、`noin` に「2 ≤ d」を足すだけでは足りない。

`ApartEntry` は `B.entry` を通して自分の変数への書き込み（`apart_mine`）に要り、`Rely` は全部の書き込みに要る。だからこの形の関数が1つでも書き込みをすると、F の定理の前提が満たせない。判定の穴ではない（壊れる例ではない）。

## 直し方の案
`firm` を、深さと参照を見る関係にする。

    firm : Nat → Nat → Ref → Prop     -- x から d 回で、この参照に届くように、よその手でされていてよい

- `From` の `.out x d, k` : `g.outs x d k ∨ g.firm x d k`（`Firm g k` と `2 ≤ d` は firm の性質として約束に出す）。
- `Rely` : `shown : outs y d k → （k が大域変数かノード）→ r がその場所の表の loan で言える → firm y (min (d+1) 3) r`、`on : firm y d k → （同じ）→ firm y (min (d+1) 3) r`、`firm y d k → Firm g k ∧ 2 ≤ d`。
- `noin : firm x d k → (.out x d, m) ∉ inner`。

G は入口で、`firm` をこの2つの規則で閉じた一番小さい関係に取る。すると `noin` は判定の R4（`inner` の場所が大域変数・ノード・文字列を指したら断る）から出る: 深さ d に届く鎖は表の loan を1つずつ通るので、`seenAs` の答えの中にその loan がある。表が空なら鎖も無い。

触る所: Cover（`Call`、`From`、`Lies'`、`Cov.stale`）、Put の `Rely`、Writes の `Apart` と `tells_safe`、EventMineApart、firm を名で使う十数本。

## 確かめていない事
直した形で F の全部が通るか（まだ作っていない）。
