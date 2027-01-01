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

Lean の反例: `f-holes/FirmDepth.lean` の `sh_cannot_begin`。`firm` をどう選んでも、`sh` の入口で `Rely` と `ApartEntry` は同時に成り立たない（一般の形は `no_firm`）。

## 直し方
`firm` を、深さと場所の種類を見る関係にする。

    firm : Nat → Nat → Loc → Prop     -- x から d 回で、この場所（大域変数 n・ノード・文字列）に、よその手で届くかもしれない

初めの案は「届く参照」だったが、場所にした。参照にすると、後から作られたノードを入口で名指しできない。

- `From` の `.out x d, k` : `outs x d k ∨ ∃ l, firm x d l ∧ 2 ≤ d ∧ Spot g l k ∧ Firm g k`（`Spot`: k はその場所の物）。
- `Rely.shown` : `outs y d k` で k が大域変数かノードなら、その場所の表の loan の場所は全部 `firm y (min (d+1) 3)`。
- `Tab.far`（新しい）: `firm x d k` で、表が k から l へ導くなら `firm x (min (d+1) 3) l`。
- `noin : firm x d l → (.out x d, m) ∉ inner`。

G は入口で、`firm` を上の2つの規則で閉じた一番小さい関係に取る（`firmAt`）。

## noin が判定から出る事
確かめた（`firm_noin`、公理は propext / Classical.choice / Quot.sound だけ）。`seenAs` は `firmAt` と同じ表を同じ順でたどるので、答えの中に必ずその場所か、呼び出し元の firm な場所がある。前者なら R4 が断り、後者なら判定が呼び出し元の `inner` に書くので、呼び出し元の `noin` に戻る。

要る検査が1つ: 呼び出し元の `Sum.inner` に大域変数・ノード・文字列そのものが無い。判定の答えを見れば分かる。見本2,023件のうち受理612件では全部成り立つ。受理した時に必ず成り立つ事の証明はしていない。

## 結果
直した形で、証明は全部通る（entry-conditions-ja.md）。

## 確かめていない事
クロージャの捕まえた変数。
