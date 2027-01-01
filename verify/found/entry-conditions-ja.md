# 関数の入口で満たせなかった4つの前提（2027-01-02）

F の前提のうち、判定が受理して正しく動くプログラムの関数の入口で成り立たない物が4つあった。どれも判定の穴ではない（壊れる例ではない）。4つとも、判定が実際に確かめている事だけを言う形に直した。例は firm-depth-examples.txt と entry-examples.txt。

| 前提 | 成り立たない例 | 直した形 | 直す前の形の反例（f-holes/） |
|---|---|---|---|
| `Rely.shown` と `ApartEntry.noin` | リストの中の、大域変数へのスライス | `firm` が、何段目の先か（d）と、どの場所か（大域変数・ノード・文字列）も見る。詳しくは firm-depth-ja.md | `FirmDepth.lean` の `sh_cannot_begin` |
| `Cov.stale` | 大域変数を、先に書いてから見る関数 | 大域変数については、入口で要ると要約が言う物（`Sum.needs` → `Call.asks`）か、この呼び出しの中で入れ直した物だけ | `Entry.lean` の `again_cannot_begin` |
| `Cov.outs` | 参照の先の候補の1つが使えなくなった後、そこを見ない関数へ渡す | 使えなくなっていない間だけ、先が生きている事を言う。大域変数・文字列・ノードの先は、使えなくなった後も生きている | `Entry.lean` の `look_cannot_begin`（呼ぶ側の `caller_knows`） |
| `Rely.over` | `two(&mut h, &h.n, &b)` で `p.r` だけを書く | 書く場所の全部の道ではなく、要約の `writes` に載る道だけ（`Listed`） | `Over.lean` の `two_cannot_begin` |

`Entry.lean` と `FirmDepth.lean` は直す前の定義の上の反例なので、この変更の1つ前のコミットで組む。`Over.lean` は直す前の形を自分で定めていて、今の定義の上で組める。

## 確かめた事
- 証明の322本が全部通る。sorry なし。`f_scoped_right` の公理は propext・Classical.choice・Quot.sound だけ。
- 例の判定と機械: 表の例は受理、機械は12通りの入力で壊れない。大域変数を先に見る形は、判定が断り、機械でも壊れる。
- `noin` が判定の R4 から出る事（`GNoin.lean` の `firm_noin`）。

## 確かめていない事
- `FContractsCheck.lean`（前提の一覧がそろっているかの検査）は、手元の Lean に `import Lean` が無く組めていない。新しい名前 `Spot`・`On`・`Call.asks`・`Listed` は手で足した。
- 4つの形が、どの関数の入口でも本当に成り立つ事。次の仕事（`GEntry`）で証明する。5つ目が無いかは、入口の全部の欄の表（g-entry-ja.md）を先に作って確かめる。
