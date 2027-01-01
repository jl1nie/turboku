# 機械の甘い所の直し: 欄だけを書いた時も、アリーナのノードが消える（2027-01-02）

## 何が甘かったか
`Base.St.write` は、物を丸ごと書いた時（`way` が空）だけ、その物のアリーナのノードを消す。`h.a = arena.new(…)` や `replace(&mut h.a, …)` でも同じ記憶が配り直されるが、機械は何もせず、古いノードを読んでも「壊れた」にならなかった。判定はどれも断っていたので、判定の穴ではない。弱かったのは定理の方（機械がそもそも壊れを見ない）。

## 直し
- `Base.Ev` に `anew : Bool := false` を足した。「書く値の型にアリーナがある」という意味で、型から決まる（`Judge.writesArena`、付けるのは `Load`）。`Do` の形は変えていない。
- `step` の `put` と `swap` は `St.writeAnew e.anew` で書く。印があれば、書いた直後に、その物のアリーナのノードを消す。丸ごとの時に `write` が自分で消すのはそのまま（印を付け忘れても前より甘くならない）。
- `fill` には付けていない。`fill` は、まだ値の無い記憶に初めて書く出来事で（`*ref(raw) = x` の形）、判定もここでは始め直しと見ない。丸ごとの時は今までどおり消える。欄の中への `fill` でアリーナの古いノードが残る形があるかは、調べていない。
- 補題: `writeAnew_no`（印が無ければ `write` と同じ）、`writeAnew_whole`（丸ごとなら印があってもなくても同じ）、`writeAnew_ok`（あれば、書いてから消した物）。

## F への影響
`put_machine` と `swap_machine` に `fresh : e.anew = false` が要る。`PutSite` と `SwapSite` の6つの形、`put_int_site` に欄（引数）が1つ増えた。どれもアリーナの無い型の時の物なので、実際のプログラムでは `writesArena … = false` から出る。アリーナの丸ごと書き込み（`put_arena_root_event_core`）は `writeAnew_whole` を使い、印に何も求めない。

## 確かめた事
- 空からではなく、変わった所から先の全部: 453本中453本通過、`sorry` なし、公理は3つだけ。`WitnessMain.right` と `EventFInductionAll` も通る。
- arena-inside-examples.txt（22例に field replace を足した）: field part、field set、nested inner set、field replace が、機械で 12/12 の「ok」から 12/12 の「gone」になった。ほかの例は前と同じ。
- 標本1,670本（木1,656）: 判定の差0、受理681、受理して壊れる・片付け忘れ0。機械の結果が変わったのは6本で、どれも判定が断る物。
- していない事: 全部の例（13,662本）でのかけ直し、リポジトリのテスト。

## 残り
`def`、呼び出しの結果、`swap` の古い値が、アリーナを含む変数に入る所（`Base.set`）は丸ごとなので消えるが、判定は始め直しと見ない。標本2,022本で、`begin_` を挟まずに2度入る所は0だった。I の段で、これを実行できる検査として書く（F の `AssignAfterContracts.arena` がここから出る）。
