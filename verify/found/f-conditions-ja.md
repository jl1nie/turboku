# F の前提は、満たせるか

2027-01-02、`verify-codex-proof`。`f_scoped_right` は `FLocalContracts B pr` を仮定する。その仮定がそもそも満たせるかを小さなプログラムで調べた。

## 結論

- 直す前(519889a / fd06fbc)は満たせなかった。足りない条件は9つ。1〜7は Lean の反例があり、8と9は推論だけ。
- 直した後は満たせる。`EventWitness.lean` の4つのプログラムは、`Right pr 0` を仮定なしで証明した。公理は propext / Classical.choice / Quot.sound だけ。
  - `main_right`:`let mut x = 1; x = 2;`
  - `loop_right`:`while x < 3 { x = x + 1; }`(同じ変数の2回目の定義)
  - `calls_right`:整数を受け取り整数を返す関数の呼び出し
  - `swaps_right`:整数の `replace`
- 4つは `int_right : p.Checked → Right p.pr 0` の例。整数だけの関数からなるプログラムなら、各事象で判定が知る事(`facts`)を書けば、残りは `decide` で済む。
- 判定が危険なプログラムを通す、という話ではない。事象の入口の条件が弱く、後の前提がそこから出なかった。

## 穴と直し方

反例は直す前の `.olean` に対して通る(`found/f-holes/`、7 は `Junk.lean`、1 は `mini-contract-counterexample.lean`)。今の定義では通らない。

| | 満たせなかった前提 | 反例 | 直し方 |
|---|---|---|---|
| 1 | `AssignAfterContracts.arena` | `mini_contracts_not_inhabited` | `LiveBase.arenas : ArenasOk`。ノードの持ち主は型の中にアリーナを含む物だけ。`arenaTy` が false の変数はそこから出る(`LiveBase.no_arena`) |
| 2 | 枠のない変数への全体代入 | `Holes.put_breaks` | `ScopedBoundary.bound`。枠を持つ名前の静的な表 |
| 3 | `TypCore.globTy` の n=0 | `Holes.no_entry` | `0 < n` の時だけ。`Rooted` の `.glob n` も同じ |
| 4 | `EndLocal` の `o ≠ 0` | `Holes.end_local_false` | `LiveBase.globals_pos` |
| 5 | `ApartEntry.one` | `Holes.entry_false` | `ScopedBoundary.entry`。G が関数の入口で1回だけ示す |
| 6 | `PutWholeSide.literal`(真偽値) | `HoleLit.literal_false` | `ScopedBoundary.lit`。直前の事象が入れた定数。直前が `def_ x .same [lit n]` である事の検査だけで済む |
| 7 | `CoreGuardRule`(条件の中の数) | `HoleJunk.guard_false` | 前提に `Settled g ρ s` を足す。入口の `Live` が持っている |
| 8 | 呼んだ先が呼び出し元の変数を変えない事(`CallFrameRule`) | なし。`Ret k g v s` は終わりの状態しか語れない | `ScopedBoundary.also` と `FLocalContracts.runs`。実行全体で別に示した事を、呼び出しの所で使える |
| 9 | 名前が複数の `open`(`ManyNumOpenSite` の、覚えた場所がどのメモリでも合う事) | なし。名前が1つでもあれば満たせない | 実際に着いたメモリだけで言う `OpenNamesRules`。`ManyNumOpenSite` は消した |

2・5・6 は事象ごとの証明には入れず、`EventGuard.step_same` で1回だけ運ぶ。事象の続きは `to` の先へ、名前を `binds` だけ変えて呼ばれる、という機械の性質。

`Live.inj` は捕まえた変数も含む `Live.injective` に強めた。呼び出しの契約(`ScopedCallCoreRule` など)の結果に `ArenasOk` が増えた。

## 使う側の部品

- `EventPlain.lean`:整数を変数に入れた後の印と数(`Aside`)を、判定の2つの fact の検査だけから出す(`carriesMarks`, `carriesNums`)。
- `EventIntSite.lean` / `EventIntCall.lean` / `EventIntSwap.lean`:整数だけの関数の各 Site を、`decide` できる検査から作る。
- `EventIntEntry.lean`:`int_entry`。呼ばれた関数の最初の事象で `AtCore` と `Live` が成り立つ。呼び出し元は `good_of` で、その前提を `AtCore` と `Live` から出す。main も同じ定理(`GoodMem.main`)。
- `EventIntRun.lean`:`run_keeps`。呼び出しは、始まる前からある変数を変えない(`Calm`)。判定を使わず、機械だけで示す。
- `EventIntCall.lean` の `call_back`:呼び出しから戻った所で、呼び出し元の `AtCore` と `Live` が元に戻る。
- `EventIntProg.lean` / `EventIntRight.lean`:上をまとめた `IntProg.contracts : p.Checked → FLocalContracts p.B p.pr`。
- `EventFInduction*` の途中段階(`RemainingF`, `FRequirements`, `FRequirementsNext`, `FRequirementsRead`)は消し、`FLocalContracts.parts` で直接つないだ。

## ほかに広げた所

- 参照をたどって読む道は、前は `ThereCoreFor` か「まだアリーナを作り直していない」事を求めていた。今は `FindReady`(道に参照が無いか、`Ku.G.Renewed`)。
- 配列の要素への `put` の、添字の検査の条件は、判定に文句が無い事から出る。前提から外した。
- 生のポインタ `*T` へ貸して変数に持つ形。値の形を1つ足した(`Fits.raw`)。先に何があるかは何も言わない。ほかの出来事の証明はそのまま通り、4つの例も仮定なしのまま。
- `def_` の型の条件は、コンパイラが繰り返しのために作る見方も受ける検査(`makeShapeExtended`)に替えた。前の検査はその見方を断るので、そこは満たせなかった。

どの形に定理があるかの数は `f-forms-ja.md`、残る前提の一覧は `f-contracts-ja.md`。

## ビルド

Lean 4.37.1。今の枝の326本が、空の状態から全部通る。`f_scoped_right` と4つの例の公理は上の3つだけ。

## まだ

参照・構造体・列挙・配列・リスト・アリーナ・クロージャを含む例。全分岐の網羅(I)、G、H、判定そのものの正しさ、コンパイラ。
