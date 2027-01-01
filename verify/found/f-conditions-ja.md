# F の前提は、満たせるか

2027-01-02、`verify-codex-proof`。`f_scoped_right` は `FLocalContracts B pr` を仮定する。その仮定がそもそも満たせるかを小さなプログラムで調べた。

## 結論

- 直す前(519889a / fd06fbc)は満たせなかった。足りない条件が6つあり、どれも Lean の反例がある。
- 直した後は満たせる。`EventWitnessMain.right : Right pr 0` は仮定なしで証明した定理(`let mut x = 1; x = 2;` の main)。公理は propext / Classical.choice / Quot.sound だけ。
- 判定が危険なプログラムを通す、という話ではない。事象の入口の条件が弱く、後の前提がそこから出なかった。

## 穴と直し方

反例は直す前の `.olean` に対して通る(`found/f-holes/`、1 は `mini-contract-counterexample.lean`)。今の定義では通らない。

| | 満たせなかった前提 | 反例 | 直し方 |
|---|---|---|---|
| 1 | `AssignAfterContracts.arena` | `mini_contracts_not_inhabited` | `LiveBase.arenas : ArenasOk`。ノードの持ち主は型の中にアリーナを含む物だけ。`arenaTy` が false の変数はそこから出る(`LiveBase.no_arena`) |
| 2 | 枠のない変数への全体代入 | `Holes.put_breaks` | `ScopedBoundary.bound`。枠を持つ名前の静的な表 |
| 3 | `TypCore.globTy` の n=0 | `Holes.no_entry` | `0 < n` の時だけ。`Rooted` の `.glob n` も同じ |
| 4 | `EndLocal` の `o ≠ 0` | `Holes.end_local_false` | `LiveBase.globals_pos` |
| 5 | `ApartEntry.one` | `Holes.entry_false` | `ScopedBoundary.entry`。G が関数の入口で1回だけ示す |
| 6 | `PutWholeSide.literal`(真偽値) | `HoleLit.literal_false` | `ScopedBoundary.lit`。直前の事象が入れた定数。直前が `def_ x .same [lit n]` である事の検査だけで済む |

2・5・6 は事象ごとの証明には入れず、`EventGuard.step_same` で1回だけ運ぶ。事象の続きは `to` の先へ、名前を `binds` だけ変えて呼ばれる、という機械の性質。

`Live.inj` は捕まえた変数も含む `Live.injective` に強めた。呼び出しの契約(`ScopedCallCoreRule` など)の結果に `ArenasOk` が増えた。

## 使う側の部品

- `EventPlain.lean`:整数を変数に入れた後の印と数(`Aside`)を、判定の2つの fact の検査だけから出す(`carriesMarks`, `carriesNums`)。
- `EventIntSite.lean`:整数だけの関数の `DefSite` / `PutSite` / `RetSite` を、`decide` できる検査から作る。
- `EventMainEntry.lean`:大域変数のないプログラムの入口で `AtCore` と `Live` が成り立つ。
- `EventFInduction*` の途中段階(`RemainingF`, `FRequirements`, `FRequirementsNext`, `FRequirementsRead`)は消し、`FLocalContracts.parts` で直接つないだ。

## ビルド

Lean 4.37.1、`Ku/*.lean` 450本のうち448本が通る。通らない2本は前からの物で、`EventFInductionAll` の外:`Review.lean`(`Do.change` の引数が足りない)、`CallLink.lean`(`Loc.out` と `Cov` の変更に追いついていない)。G で直す物として残す。

## まだ

while、関数の呼び出し、swap の例。全分岐の網羅(I)、G、H、判定そのものの正しさ、コンパイラ。
