# F 出来事の組み合わせ

基準版: `ca2abb3ccf1872f0e91510a20efdd57b75f73b00` (verify-lean)。作業枝: verify-codex-proof。

## 用意の確認

Lean 4.37.1（6be762c）・Mathlibなし。指定の NumLink, NumRight, Lend, Kept, OwnerRun, OwnerTable, Theorems から import を再帰的にたどった41ファイルを、依存順に `LEAN_PATH=out lean -o out/Ku/X.olean Ku/X.lean` で訳した。41/41 完了。元のファイルの `sorry` / 新規 axiom 宣言は0、コンパイルのエラー・sorry警告・sorryAx は0。既存の #print axioms は propext、Classical.choice、Quot.sound の範囲。

注意: 個別に41ファイルは通るが、NumLink と Kept を同じファイルから import すると `Ku.Cover.Out` が重複する。既存ファイルを変えないため F の核は NumLink, Lend, Steps, Theorems を import。Kept/OwnerRun と最後に結合する所で、どちらかの Out の名前を変更するか名前空間を分離する必要がある（Iで要検討）。

## 共通の文

`Ku/EventCore.lean`:

- `Safe r Q`: .bad は偽、.stop は真、.ok a は Q a。Theorems.Inv.does の一つの結果と同じ形。
- `Before c g ρ st w`: Cov・Typ・Tab。判定の前の Fact と機械の状態が対応する。
- 実際の `Judge.does node (some e.gone)` をイベント固有の前半と、固定の cleanup (`cleanJ e.gone`) に分ける。機械側は `step_ev` で `Base.step` と `evE` を結び、前半から `doneE` / `onE` へ進む。
- 前半の定理の目標は、判定が Ok で事実 f を更新する時、機械の操作が bad にならず、成功した状態・環境でその事実の Cov が成り立つこと。次のイベントに渡す所は `go_cov`、通常の分岐は `on_cov`、片付けを含む共通の終端は `done_cov` で接続する。
- cleanup と分岐の仮定はイベントそのものの安全性を仮定しない。タグを読む分岐は別の証明が必要。

### 名前付きの仮定

| 名前 | 受け持つ内容 |
|---|---|
| CleanRule (G/H/Iの片付け) | rest (.vars e.gone ρ) が壊れず、judge の cleanJ 後の Fact の Cov を返す。関数呼出し、印・arena、数の更新は別の証明。 |
| GuardRule (I) | 数式で分岐する時、NumLink.Out（停止または Same な状態で数を得る）。 |
| EdgeRule (I + 帰納仮定) | 後続イベントに渡す Fact の弱化・表の対応と、その rest の安全な実行。 |
| Apart / Rely (G) | 既存 E の書き込み証明の引数の別名・関数表の条件。 |
| Aside (H/I) | 既存 E の印と数の知識。 |

## begin と def での試行

| 出来事 | 訳せた部分 | 未完の部分 |
|---|---|---|
| begin | begin_machine: step を new と doneE に分ける。begin_judge: Judge.does と beginJ/cleanJ の厳密な等式。tri_begin: tri_leaves を組み合わせ、Went と最終の VF を得る。 | new で環境に新しい変数が追加される時に Cov を移す補題。既存 gets_cov/wr は元の環境・同じ対象を前提とするので、割り当て追加は別に示す必要がある。 |
| def | def_machine: makes/built/set/doneE に分解。def_literal_parts / def_literal_machine: 数のリテラルの機械前半。def_store_cov: 既存の変数に書く場合、tri_gets_f と gets_cov を結合し、書いた後の Cov を得る。 | Judge.does の parts/mapM, how の構築、値の一時保持、移動・借用・クロージャと新規割り当ての結合。 |

上の試行は sorry / 追加 axiom なし。すべての定理に #print axioms を付けた。未完のイベントを「済み」には数えない。現在 23イベント中、完全な個別イベントはまだ0、共通の末尾と begin/def の部品が通った段階。

既存の定義・機械・判定・runは変更していない。

## put, swap, look, aim

| 出来事 | 通った部分 | 残り |
|---|---|---|
| put | EventPut.put_machine（hand→kept→cleanup→place→write→on の等式）、put_write_cov（Eの書込み・Apart/Rely/Asideの結合）。 | hand/kept と judge の前半を結合して Wr・Acts・Sto を構成する。 |
| swap | EventSwap.swap_machine（実際の順序）、swap_old（Found' の非bareの場合、古い値の読出しが成功し none ではない）。 | 二つの書込みと、古い値の持ち主の整合・judge の対応。 |
| look | EventRead.look_shallow（there の実際の結果から readP/saw の Cov を得て、done_cov につなぐ。浅い読みの条件付き event）。 | deep=true の whole を judge.deep と結ぶ。 |
| aim | EventAim.event_aim。実際の judge の aimJ (find→全候補の usableAt) と機械の place/read を結合。root が値なしの場合、judge が拒否する形であることも tri_aim 内で示した。成功時の Cov を共通の cleanup/edge につなぐ。 | I: ReadType（型・根・番号）、Ok の前後、残りの辺の事実と cleanup の仮定を、採用されたプログラム全体から与える。 |

**現時点のFの個別本体:** aim 1/23（名前付き共通仮定の下で本体を証明）。look は浅い場合のみ。begin, def, put, swap は部品のみで未完。全体の Theorems.event と Parts を完成したとは言わない。全追加定理の #print axioms は許された範囲内、sorryAx なし。

- join: EventJoin.event_join と join_judge 通過。機械は doneE、判定は cleanJ に厳密に一致。共通仮定下の本体は 2/23。

- either: EventEither.event_either と either_judge 通過。機械は doneE、判定は cleanJ に厳密に一致。共通仮定下の本体は 3/23。

- head: EventHead.event_head と head_judge 通過。機械は doneE、判定は cleanJ に厳密に一致。共通仮定下の本体は 4/23。

- out: EventOut.event_out と out_judge 通過。機械は doneE、判定は cleanJ に厳密に一致。共通仮定下の本体は 5/23。

- point: EventPoint.event_point と point_judge 通過。機械は doneE、判定は cleanJ に厳密に一致。共通仮定下の本体は 6/23。

## drop / tag
- drop: event_drop、drop_judge が通った。明示的 drop と通常 cleanup の順序を結んだ。DropRule (G/H/I: 一つの destructor の呼出し・印・数の保持) を加えた。共通仮定下の個別本体 7/23。
- tag: tag_machine, tag_judge, tag_read が通った。実際の判定 there と機械の place/read を E で結んだ。残りは Asked の構築（hot の証拠、zero slice の除外）と cleanup 後の discriminant 読み直し、enum の型と辺の対応。未完。

## end / turn / fail / check
- end, turn, fail: 共通 endsJ と Judge.does の等式、および Base.step の共通分解が通った。単独変数の Env.ends を E の Left に還元し、gone_cov から ends_one_cov を得た。複数変数の kill と判定ループ、Lone / Tab / Went / Aside の構成が残るため3件とも未完。
- check: check_machine, check_eval, check_guard, check_learn が通った。実際の二つの数の評価で Same と Num.Ev を得て、inside_right で省略された検査の安全性、behind_right で成功後の Cov の nums 更新を示した。I の Counts, Settled, NumTy, fine, inside の証拠と Judge.does 内の checkJ/cleanup への接続は残る。未完。
