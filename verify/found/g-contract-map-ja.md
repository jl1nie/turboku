# G の下調べ：関数の要約と呼び出しの契約

2027-01-02、verify-codex-proof。ソース読解の対応表であり、G の証明完了を意味しない。F の既存ファイル、Site、FLocalContracts、判定、機械は変更しない。

約束の一覧と import する1ファイル(`FContracts.lean`)は `f-contracts-ja.md`。

## 1. 境界

`Judge.Sum` は呼び出し元から見える効果の要約で、`Judge.Tables` は sums / globs / nodes / gets / given を持つ。呼び出し元の fact から引数のローンを `seenAs` で具体化し、`calls` が要約を反映する。G では、実際の引数値と選ばれた関数に対してその反映が機械の実際の動きを覆うことを示す。任意の状態・値に同じ契約を要求して空虚にしない。

F の入口・出口となる既存定義：

- `FCall.lean: ScopedCallCoreRule`：引数の実際の fold と whoE、PayloadsGood、AtCore、Live、到達集合 xs、実際に選ばれたコードと捕捉 EnvT を受け、実際の rest (.call ...) の Safe、Grown、Called、TypCore、Tab、Fine、asked/small の保存、Settled、More を返す。
- `FCall.lean: Called`：呼び出し後の Cov、戻り値の Said / Fits、Got の full、comes=true。結果を変数へ入れる Base.set / Judge.gets は F の役目。
- `FCall.lean: CallFrameRule`：同じ実行の成功時、呼び出し元の mine 変数が指す生存中の物は引き続き生存する（値を不変にせよとは要求しない）。Live.call_frame がこの条件を使用する。
- `Writes.lean: Apart`：別の名前で触れる物を壊さない条件。`EventMineApart.lean: apart_mine` は TypCore/Live/mine と ApartEntry を受けて導く。残りの外側への書き込みの Apart は G の入口・要約の契約が要る。

## 2. Sum の全欄

| 欄 | Judge.calls での役割 | G/H の証明義務・使う契約 |
|---|---|---|
| writes | 書く Loc/way と形の変化 turn を具体化、R8 で touch と突合、write を反映 | 実際の書き込みを覆う。Apart.base/other の es と道の対応、Called.cov。 |
| touch | 使用する場所、looks/touch/act read | g.hot の候補、呼出中の別名の使用を覆い Apart.alone/base/other と対応。深い look と入れ子の呼び出しを含む。 |
| past | 作り直し後の使用を具体化、node を拒否、外の場所へ伝播 | EntryPast と呼出側からの非node保証（必要なら firm 先も）。型の toNode=false だけでは出さない。 |
| inner | enum/list 内側の参照と形の印、R4 と転送 | g.inner と一致させ、Apart.noin/other、writes の turn との非衝突。 |
| stores | 書いた先の loan を as_ で置換して store | 外への参照の Said/Val'、There/Firm、Cov。安全なノード参照の書き込みを一律禁止しない。 |
| funs | 書いた先の関数コードを store | Val'.codes と Tab、実際の whoE の候補、捕捉環境と到達範囲。 |
| res | 戻り値の loans/codes を as_ で具体化 | Called.said/fits/full と戻り値 ScalarReady。 |
| from_ | 戻り値の由来、oldOf により年齢を伝播 | 戻り値の参照来歴、ノード/印の関係。 |
| older | 以前に存在したノードを返し得る | sure の弱化と正しい年齢範囲。H と接続。 |
| made | 作ったノードが最後に届く先と arena 候補 | Grown の新しい物の型・node、H の印/arena と新規作成の対応。 |
| olds | 以前のノードを入れた先 | 既存ノードの来歴、年齢の上界。 |
| rooms | ノードを作る arena の候補 | H の arena 名と実体の対応、呼び出しを越える作成効果。 |
| anew | arena の作り直し | H の kill と Cov/Typ/Said の保存、past の禁止条件。CallFrameRule は変数物の非node性から独立に示す。 |
| calls | 呼び出す関数引数 | meanwhile と実際の選択、held/reached の衝突。G の相互再帰で選択された呼び先・引数の契約を合成。 |
| backs | 受け取って巻き戻した印 | H の back と、若いノードが使用されない条件。 |
| keeps | 結果等に残した印 | H の印の名前変更、保持、Said。 |
| swaps | 外の場所の印を別の印に変える | H の印の生存・入れ替え、別名の条件。 |
| puts | 引数から持ち込んだ印が最後にある場所 | H の移動と名前付け、元の印との対応。 |
| mark | ここで作った結果の印、arena候補 | H の戻り値との関係、割当後の名前変更。 |
| last | 最後に用いた arena 候補 | H の last と実際の実行時状態の対応。 |
| idle | メモリを与えない道もある | 両分岐を覆うHの効果。 |
| comes | 正常に戻る道がある | 成功時のみ Called.comes=true；停止の扱いは Safe の定義に従う。 |
| needs | 以前のグローバル値を読む | 入口のグローバル健全性、looks/stale、Apart のグローバルとの衝突。 |
| sets | 正常帰還時に更新済みのグローバル | fresh の更新と stale の解除、正常帰還する道での保証。 |
| leaves | 巻き戻し等で古くなる場所 | H の kill/古い参照の記録、Cov の .bad と使用禁止。 |

Sum.join は大部分の欄を和集合で弱めるが、sets は正常帰還する枝の共通集合、mark は oneOf による合流。res.has は full にする。単なる全欄 union の証明では不足。Sum.less は closure の引数連鎖から外へ見える効果を除くため、その除去分は呼び先の meanwhile 側で回収する義務がある。

## 3. Tables と Call の意味づけ

- sums：各関数の上記要約を、I が検査した fact 表/辺に対する全経路の帰納から導く。
- globs / nodes：そこに置かれる VF（loans/codes/has/free）を型付き実値に対応させる。node の来歴・firm は H/G の連携。
- gets：実際に引数・捕捉へ渡るコードが集合に含まれる。EnvT と実値の来歴を使う。候補集合だけでは実行中のクロージャを一意に決められない。
- given：数の情報の入口。実際の args の値が数の範囲に入ることを I の数検査と G の呼出入口で接続する。

Call.start, globs, mine, S, T は呼び出し入口で固定し、Grown は T の拡張だけを許す。outs は実引数から届く具体的 Ref（深さ d）を表し、firm はその実際の道が形変化で無効にならない条件から選ぶ。hot は要約 touch と自分の場所に合わせ、inner は Sum.inner に合わせる。必要なのはその関数が実際に使用する道についての契約であり、すべての可能な outs を無条件に排除することではない。

## 4. Apart の各欄

| 欄 | 入口で要るもの |
|---|---|
| own | mine の新規変数物の一意性、外部名との分離。Live.inj、start と非nodeの型から導く部分。 |
| vars | 外から別名で書く場所がスロット物そのものと重ならない。捕捉を含め、実際の caller mapping と R8/R14 が要る。 |
| alone | その変数を書いている間、hot/Still の別名が同じ物を指さない。 |
| one | exact out は実 Ref が一意、d<2。ApartEntry.one として残り、入口の outs の定義で示す。 |
| noin | firm の out は inner の印に含まれない。ApartEntry.noin；firm の実際の意味と inner の契約で出す。 |
| base | 外側を変える書き込みが hot な out の途中の variant/list 形を壊さない。writes/touch/inner の具体化と R8 の比較。 |
| other | 別名で届く参照の insides が書き込みによって変わらない。writes と inner の照合、R8/R14 と道の対応。 |

mine への書き込みには既存 apart_mine を使える。外側や captured への書き込みの proof は別に必要。実行中の holder の候補修正は CI で評価中で、実際の closure の値・捕捉来歴の証明は未完。

## 5. 推奨の G 証明順

1. 実際の引数・捕捉・外部関数と、Call の start/outs/mine/hot/inner/S/T を構成し、型・値・数・入れ子の契約を満たす入口補題。呼出先の候補は EventScopeCall.who_scoped_core / direct_call_scope_check / dynamic_call_scope を使う。後片付けの .own k の来歴から cleanupScopeCheck を示す必要がある。
2. 呼び出しの frame：I の mine 検査と変数の物の非node性、実際の呼び先の入口での slot 分離から、callee の end/turn/fail、arena kill、入れ子の call、後片付けの .own を通して KeepsCallerSlots を帰納。捕捉スロットを callee mine に含ませない。CallFrameRule を独立に閉じる。
3. 書き込みの要約：seenAs が実 Ref と対応すること、writes/touch/inner の R8/R14 と道の安全性を補題にして Apart を構成。別名の許される場合も保持する。
4. stores/funs/res の値の来歴、戻り値 ScalarReady、Called と Grown、TypCore/Tab/Fine/Settled の継承を合成。H の印・arena 関連は名前付きにして別証明と接続する。
5. 実際に選ばれた rest の燃料に関する帰納（再帰・相互再帰・クロージャ・後片付け）。ScopedCallCoreRule と CallFrameRule を同じ成功実行について得る。外部関数は Library.Promise / Owner.Promised の契約から証明または明示的な仮定にする。OutsideSmall は約束から出る。
6. I の最終 fact 表の閉包/到達/cleanup replay を結ぶ。EventGoneReplay の検査と反映補題はあるが solve が必ず証明書を出すことは別義務。H の Aside/Masks/MarksOk も未証明として明記。

注意：この対応表は未証明の契約が空虚でないことを保証しない。Claude 側の具体的な証人と照合してから定義を確定する。今回の空の out CI は CallLink.lean で失敗しているため、既存の補題が現在の全体ビルドで再確認できたとは扱わない。
