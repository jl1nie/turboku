# F 出来事の組み合わせ

> ファイル名は並べ直す前の物。今の名前は `f-files-ja.md` の表にある。

基準版: `ca2abb3ccf1872f0e91510a20efdd57b75f73b00` (verify-lean)。作業枝: verify-codex-proof。

## mask の共通部品（new / fill は未完）

EventMask.lean: 判定本体の事実を変更せず、初期化待ちの変数一つだけを proof 側の mask で bad と読む。mask_cov / mask_at は既存の Cov / At から導出し、unmask_cov / unmask_at は当該変数の presence と Val' を戻せば元の不変条件に復帰する。Pending は機械上の実在する空の生きたアリーナ節点を要求する。MaskEdgeFacts は実際の goes の辺ごとに、mask 後の has とサイズ、元の判定の full を要求し、masked_edge_of が帰納仮定から MaskEdgeRule を導く。I で pending の位置と辺の条件を導く必要がある。new / fill 全体の証明にはまだ数えない。Lean 4.37.1、sorry なし、#print axioms は標準のみ。

EventUnmask.lean: filled_there は実際の節点内容が非 none で、格納値の参照が There を満たすと、節点の到達先全体も There を満たすことを Reach の帰納法で証明する。root_tells と filled_handle_val により node loan に対応する Val' を導出し、unmask_filled は実際のハンドルと格納後の read から mask を外して通常の At に戻す。fill の書込み自体の保存証明と Judge の対応は残る。#print axioms は標準のみ。

EventFillNodeCov.lean / EventFillCompleteNode.lean: E の put_cov_nested の空の根に対する制限を、Wr.isVar により node loan の書込み先は変数でないことから解除した別定理 put_cov_node_or_nested を追加。mask_sto は実際の Sto が mask と両立し、mask_fill_free は既存の書込み条件から従う。masked_fill_write は実際の fillStores と Wr から mask 後の Cov を導く。fill_node_unmask では PendingAt、実際の root write、実際の store loop と型・表・Aside の条件から、書いた値の read、ハンドル不変、格納した子の There を証明し、通常の At へ復帰する。残りは hand と place の前段を mask に対応させ、Wr の構成、Typ/Tab の保存および clean/edge と接続すること。fill 全体は未完。標準3公理のみ。

EventAllocatePending.lean: 実際の Part.new が末尾に追加する空のアリーナ節点を対象に、既存の read / var / There / Val' が保存されることを証明した。新節点の refs は空なので Reach の逆向き移送ができる。pending_alloc_at は Cov・Typ・Tab をそれぞれ導き、既存参照の番地範囲 OldRefBounds も旧 Mem から fits_refs_bounds の帰納法で証明する。新節点を予約済みの型表、旧変数・外の番地・Aside が条件。次は実際の Judge.part .new と Base.set、mask 付きの gets の接続。new 全体は未完。標準3公理のみ。

EventGetMask.lean: 実際の gets の構造を値の Said から独立させた tri_get_shape、mask_got1 を証明。E の gets_cov と fresh_gets_cov の値側を Val' に一般化し、full ではまだ説明できない節点ハンドルにも mask_val_bad を用いて代入できる。set_fresh_pending_cov と set_existing_pending_cov は実際の gets と Base.set に対応し、既存変数の場合も read_write_exists から書込み成功を構成する。いずれも mask 後の Cov を導く。次は C の set_keeps / mem_write から Typ の型部分を導出し、Grown で表を接続、Tab の導出と後段を合わせる。sorry なし・標準公理のみ。

EventTypeKeep.lean: C の mem_write と E の強い Fits の差を明示した。Fits false から Fit_ (= Fits true) への fits_relax、root_write_typed は実際の mem_write の node/text と、旧値の Fits false および root write の新値を合わせて Typed を導出する。node_root_typ は残る G/I の NodeOutDisjoint（node を含まない型の引数由来の out は初期化対象の節点を指さない）だけを要求する。node_root_tab は E の lay / Said / Rely / Kept から Tab を導く。fill_node_unmask_keeps はこれらを用い、書いた後の Typ と Tab を仮定から除去した。標準3公理のみ。なお Kept.lean と NumLink.lean がどちらも Ku.Cover.Out を定義しており、現在 import Ku.Kept と E の同時 import は衝突する。Kept 単独で set_keeps から Objs.le と Fine を返すことは確認済み。既存ファイルの改名は担当者に依頼したので、取り込みまで C/E 同時接続は保留。

EventNewPart.lean: Judge.part .new が marks だけを変え、実際に full + node loan を返すことを judge_new_fact で確認した。new_part_at は新節点追加とその marks 更新を含む At を導く。def x same [new] の両側の実際の分解 new_def_after / new_def_machine も通った。前段 Part.new と代入の mask の接続が可能になった。残る C の表成長と cleanup/edge の pending 予定への接続は未完。

5c5df2a を merge（7b90482）。Kept.OutFit と NumLink.Out の同時 import 成功。EventCLink.lean: set_fine_grown は C の実際の set_keeps、cleanup_fine_grown は Keeps.vars を適用し、U を Grown と Fine に変換する。new_part_fine_grown は C の grows_push で空の node の追加、表の成長、厳密な shared Fits を同時に導く。EventNewPart.lean の new_tail_pending は実際の gets 後の flags/lit の更新で PendingAt を保存する。pending_done_any は実際の清掃・goes_any・MaskEdgeRule を合成する（静的予定は I 側、PendingCleanRule は G/H/I 側）。新たな sorry や公理なし。

EventGrowAt.lean: C の Objs.le による型表成長の時、Tells/Firm/Is/Val' と Cov/Typ/Tab が保存されることを証明。Fits の帰納法で refs と捕捉 code の番地が旧表内であることを導く。新規表に対する種類の整合性は push_kinds、旧番地と asked の境界、H/I の Aside だけ残す。new_part_grown_at は C の mem_push / Fine / Objs.le と実際の Judge.part .new および E の At を同じ T.push 上で接続した。標準3公理のみ。

EventSetType.lean: fresh_set_fine_push は実際の set_keeps が返す U を、未使用の番地だけを同一化して canonical な T.push に移す。fresh_set_pending_at は C の Fine、Grown、E の mask Cov、new_typ/new_tab を同じ表へそろえ、未初期化ハンドルが実在する PendingAt まで証明。existing_set_pending_at も実際の Base.set の成功を構成し set_keeps の表保存、mem_write による strict Typed、var_root_tab による Tab、元の空 node が変更されないことを導く。残る型側の条件は VarOutDisjoint（node を含まない型の out が当該局所変数の番地を指さない）と局所変数の番地境界。post Typ/Tab は仮定しない。標準3公理のみ。

EventNewComplete.lean: **new（def x same [new]）の直進辺の局所本体** を fresh／existing 両方で証明した。event_new_fresh / event_new_existing は実際の Base.step、Judge.does / goes、node の C/E 型表成長、Base.set と gets、mask 付き PendingAt、flags/lit、cleanup と静的予定の辺を一つに接続する。新しい変数の場合 T.push を2回、既存変数の場合1回。後段は PendingCleanRule と MaskEdgeRule を G/H/I の名前付き帰納条件として受ける。post Typ/Tab や Cov の仮定はない。直進 (.any) を I が保証する必要がある。new の局所本体はここまで通ったが、F の全体定理と一般 def/fill は未完。#print axioms は標準3個のみ。

## Live を共通 pre に追加（new 2本の移行）

EventCore.lean の Live は C の Fine と、Call.start = base、外の参照先 < base、mine の変数は base 以上、捕捉変数は global の外かつ base 未満、asked の Shape.place が存在することを保持する。変数の番地上限は Fine.env/mem、asked の番地上限は Fine.ask、外・global の上限は base と Mem.size から導出するので重複させない。Form.pre/post、MaskForm.pre/post、EdgeRule / MaskEdgeRule、CleanRule / PendingCleanRule を Live を渡す形に強化した。PendingFresh は初期化待ち node が今回の call の base 以上であることも保持。既存局所証明は LocalCleanRule / LocalEdgeRule / localPre 等の旧形を明示して保存し、後で順に移行する。

EventLiveState.lean: Live.boundary / Live.var_disjoint / Live.node_disjoint は名前付き状態不変条件から導出。Live.grown_same_env / Live.grown_new_env は C の Fine と Grown、asked の保存を合わせて Live を更新する。EventLiveNew.lean の event_new_fresh_live / event_new_existing_live は new の2本を新共通形へ移行。実際の後段 clean と辺に PendingAt・Live・PendingFresh を全部渡す。Aside は従来の H/I 条件。VarOutDisjoint は mine なら自動導出（捕捉だけ CapturedOutTypes を G の別条件として残す）。

捕捉の調査: captured-new.ku を実際の Rust dump と Lean JudgeRun に通すと taken (rounds 2)。クロージャ内で x = new Node(n) の代入は E begin 4, E def 4 same 1 new, E fill v 4 1 to, E def 9 same take v 4, E put v 1 0 9 となり、捕捉変数 1 へは new の def でなく put で代入される。src/safe/trace.rs の TS::Set → set → whole → named → Do::Put に対応する。new の実際の生成先が常に mine であることは I の lowering 条件として残す。捕捉の put については base だけで VarOutDisjoint を出せないので、G の引数・捕捉・外の番地の型対応を別途検討する必要がある。今回の受理例は免除を一般に証明したことにはならない。

全 Event 71 ファイルを Lean 4.37.1 で個別再コンパイル、sorryAx なし、集約 import 成功。新しい証明の #print axioms は標準のみ。旧局所本体は失わず、Live への移行はまず new 2本のみ（他は Local* として未移行）。

## Live 付き fill の部品

EventMaskedHand.lean: Less を mask と両立させ、実際の there の read が mask Cov を保つ tri_masked_there を証明。数等の非 owner / 非参照 / 非コードの copy source の hand から PendingAt と Said / Fits を得る。EventPendingPlace.lean: 待ちハンドルの実際の Base.place (.var x [.to]) は空節点を読まず根の番地を返し、実際の Judge.find は型 t と node loan を返す（候補は node/raw のみ）。EventLiveFill.lean: node_fill_free はその候補から Free と FillFree を導き、fill_root_live は root write の成功を構成し、C の Fine.write/mem_write、E の fill_node_unmask_keeps を合わせ、通常の At と Live を返す。NodeOutDisjoint は Live の base と PendingFresh から導出。NoArenaAt は H、asked が空であることと pending の full/loan は I、Aside は H/I。fill_after は実際の Judge.does の分解、normal_done_live_any は cleanup と実際の辺に At + Live を渡す。全定理は標準公理のみ。copy source の fill イベント全体の合成は次段。

EventLiveFillComplete.lean: **event_fill_node_plain_live** が通った。非 owner・非参照・非コードの copy source を手に取り、実際の find / place / fillStores / Base.step に沿って root node を初期化し、mask を外す。実際の書込み後の At・Live は C/E から導き、cleanup と実際の goes_any で PendingFresh を取り除いた静的予定へ移行する。条件は source/target 型、I の pending full/loan・asked 空・直進と予定、G/H の Rely/Apart/NoArenaAt、Aside。post Cov/Typ/Tab/Live の追加仮定はない。一般の copy metadata と owner move および通常の nested fill の Live への合成は残る。#print axioms は標準3個のみ。

一般 copy の metadata: EventMaskedHand.lean の masked_hand_copy_exact は actual handMeta / inLoc / fitG を使い、参照や code を含む非 owner に拡張した。event_fill_node_copy_live は plain の型制限（views/shares/fns=false）を除いた root fill 全体。EventMaskedMove.lean の went_mask は pending 以外の source の実際の moveOut に対する Went と mask の両立を証明。move_typ_tab は実際に source が none になる write と Left、C mem_write から Typed/Typ/Tab を導き、masked_hand_move は実際の owner hand から PendingAt・Live・PendingFresh・Said・Fits をすべて返す。owner rule の Lone/NoArenaAt/Off/Aside は G/H/I。最後に root fill と結合する。いずれも標準3公理のみ。

EventLiveFillGeneral.lean: **event_fill_node_live** は root node の初期化 fill について copy と owner move の両方を actual Base.step / Judge.does / goes と合成した。masked_hand_live が source hand の結果として PendingAt + Live + PendingFresh + Said + Fits を返し、実際の pendingPlace の find/place、store、fill_root_live に渡す。後段は mask なしの At + Live と clean/edge。C の Fine や型表の上限、NodeOutDisjoint は Live / PendingFresh から導出し、書いた後の Cov/Typ/Tab/Live を仮定しない。I のコンパイラ対応（root .var y [.to]、直進、pending full/loan、asked 空、source/target 型）、H/G の move 条件、Rely/Apart/NoArenaAt/Aside は残す。一般の nested / 非 pending fill の Live 移行は未完。#print axioms は標準3個のみ。

EventDefSetLive.lean: 通常の def の代入部を任意の Said/Fits の値へ一般化した。fresh_set_at_live は C set_keeps の canonical push と E の事実保存、existing_set_at_live は C の set_keeps / mem_write、E の def_store_cov を用い、post At + Live を導出。assign_live は mine の fresh/既存両方を一つにし、VarOutDisjoint は Live から出す。done_live は強い CleanRule と EdgeRule、実際の selector に Live を渡す。数リテラルの event_def_literal_live をその形で再証明した（state/value の仮定を除去）。一般の makes/built と pending 中の別変数への代入は次段。標準3公理のみ。

EventMaskOtherSet.lean: pending と異なる変数への代入に対して mask_acted / mask_got1_other / mask_got2_other を導出した。fresh_set_other_live / existing_set_other_live / assign_other_live で一般の Said/Fits の値を actual gets / Base.set に渡し、C の set_keeps と E の Cov/Typ/Tab から PendingAt + Live + PendingFresh を保存する。I では pending が full のまま、代入先は mine であることを確認する。new と fill の間にある def が pending を保持できる代入側の証明。一般の makes/built と flags/nums/辺の合成は残る。標準3公理。

EventDefParts.lean: defPartJ / defPartsJ は Judge.does の非クロージャ部分の actual mapM を分解した。def_parts_live は実際の Base.makes の list induction で各 PartRule を合成、値列と Got 列を同じ順で結び Carried（途中の値の strict Fits・Said・full）を維持する。PartsOk は実際の連続する prefix のみの Ok。各 PartRule は未証明の個別条件として残すが、part_literal_rule と part_fn_rule（数リテラルと名前付き関数）は証明済み。Grown と At/Live を全部渡す。一般 def の完成には他の Part の証明、built の strict Fits/Said、実際の gets 前 metadata と後段の接続が必要。

EventDefBuild.lean: Judge の実際の Got.and の fold で各部品の loans/codes が残ること、Carried と整列した値・型・Got の列から付合せを得ることを証明。aggregate_val / aggregate_said は refsL / codesL を各値へ戻し、構築値の Val' と Said（node loan の存在も含む）を導く。strict Fits と併せて struct_built、array_built、alt_built、own_built の4種類が通った。各 field/variant/配列型の対応は既存 Shape の条件。一般 def の残りは他の Part、残る Make、actual metadata prefix/tail の接続。

## NoVarOuts は I の表の性質

EventInitOut.lean: 実際の Judge.begins を開き、数の入口の二重ループと引数・捕捉変数の初期化ループに対して forIn_id_inv を適用し、begins_noVar を証明した。TableNoVar は Form.F の全 Fact に対する性質であり At には加えない。table_outOff は各出来事で必要な OutOff を直接導く。tableFact_noVar は入口・保存する辺・Fact.join による生成の帰納法。残る I の仕事は実際の flow の表（meet を含む）と受理された goes の保存則をこの帰納法につなげること。ここも sorry / 新しい公理なし。

## OutOff の実際の判定による確認（2027-01-01）

結論: **判定は最初の store で拒否する。OutOff を維持する設計は妥当。Cov.outs を弱める必要は今回の例からは認められない。** ループの後で上書きすることによっても、拒否は解消しない。

- 例: [outoff-loop.ku](outoff-loop.ku)。比較: [outoff-loop-ok.ku](outoff-loop-ok.ku)（ループ内で局所 x ではなく引数 safe の参照を置く）。
- verify/run の既存 setup と同じ dumper.patch を作業コピーへ適用し、Rust の dump を実行。その出力を既存 verify/run/judge の JudgeRun.lean（Lean 4.37.1、mode=1, R5=0, seeds=0、判定のみ）に入れた。元の判定/機械/コンパイラは編集していない。
- 実際の出来事列（t_outoff）: #7 begin 4 none、#8 def 4 lit 7、#10 def 5 lend var 4、#11 put out 0.to 5、#17 end 4、#19 turn 4 → #4 head。ループ後 #23 def 7 take var 1、#24 put out 0.to 7、#28 ret。指定された、次周で x が begin され、外の場所を最後に上書きする形を含む。
- 判定結果: outoff_loop = refused, rounds 1、エラー **R6 what the caller has would keep a view of 'x'4 #11**。比較例 outoff_loop_ok = taken, rounds 1。なお旧Rustコンパイラは両方を拒否したが、今回の根拠はLeanの判定の区別。機械は実行していない。
- 直接組んだ同形の Mean.Node も Judge.solve で R6 拒否（#3 put）。その拒否した実行の w.f.outs には var 2 の loan が残り、次の turn で bad になる。つまり **エラーを含む中間状態**では OutOff は成立しない。受理された判定の状態に限定することが重要。
- 根拠: Judge.intoOut は外への格納のたびに v.loans の .var を一律 R6 で拒否し、後で置き換えるか否かを見ない。Fact.outs の初期値は空。Judge.lean の outs を書く部分は intoOut、Fact.join、Cx.actOn（leftOut）の3種。前者は受理された入力に var がなく、後二者は既存の loan 集合の和または has の弱化だけで、新たな .var を作らない。したがって NoVarOuts を受理判定の各状態で保持する不変条件とすれば任意の x の OutOff が出る。
- 新規 EventOutOff.lean: out_check、intoOut_noVar、noVar_joinKey、join_outs_noVar、actOn_outs_noVar、noVar_off を証明。Lean 4.37.1 でコンパイル、標準公理のみ、sorryAx なし。flow 全体を受理条件からこの不変条件へ結ぶ帰納法は I/G の統合で残る。Cover.lean は変更していない。

## def の fresh 制限を外した代入部（2027-01-01）

EventDefForm.lean: def_assign_at は Base.set の既存変数と fresh 割当て両分岐を E の set_cov に結合する（fresh を一律要求しない）。Typed/Tab の代入後条件は state として I/G に明示。さらに数リテラル def x .same [.num (.lit n)] の実際の Judge.does / gets / says / counts / cleanup と Base.step を結び、event_def_literal を通した。数の新評価と範囲は I、Base.set 後の対象変数の値も別の局所条件とし、At 自体を仮定してはいない。その他の Make/Part の合わせ方と new/fill はまだ未完なので def 全体を済みには数えない。Lean 4.37.1、エラー・警告・sorryAx 0。

## 再束縛 begin の証明（2027-01-01）

EventRebind.lean: 新しい Val' を利用し Went の full/maybe に対する Off から new_val_off を証明。none 値は参照/コードを持たず bad 値は構造的な Tells/捕捉変数の証拠が不要。new_begin_rebind と Revised.event_begin は fresh を要求しない。実際の beginJ/cleanup と機械 new の対応、Typ・Tab の輸送、Grown を含む Ret への接続を示した。

G に OutOff（呼出し元の out fact の貸しは、再束縛されるローカル名に依存しない）を明示。Cov.outs の Tells は bad でも要求されるため、ここは Val' の弱化だけでは導けない。I は NewBoundary、Grown した表での事前 At と NewSlot（新規変数の型・非node・非text）、H/I は Aside を用意する。局所本体は17/23、統合は未完。Lean 4.37.1、エラー・警告・sorryAx 0。

## 基準更新 4772f62 の取り込み（2027-01-01）

verify-lean の 4772f6209e17bc846168c7c0e61c0e8c38e88c97 を merge の第2親として取り込んだ。基準側8ファイルは upstream の内容そのまま。Val' の loans と codes 内の外変数条件に non-bad 条件が付く変更を F に反映した。

- EventFillCov, EventFillStep, EventHandGeneral, EventNew, EventLengthFrame, EventFlagEdges の証明を適応。旧 rebound_val_not は削除（仕様変更の意図どおり）。rebound_tells_not は Tells 自体の性質として残した。
- F の全既存 Event ファイルが新基準の Lean 4.37.1 で依存順に通り、一括 import も成功。新規側のエラー・警告・sorryAx・追加 axiom は0。基準側の変更はこの upstream の取り込み以外に行っていない。
- 次は再束縛 begin/def、mask 付き new/fill。change は途中の証明まで保存してある。

## 残り5件・第1段階（2027-01-01）

Cover の反映を待つ begin/def/new/fill の主証明には手を付けず、size/change と put/swap/open の共通部品を進める。

- EventLengthFrame.lean: Narrow・LenValue・LenFrame でスライス短縮とリスト長だけの変更を表現し、実際の root write からフレームを構成。Tells、Firm、Leads、Reach、There、Val'、Flag、Asked、Cov、Typ、Tab の保持を証明した。Cov の H/I 部分は既存の Aside、型の書換え先は Fits、root への書込みでアリーナを壊さないことは NoArenaAt が根拠。一般ネストしたリストの変更はこの段階では未証明。Lean 4.37.1 通過、sorryAx なし。size/change の出来事全体はまだ済みではない。

- size: EventSizeFull.lean の Revised.event_size が通過。Judge.does の num→usable→counts→cleanup を実際の goes と結合し、Base.step の数の評価、変数の実際の非空slice読出し、範囲内短縮の write、AtとGrow/Retの接続を証明。範囲外は通常機械（small=false）で stop。Num.give_right と実メモリの新しい数評価（size_numOf）で数の事実を構成し、LenFrame.marks によりHのAsideも証明から構成した。SizeRules として I の nums 有効・型と full・Settled/Counts/fine・長さ上限65535・通常機械（small=false）、G/H/I の変数別名なし・NoArenaAt を明記。small=true の切り詰め試験機械の特殊分岐は対象外。名前付き条件下の局所本体は16/23（全体の Parts は未完）。Lean 4.37.1、sorryAx/追加axiom/新規警告0。

- change の追加部品: EventCountShape.lean の eraseCount/list_count_set で任意のネスト場所のリスト長変更が他のメモリ構造を変更しないことを示した。EventCountFit.lean の set_count_fit で、変更先のリストが Fits を満たせば、それを含むオブジェクトの厳密な Fits も保持することを示した。EventLengthFrame はこのネストした長さ変更も扱う形へ拡張、size の再コンパイルも成功。Lean 4.37.1、エラー・警告・sorryAx 0。change の実際の Judge.write と数・more の対応、イベント本体はまだ未完。次に指示された Val' 更新の取り込みを優先する。

## レビュー反映の到達点（最新・2027-01-01）

**旧形で局所本体が通った15件すべてを新しい共通形へ移行した（15/15）。** 対象は join / either / head / out / point / aim / look（浅い・深い）/ drop / tag / check / end / turn / fail / call / ret。新しい文は `Ku.Event.Revised`。旧形はまだ未移行の8件の部品・過去の比較のために保存しており、完成数の根拠にはしない。

- `At` の3条件を直接渡し、cleanup は `Grown` を返す。 `Form.pre/post` はそれぞれ存在・全称。結果は関数の Ret に固定し、入れ子の呼出し、終了でも Grown を合成または Ret を元の Call に戻す。
- 数のガードは実際に At がある状態だけ。 `edge_of` は実際の `Judge.goes` の辺の Fact と I の合流条件、帰納仮定から EdgeRule を作る。イベントに与える EdgeRule の根拠を共通の定理にした。
- **辺の更新も実証:** EventBranches / EventFlagEdges / EventTagEdges。無条件枝 selected_any、数式のみ selected_when_empty、一般の when selected_when、tag selected_tag。whenでは実際の flag の値から neverFlags=false、haveFlags の各変数が非空を出し、maybe→full や Num.learn_right を使って辺Factを構成。tagでは判別値から除去されない辺を示し free と asked を更新する。これらは At/選ばれた辺の成立そのものを仮定していない。
- **辺の根拠として I に残るもの:** 実際のノードの what/by_/to/gone と機械との一致、選択時 ends=false、数式の型・評価・fine・Counts・Settled、flags の型（flag_typed_of）、tag の判別値 < judgeAfter.many、合流の EdgeFacts。PickNumber は n=any（pick_number_any）、all=false で実際に評価する式（pick_number_eval）について証明済み。all=true で n≠any の場合はコンパイラが与える意味の確認が残る。
- **G/H/I の残る境界:** CarryCleanRule は Held/記憶した判別値を保存する汎用cleanup契約。G が CallRule / Ret に対応させる。call の setState/引数の whoState、ret の手渡し後 Typ/Tab は I/G の局所条件であり未証明。DeepRule、EndLocal/EndRules、CheckNumbers など以前からの型・表・数・別名・印の根拠も残る。
- **全体の `Theorems.event` / Parts の完成は0/23。** 今回は接続可能な共通形への変更と、実際の辺の事実・局所本体の証明。全ての受理プログラムで I の条件が導けること、G/H/I と最終統合を示したのではない。
- Lean 4.37.1、Mathlibなし。基準の41ファイルを依存順に通し、新規側49ファイル（計6,391行、286件の #print axioms の出力）を検証、さらに全49ファイルを一括 import して通過。新規側の警告・エラー・sorryAx・追加 axiom は0。標準公理のみ。
- **変更禁止対象に触れていない。** verify-lean の基準側の判定・機械・既存証明、Cover.lean、verify/run/ は未変更。レビューの val-bad.patch は適用していない。再束縛/new/fill は verify-lean への反映通知を待つ。

以下、レビュー反映の各段階の記録。

## レビュー反映 第1段階（2027-01-01）

レビュー `2fbe978` を取り込み、`Cover.lean` および `val-bad.patch` は変更・適用していない。

- EventCore.lean にレビュー済みの形を `Ku.Event.Revised` として追加。`At` は Fact に対する Cov/Typ/Tab、`Grown` は同じ Call の T のみ Objs.le で拡張、`Form.pre/post` は存在・全称を区別し Ret に帰着する。旧形は他の局所定理の移行の間だけ比較用に残す。
- `CleanRule` は成功時 Grown と At を返す。`GuardRule` は当該 Fact の At が成り立つ状態だけに要求。
- `EdgeRule` は実際の `Judge.goes` の出した個々の辺と Fact についてのみ。`edge_of` は I.does rest と I の flow invariant からこれを構成。`on_pick/pick_safe` は実際の onE の非 tag の選択と安全な数式評価を分解し、`on_cov` は選ばれた辺だけを渡す。無条件の枝は `selected_any` で対応を証明した。条件つき・tag の辺の事実更新は別途実証する必要がある（SelectedRule はその残りを明示した I の局所条件）。
- join は実際の `Judge.goes` の前処理（now/ends/gone の初期化と固定 cleanup）との等式 `join_after`、および `event_join`、`join_any_of_IH` を Lean 4.37.1 で通した。無条件枝では SelectedRule と EdgeRule を仮定せず構成する。
- Revised.event_either も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- Revised.event_head も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- Revised.event_out も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- Revised.event_point も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- Revised.event_turn も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- Revised.event_fail も Lean 4.37.1 で通過（実際の判定後 Fact、At と Grown、共通の実辺の接続）。
- branch: 数式だけの条件分岐（フラグ一覧空、nums有効、any以外）。Lean 4.37.1 通過。Num.learn_right により実際の goes の枝Factを構成（SelectedRuleをこの場合に証明）。
- aim: Atを読み出しのSameで保存。Lean 4.37.1 通過。Revisedの局所本体に接続。
- look: 浅い/深い読み出しでAtをSameにより保存。Lean 4.37.1 通過。Revisedの局所本体に接続。
- check: 数評価のSameからTyp/Tabを保持し、check_seqと実際のgoesを接続。Revisedの局所本体をLean 4.37.1で検証。
- drop: CarryCleanRuleで運搬中の事実も保持可能な共通cleanup契約にまとめ、Grownを合成。Revisedの局所本体をLean 4.37.1で検証。
- tag: 記憶した場所と判別値をCarryCleanRuleで保持、実際に選んだtag辺だけにAtを渡す（TagSelectedRuleは後続のtag辺証明で縮小）。Revisedの局所本体をLean 4.37.1で検証。
- ret: 運搬値を保持する共通cleanup、GrownとRetの逆向き輸送、実際の判定tailの等式。Revisedの局所本体をLean 4.37.1で検証。
- call: 入れ子CallRuleをAt/Grown化、set後のTyp/TabはsetStateというI/G境界、実際の判定後FactとRetへ接続。Revisedの局所本体をLean 4.37.1で検証。
- tag の辺の追加証明: EventTagEdges.lean の goes_tag / selected_tag は実際の判定のfree/asked更新を構成し、選ばれた辺が除去されないことも示した。Iには読んだ判別値がjudgeAfter.many未満であることと、実際のnode/to/by_の一致・ends=falseだけが残る。Cov/Typ/Tabをそのまま仮定しない。Lean 4.37.1通過。
- end も EventEndFrame.lean の `ends_back/ends_keep/ends_typ/ends_tab/ends_at` で Cov に加え Typ と Tab の保持を実証し、`end_after` で判定の実際の goes 前処理に接続、`Revised.event_end` が Lean 4.37.1 で通った。`EndLocal` (I: 終了対象はグローバルと object zero ではない) を追加。端の選択は共通の SelectedRule を使用。旧形の15件は移行済みとは数えない。全体の Theorems.event/Parts の完成数は0のまま。新しい基準の Val' が verify-lean に入るまで再束縛と new/fill には着手しない。

## 共通の文の形のレビュー依頼（過去の記録）

**現在はいったん新しい出来事の証明を止め、Fの共通形を確認する。** 下記は試行した候補であり、全体の不変条件や定理の形が確定したという意味ではない。これまでの15件は名前付きの仮定の下で局所本体が通ったもの。Theorems.event / Parts への接続は0/23。

候補は [EventCore.lean](../lean/proof/Ku/EventCore.lean) にある。

- 前提: `Before c g ρ st w` = `Cov g ρ st w.f ∧ Typ c g ρ st ∧ Tab c g ρ st`。型と表の整合性は Cov からは出ないので区別した。
- 結果: `Safe r Q` は `.bad` を偽、`.stop` を真、`.ok a` を `Q a` とする。各出来事で実際の `Base.step` / `Judge.does` の前半を結び、成功した状態と判定後の Fact について Cov を示す。共通の cleanup・辺の部分は `done_cov` / `on_cov` / `go_cov`。
- `CleanRule`（G/H/I）: `.vars` の片付け契約。 `GuardRule`（I）: 数式の評価の安全性。 `EdgeRule`（I・帰納仮定）: 次の出来事への事実の弱化と後続の実行。これらを最終的には `Theorems.Inv.Pre/Post` と `I.does f` の帰納仮定から渡す必要がある。

確認してほしい点:

1. 上記 Before と Safe、判定前後の Fact を結ぶ局所定理の形が、共通の `Inv.Pre/Post` に接続する設計として適切か。特に後続への EdgeRule が循環せず帰納仮定から導けるようにする。
2. cleanup、関数呼出し、印・アリーナ、数の責務分担が G/H/I と一致するか。共通形では明示的な契約とし、局所の結論そのものを仮定にしない。
3. 初期化前の Shared には現行 Cov の There を満たせない状態がある（EventPendingNode.lean の pending_not_val / pending_not_said）。また再束縛で古い参照の Tells が失われる場合がある（EventNew.lean）。どの不変条件・イベント境界でこれらを表すか。
4. NumLink と Kept が同名 `Ku.Cover.Out` を定義するため、最終的な一括 import には名前の整理が必要。基準側の変更は行っていない。

共通形の確認を受けてから残る証明を進める。既存の局所補題は比較・再利用の材料として残す。今回の追記は報告のみで、新しい Lean 定理は追加していない。

## 第3巡の到達点（局所証明の最新集計）

- G/H/I と後続の帰納仮定の下で局所本体が通過: **15/23**。第2巡の13件に call と ret を追加。call は直接・間接の選択、順序付き引数の移動、G の入れ子 call 契約、fresh/既存いずれの戻り先への set、cleanup/edge を結合。ret は hand/used、held 中の cleanup、Env.ends、G の caller-facing postcondition を結合した。
- 残る8件: begin（fresh の場合は通過）、def、put、swap、fill（一般 hand と型付きネスト先の本体は通過）、change、size、open。一般の hand、運搬値の Said/Fits、引数列、set の共通補題が通ったため、これらに再利用できる。ただし採用された全プログラムについて Theorems.event / Parts を構成した数は依然0。
- **重要な不変条件の障害:** Part.new は初期化前の空の Shared ノードを割り当てる。現在の Cover.Val' の full は Firm な Shared 参照に There を要求するため、初期化前の Shared について pending_not_val / pending_not_said で矛盾を Lean により示した。これは安全性の穴という主張ではなく、通常の Cov に初期化前の状態を表現する余地がないという指摘。new/fill を分けた中間不変条件が必要（またはイベントの境界の再検討）。第2巡の再束縛の問題も未解消。
- **再検証:** Lean 4.37.1、Mathlibなし。元の41ファイルと Event*.lean 全44ファイルを依存順コンパイルし、全44ファイルを一括 import して通過。計4,616行。213件の #print axioms を確認、sorryAx 0、追加 axiom 0、新規ファイルのエラー・警告0。既存の判定・機械・証明・verify/run/ は変更していない。

### 第3巡の追加条件（名前付き）

| 名前 | 残る根拠 |
|---|---|
| HandMoveRule | G/H/I: Lone、NoArenaAt、運搬値の Off、実際の移動後の Aside。 |
| HandStateRule | G/I: 手渡し後の Typ/Tab/Mem（Cov と Said は hand_general で証明した）。 |
| ArgEvidence / ArgsRules | G/H/I: 各引数の型/表/full/ownership、HandMoveRule、既に運搬中の値が次の移動元に依存しない Off。 |
| SetDestination / SetRule | I/G/H: 既存の生きた目的変数か fresh の境界、型・表、アリーナの非消去、Apart、Aside。 |
| WhoReady | I: 間接関数/クロージャの型と full。who_safe は実際の whoE と codes/EnvT を結ぶ。 |
| Called / CallRule | G/H/I: 入れ子の rest .call の契約のみ。成功時の呼出し側 Cov と戻り値の Said/Fits/comes。 |
| RetHandRule / UsedNumbers | I/G/H: return の hand と数の更新後の評価。 |
| RetCleanRule | G/H/I: 実際の .vars が運搬中の戻り値を保つこと。 |
| RetPostRule | G/H/I: accepted な return summary と cleanup 後の Cov/RetPayload から、フレーム終了後に caller の postcondition を構成する。 |

以下は各時点の作業経過。

## 第2巡終了時の到達点（過去の記録）

- G/H/I と後続の帰納仮定を明示した局所本体: **13/23**。前回の9件に end・turn・fail・look（深い場合も）を追加。look の一般の参照探索には DeepRule が残る。参照を含まない型については deep_rule_plain でその条件も証明した。
- 残る10件: begin（fresh なら局所本体）、def、put、swap、fill（通常のコピー・ネスト先の局所本体）、change、size、open、call、ret。個別の構成部品は全件あり。採用された全プログラムの Theorems.event / Parts に接続できた数はまだ0。
- 追加の共通部品: new の fresh 割当て、hand の実際の読み・移動・普通型のコピーと Said/Fits、get が成功するネスト先への write、複数変数の終了、whole の燃料帰納法。再束縛では古い参照を Tells で説明できないことも証明した。Cov の構造上の障害であり、判定の安全性の反例とは断定しない。
- Lean 4.37.1 / Mathlibなしで元の41ファイルと全34個の Event*.lean（計3,251行）を依存順にコンパイル。さらに全34個を同一ファイルから import して通過。167件の #print axioms を確認し、sorryAx 0、追加 axiom 0、新規ファイルのエラー・警告0。既存の判定・機械・証明・run は変更していない。
- 第2巡で追加された側の条件: NewBoundary (G/I: 旧アドレス範囲)、NoArenaAt (H: 一変数の手渡しで他ノードが消えない)、FillFree (G/I: 非干渉)、EndEvidence / EndRules (G/H/I: 各変数の Lone・Tab・Aside)、DeepRule (G/I: 実際の判定の深読みを型付きの到達グラフに結ぶ) 。どれもイベント全体の成功・最終 Cov をそのまま仮定する文ではない。型と所有権を結ぶ I と、Kept/NumLink の Out の衝突の解消は依然必要。
- 次に優先する箇所: 一般の hand が返す Got と移動前後の Held の対応、それを利用した put/swap/def/call/ret。再束縛の成立を証明するには、古い無効参照を許す不変条件か別の世代の名前を扱う方法が必要。既存ファイルには手を付けずここで問題を記録した。

以下は第1巡と第2巡のコミット順の作業経過（数は各時点のもの）。

## 第1巡終了時の到達点（過去の記録）

23種類の出来事すべてについて、実際の Base.step を分解し、個別の証明または残る義務を記録した。

| 局所本体の状況 | 出来事 |
|---|---|
| 共通 G/H/I 仮定と後続の帰納仮定下で通過（9件、どれも仮定付き） | join, either, head, out, point, aim, drop, tag（型付き Pick.tag）, check（数の検証が有効） |
| 部分証明・分解まで（14件） | begin, def, put, swap, fill, look（浅い場合は本体が通過）, change, size, open, call, end, turn, fail, ret |
| 採用された全プログラムについて Theorems.event / Parts まで構成 | 0件。G/H/I の接続を含めて残る。 |

検証: Lean 4.37.1、Mathlibなし。元の41ファイルに続き、22個の Event*.lean（計1,427行）を import 順に再コンパイル、さらに全22個をまとめて import した。76個の #print axioms を確認し、sorryAx 0、追加 axiom 0、エラー・警告 0。許された axioms は propext、Classical.choice、Quot.sound のみ。

基準版との差分は Event*.lean 22ファイルとこの報告の新規追加のみ。既存ファイル、判定、機械、verify/run/ は変更していない。判定の穴と断定できる新しい反例はこの仕事では見つけていない（証明不足を穴とは数えない）。Out の重複は判定の穴ではなく Lean の名前の衝突。

### 追加された名前付き仮定（下の初期表に加える）

| 名前 | 受け持つ内容 |
|---|---|
| DropRule (G/H/I) | 一つの destructor の実行と、Judge.clean 後の Cov。通常の cleanup と別。 |
| TagCleanRule (G/H/I) | 枝選択前の .vars が成功するとき、記録したアドレスと enum discriminant の保持。 |
| CheckNumbers (I) | Settled、NumTy、Counts、実際の数式判定後の Num.Holds、fine、inside の証拠、nums 有効、Ok。outA/outN/update は後の証明で解消した。 |
| ReadType / Before (I/G) | 型付きの根・way・index、および Cov/Typ/Tab。 |
| Lone / Went / Tab (E/G/I) | 単一の変数を終了する際の別名関係・判定による無効化の証拠・関数表。 |

次に優先したい点は、変数を新設する new の Cov 輸送、hand と値を一時保持する機構、その後の複数変数の終了、および deep の全読出し。既存 E の put_cov は非空値の上書きに限定されるため、fill の空き場所にも適用できる別補題を新しい Event ファイル内に作る必要がある。NumLink/Kept の両方を最終的に使う際は名前衝突の解決が要る。

以下はコミット順の作業経過（各時点の数はその時点の数）。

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

## fill / change / size / open / call / ret
- fill: fill_machine と fill_store_tri（E の tri_stores + sto_marks で、実際の store ループと印の更新を結合）が通った。put_cov は書込み前の値が none でないことを要する。fill は空き場所へ書く場合があるため、その前提を取り除いた書込み補題が必要。hand/find とその補題の結合も残る。未完。
- change: change_machine、change_any_bounds が通った。数の評価、list の場所・読出し、範囲外停止を分けた。any の場合は剰余が必ず範囲内。list の長さ変更と Judge の more/numbers/書き換えの対応が残る（I）。未完。
- size: size_machine と size_bound が通った。範囲内の slice 短縮、small の例外、停止を分けた。元の slice の型と生存、書込み後の数の事実と判定 counts の接続が残る（I/H）。未完。
- open: open_machine、open_known が通った。記憶した場所を再評価しないことを示した。right/spent/part/foldlM/apartE の整合、複数割当ての Cov、asked の生存が残る。未完。
- call: call_machine、who_direct、who_value が通った。引数を hand し、直接関数・値のクロージャを選ぶ部分を分けた。引数と捕捉環境・関数表の対応、戻り値の G の契約、H の印とアリーナ、I の型と数、set/cleanup の接続が残る。未完。
- ret: ret_machine、ret_none_machine が通った。値なしの戻りで hand を省くこと、指定された mine の変数を終了する正確な機械の末尾を示した。値を持った戻りの hand、戻り値と清掃の整合、関数の postcondition (G/H/I) が残る。未完。

全23件を一度通覧・分解した。共通仮定下の局所本体 7/23、部品まで16/23。全体の Parts.event の証明済み数はまだ0。検証に失敗した試行は提出せず、既存ファイルは変更なし。

## tag の再試行（進展）
- find/there の Tri に Seen を残す補題を追加。Typ.hot と Found'.loan から Asked の hot/Way を組み立て、enum の Fits から .alt を得た。tag_record で asked の変更以外の Cov を運び、tag_prefix は実際の readP と tagJ の後の Cov を示した。
- event_tag は実際の Base.step の tag 分岐（Pick.tag の型付き場合）を示す。clean 後に remembered address と discriminant が同じであることは名前付き TagCleanRule（G/H/I の cleanup による保持）とした。型付きイベントと辺の接続を I が供給することが必要。共通・名前付き仮定下の本体は8/23（tag を加える）。全体の Parts への接続は未完。sorryAx なし。

## check の再試行（進展）
- check_judge が通った（継続を引数とする checkThen で Judge.does の等式）。event_check は実際の二つの eval、検査成功時の Num.behind_right/Cov と cleanup/edge、検査失敗時に sure=true なら矛盾、false なら stop を結合。
- I: CheckNumbers の value, counts, holds, outA/outN, fineA/fineN, omitted, update が必要。update は判定の数処理が他の事実まで弱めない場合の等式であり、実際の num に伴う弱化がある場合はより一般的な中間 Cov へ直す必要がある。checkThen の継続と checkThen pure → cleanJ の接続も統合時に確認する。局所の数の検査本体は9/23（強い I 仮定付きの check を含む）。全体は未完。

### check の I 仮定を小さくした
次の再試行で CheckNumbers.update / outA / outN は不要になった。check_seq で継続の等式、check_num_fact で実際の判定の num 更新、check_reads で tri_num を2回結合し、弱化を含む実際の中間 Fact の Cov と2回の数式評価を示した。CheckNumbers は I の実際の型・数の整合（Settled、NumTy、Counts、Num.Holds、fine、inside、nums 有効）と Ok の証拠だけに縮小した。event_check をこの形で再検証した。

## 第2巡: new と hand の共通補題

- EventNew: fresh な変数の new を実際のリスト追加・環境への先頭追加として扱い、旧アドレスの read、Is/From/Way/Tells、Reach/There、Val' を輸送。new_begin_cov は実際の Judge の Begun/Went に従い、Cov の各欄を構成した。event_begin_fresh まで通った。条件は fresh（既存の名前を上書きしない）、初期値の refs/codesOf が空、NewBoundary（G/I: 旧環境・呼出し表・グローバルのアドレスが既存メモリの範囲内）、Aside (H/I)。同じ変数を再び begin する場合と型表の更新・全体への接続は残るため、begin 全体はまだ済みに数えない。
- EventHand: hand_source、hand_copy、hand_write、hand_safe が通った。Cov で full の変数は必ず読め、値なしではなく、コピーまたは none の書込みが成功する。hand_write_lasts は NoArenaAt (H: 他のオブジェクトがその変数のアリーナに属さない) の下で生存を保持する。hand_move_cov はこれを E の write_left/gone_cov と合成した。Judge.take/hand が返す Got（運搬中の値の事実）との接続は次の義務。
- 既存定義は変更していない。今回追加した28個の #print axioms は sorryAx なし（Lean 4.37.1）。

### new の再束縛と hand の判定との接続
- EventNew.rebound_tells_not / rebound_val_not: 古いオブジェクトへの借用が残る場合、同じ変数の new でその名前が新アドレスを指すと、古い参照を説明する Tells が成り立たないことを Lean で証明した。Val' は .bad の値に対しても loans/Tells を要求し、Went は他の変数の loans を保持する。したがって fresh 条件を単純に外すのは不可。型付きプログラムの生存条件からこの状況を排除するか、世代付きの名前・無効な参照の事実の扱いを検討する必要がある。これは今の不変条件の構造上の問題で、判定が危険なプログラムを通すことを示したものではない。
- EventHand.tri_moveOut / hand_move_prefix: 実際の Judge.moveOut の受理から Went を得て、手渡しの書込みと結合し、移動後の Cov を構成した。残りは moveOut までに手渡す値を記述する Got の一般的な構成。
- EventHandPlain: 参照・関数・所有者を含まない型の hand を実際の Judge.take と結合。there_bare と hand_plain_judge で判定の事実・返す Got を厳密に得て、Fits から refs/codesOf/owned が空であることを証明。hand_plain_cov が機械のコピー・判定後の Cov・運搬値の Said/Fits を同時に返す。所有権・借用のある値への拡張が残る。
- この追加・更新14定理も sorryAx なし。既存共通ファイルは変更なし。

### fill の書込みの壁を除いた
- EventFillCov.put_cov_nested: E の put_cov が必要とした「書込み先の旧値が none でない」を、ネストした場所（a.way ≠ []）なら不要にした別補題。実際の Val.set の成功により、空でないのは書込み先を含む変数の値だと示せる。元の Put.lean は変更していない。
- FillFree（I/G: 書込みが有効な貸出し・フラグ・asked と衝突しない）から Acts c L es f f を構成。fill_judge で現実の判定を分解、fill_write_cov が実際の store ループと put_cov_nested を結合。
- EventWrite: get_set_exists、read_write_exists、nested_write_lasts、nested_write_wr。読み出しが成功したネスト先（末端 .none を含む）への書込みが実際に成功し、アリーナに属する他オブジェクトを無効にしないことを証明。Wr を後結果の仮定にせず構成できる。
- EventFillStep.fill_place_write は E の tri_find による実際の place とこの書込みを組み合わせて Cov を構成。EventHandPlain.hand_plain_exact と結合した event_fill_plain まで通った。通常のコピー・ネスト先・E の型付き find が適用できる場合の条件付き本体。所有権の移動と空の場所を E が発見する一般の場合は未完なので、fill 全体の済み数にはまだ入れない。
- 追加された条件は FillFree、I の型・Mem・rootFull とネストした経路、G の Apart/Rely、H/I の Aside・cleanup。既存定義は不変。新規12定理も sorryAx なし。

### end / turn / fail の本体
EndRules (G/H/I: 各変数の Lone/Tab/Aside) を名前付き仮定とし、実際の判定ループの各 endOneJ について Went を得た。存在しない変数の場合も absent_went_cov で Cov を保つ。ends_cons_same で複数変数の一括 kill と単独 kill の列を結んだ。ends_loop_cov は帰納法で実際の Env.ends と endsJ の Cov を示す。event_ends が共通の cleanup と successor の帰納仮定へ接続する。

- end: event_end の局所本体を証明、共通仮定下 10/23。sorryAx なし。

- turn: event_turn の局所本体を証明、共通仮定下 11/23。sorryAx なし。

- fail: event_fail の局所本体を証明、共通仮定下 12/23。sorryAx なし。

### look の deep=true も局所本体が通った
- EventDeep.DeepFrom は機械の whole が辿る意味上の値グラフ（tuple/alt/own/listの有効部分、普通の参照とslice、sharedは辿らない）。DeepReady はそのグラフの値が空でなく、各参照先が読めるという条件。whole_safe_of_ready は燃料の帰納法で実際の whole を証明、slice の mapM も含む。機械の成功を丸ごと仮定していない。
- tri_onward_f / tri_deep_f / tri_deepTail_f は実際の判定の深読みが Fact を保持することを示す。deepLook_judge / deepLook_read で E の読出しを結合、event_look_deep で whole、sees、cleanup、edge を接続した。
- DeepRule (G/I) は受理された Judge.deep と型付きメモリから DeepReady を構成する残る義務。CallLink の定理との接続が必要。浅い場合は前回の look_shallow。両方の局所本体が通ったので条件付き局所本体は13/23（G/I の DeepRule に依存することを明示）。9個の追加定理に sorryAx なし。

- EventDeepPlain: 参照を持たない型の値では追加の DeepRule が不要であることを証明。DeepFrom の帰納法で実際の型付き値の子の Fits と空の refs を維持し、DeepReady を構成した。deep_rule_plain は実際の there の型付き読出しにこの結果を適用する。普通の参照を辿る一般の場合は G/I で残る。追加4定理も sorryAx なし。

## 第3巡: 一般の hand
- EventHandGeneral.hand_eval は実際の Judge.hand を、there → 必要に応じた inLoc → raw Got → moveOut → fitG に厳密に分解した等式。普通型に限定しない。tri_inLoc_var で返る loans/codes と full、Fact の保持を得た。
- raw_loan / tells_loc_way / hand_raw_said / hand_said_before は実際の Got の loans/codes・node の追加・by_ の装飾・fitG を通して、移動前の運搬値の Said/Fits を証明した。inLoc 後の事実の Cov も E の tri_there と組み合わせて得た。
- hand_general は一般型のコピー・移動の両方を実際の機械と結び、移動後の Cov と運搬中の値の Said/Fits を示した。G/H/I の HandMoveRule は Lone、NoArenaAt（アリーナの消去は H で別）、Off（運搬する値の借用が空にする元変数へ戻らない）、Aside を要求する。Off を judge/full/型付きプログラムから構成するのが残る義務。移動後の Cov/Said そのものは仮定していない。
- 13定理の #print axioms を確認済み、sorryAx なし。既存ファイルは不変。この共通補題を put / swap / fill / def / call / ret に利用できる。

### fill への一般手渡しの適用と、初期化中のノードの障害
- EventFillGeneral.event_fill_general_nested は手渡す値を普通型に限定しない。実際の hand_general → tri_find → nested_write_wr → fill_store_tri → Cov → cleanup/edge を結合した。HandStateRule (G/I: 実際の hand が成功したときの Typ/Tab/Mem、Cov/Said は hand_general で証明する) を設けた。ネストした型付き find の場合は本体が通る。
- 一般の fill に進んで新しい障害を確定した。Mean.stmt の Shared の .init は fill に変換される。Base.Part.make .new は arena 内に val=.none の生きたオブジェクトを作り、それへの Shared 参照を返す。EventPendingNode.pending_not_there / pending_not_val / pending_not_said は、その参照が Firm である以上、現在の Val' の full 条件ではどんな貸出し事実を選んでも Cov/Said を成立させられないことを示す。これは初期化前の値であり、判定の安全性の穴とは断定しない（実際の初期化書込みは pending_fill_exists で成功を証明）。例えば既存の `verify/lean/library-review/field.ku` に `let a = new A(1)` があるが、そのプログラムを反例と扱うのではなく、new から fill までの中間状態を区別すべきという証明の障害。
- 案: pending node を通常の初期化済み Shared と別の事実で表し、new でその一意な初期化許可を作り、fill で消費して通常の There に移す。pending を普通の read/lend/hand/call が観測しないことを別途示す。現在の Cov は変更せず、ここに記録した。一般 fill はこの点が未解消なので全件済みには数えない。
- 今回8定理の #print axioms を確認。sorryAx 0、既存ファイルは不変。

### call の引数列と set の共通補題
- EventArgs.hand_payload は後続の hand によって既に運搬中の値が失われないことを E の Left と Off で示した。args_cov は実際の機械の args.foldlM argE と判定の args.mapM hand を帰納法で結合する。各引数の Said/Fits、前の引数の Said の維持、最後の Cov、値・Got・型の順序がすべて一致。ArgsRules (G/H/I) は一引数ごとの型・関数表・full・owner の整合、HandMoveRule、前の運搬値の Off を要求する。call 本体にはまだ G の関数契約が必要。
- EventSet.set_existing_cov は割り当て済みの生きた変数（旧値 none も許す）について、Base.set の loses と write の実際の成功、書いた値の読出し、Judge.gets 後の Cov を証明した。SetDestination は I の存在・live/Typ/Mem、G の Apart/Tab、H の NoArenaAt を要求。書込み成功を仮定せず Wr を構成。未割当て・アリーナ全体の置換は別の場合として残る。def、swap、call の共通末尾に利用できる。
- 追加9定理に sorryAx なし。

### call の局所本体（14件目）
- EventSetFresh: fresh_gets_cov / set_fresh_cov は fresh に出力先を割り当てる場合も実際の Judge.gets / E の Got2 と結合した。参照・コードを持つ通常の Said 値も new の環境・メモリへ輸送する。既存変数への set_existing_cov と一つの SetRule (G/H/I: 型・生存・アリーナ・別名または fresh の境界、Aside) に統合し set_cov が通った。未初期化ノードについては前述の Said の障害が残る。
- EventWho.who_safe: 型付き full の間接関数/クロージャの実際の whoE が返す関数番号は判定の codes に含まれ、捕捉環境の EnvT が成り立つ。直接関数も同じ。
- EventCallHead の call_judge / callThen_seq は actual Judge.does の呼出し前半（mapM hand、used、via、ks、room/back、数、callAll）と継続、戻り値の格納・cleanup を厳密に分割した。
- EventCallBody.event_call: 実際の引数列 args_cov、who_safe、G の CallRule（入れ子の rest .call の契約だけ）、受け渡された結果の Said/Fits/Cov、実際の fresh/existing set_cov、cleanup/edge を結合。成功した呼出しでは comes=true とする G の契約、I の型/受理、H のアリーナ等の義務が残る。fallible な .bad を許す仮定ではない。直接・間接呼出しと新設・既存の戻り先を含む局所本体は通ったため、共通・名前付き仮定下の本体は **14/23**。全体の Theorems.event 接続は未完。
- 新規11定理すべて sorryAx なし（Lean 4.37.1）。既存定義は変更なし。

### ret の局所本体（15件目）
- EventReturn.ret_judge が実際の Judge.does を retHandJ（hand/used/ty）、retCleanJ（held に戻り値を保ち cleanup）、retTailJ（返却時の所有者・外部の値・印・戻り値の由来等の判定）に厳密に分割。used_fact で数の更新だけを示し、used_cov は I の UsedNumbers により Cov を維持した。
- ret_hand_prefix は値なし・値あり両方の実際の機械 hand と判定の運搬値を結合し、Cov と RetPayload を示した。event_ret は実際の Base.step の hand → recursive .vars → Env.ends に接続した。RetCleanRule (G/H/I) は cleanup 中の held 値の Said/Cov の保持、RetPostRule (G/H/I) はフレーム終了後に caller の postcondition を構成する義務。戻り値の postcondition 自体は G の責任で、F では実際の返却が壊れないことと前後の運搬値を結ぶ。既存の判定・機械は変更なし。
- 名前付き G/H/I 仮定下の局所本体15/23。全体の Theorems.event / Parts 接続は未完。今回の5定理の #print axioms は sorryAx なし。

## dead の静的予定の検査

第1巡84,272例、第2巡88,286例を実コンパイラで再検査した。入口を空集合、begin で除去、end/turn/fail で追加、合流で和集合とする dead の不動点計算で、def/call/swap/open の代入先および cleanup/drop が dead に入る列は0件だった。詳しい件数・再現手順・実験用パッチは [dead-check-ja.md](dead-check-ja.md)。I が静的予定を検査する義務は残る。Live の強化へ進む。既存の Event*.lean 81個は Lean 4.37.1 で再コンパイル済み。

### dead を持つ共通形 / join

従来の状態条件は `LiveBase` と名付け、`Live` はその全条件に「dead に含まれず lookup できる名前の実オブジェクトが live」を追加した。`Form.dead k i` は I の静的予定。`Form.pre/post` と `MaskForm.pre/post`、`CleanRule`、`PendingCleanRule`、`EdgeRule`、`MaskEdgeRule` は強化した Live を受け渡す。既存の局所証明は段階的に移すため Base 名の旧インターフェースを明示して残した。`ExistingSlot.place` は新しい `Live.alive` から証明し、オブジェクトの生存そのものを仮定しない（lookup の存在、notDead、arena、apart は別の条件）。`ExistingSlot.base` は旧部品への橋。`DeadEdges` は I が出来事の後の dead が各後続の dead に含まれることを検査する義務。`on_live_dead` / `done_live_dead` は実際の選択の Same と dead の包含から次の出来事の Live を渡す。

`event_join_live` が通った。既存 81 Event ファイルをすべて再コンパイルし、今回の新しい定理も #print axioms は標準3公理のみ、sorry なし。残る出来事は順に強い形へ付け直す。

- either: 実際の判定の either_after、cleanup、選択で Live を保持した。 #print axioms は標準3公理のみ。

- head: head_after と同じ後続包含で Live を保持した。 #print axioms は標準3公理のみ。

- out: out_after を使いループ出口で Live を渡した。 #print axioms は標準3公理のみ。

- point: point_after と cleanup で Live を保持した。 #print axioms は標準3公理のみ。

- look: shallow と deep の両方で実際の readP の Same と saw/sees の Same から Live を保持した。DeepRule は従来通り。 #print axioms は標準3公理のみ。

- aim: 実際の readP の Same と Judge.aimJ の後の At から Live を保持した。 #print axioms は標準3公理のみ。

- end: E の EndRules.present の Lone.vars から別の変数が kill されないことを出した。Fine.ends と Live.ends で値・型・asked と生存を保持し、dead に終了名を追加。event_end_live を証明した（標準3公理のみ）。join/either/head/out/point/look/aim/end の8件の強化完了。

### レビュー反映：mine と単射

`Live.inj` は自分の変数の lookup の単射。`Live.alive` は自分の変数に限った。捕捉変数は G で別に保証する。D は Live の明示的引数のまま。ExistingSlot.place は mine と notDead、lookup から導出し、`existing_set_at_dead` / `assign_dead` で実際の代入先に用いた。BaseExistingSlot は旧部品の内部だけに残る。`Live.new_env` は新番地と旧番地の境界から単射を保存し、D から新しい名を除く。`Live.ends` は Lone.vars に依存せず、Live.inj と mine/captured の番地境界だけで他の名前の生存を示す（E の Cov には従来の Lone が必要）。

`var_no_arena` は Typ.vars と Mem.node から変数スロットに arena が無いことを証明。`Live.write` / `Live.arena_back` は実際の root 書込み・印の後始末で変数スロットが死なないことを示した。G の CallRule は空で生きている呼出元の変数の生存を直接保証しないので、実際の選ばれた `.call` の `CallFrameRule` / `KeepsCallerSlots` を名前付き条件として用意し、`Live.call_frame` で Grown/Fine と合わせた。G がその条件を出す必要がある。

修正後の既存＋移行済み Event 90ファイルを全再コンパイル、標準3公理のみ。join/either/head/out/point/look/aim/end も再確認済み。新規の代入・書込み・呼出境界の定理も標準公理のみ。

- begin: `new_fine_push` は C の new_keeps から実際の再束縛（fresh 不要）の型テーブルを構成。new_env の単射・生存と NoVarOuts を使い `event_begin_live` を証明。D から当該名を除いた後に cleanup し、その D の包含で辺を取る。標準3公理のみ。

- Part.num: tri_num と実際の Part.make/NumE.eval の等式で、計算後の Cov・Live・運搬中の値を維持（cut 含む）。 #print axioms は標準3公理のみ。

- Part.take の変数全体のコピー/所有者移動: 実際の Judge.hand と機械の読み書きを対応づけ、最後の live bits と以前から運搬中の値を E の証明で保持した。 #print axioms は標準3公理のみ。

- Part.lend .one: 非extra・非ptr の通常貸出しを実際の tri_lend/lend_val と C の part_keeps で結合し、読み出しと参照の生成、厳密な Fits/Said、Cov、Live、以前の運搬値を保持した。数の条件は Lent.cov の I 条件だけ。all/cut と extra/ptr は未完。

- 一般 def の Judge.does（mark/clo を除く）を `defOrdinaryRun` と厳密に同定した。defPartsJ / metadata / defTail の独立接続は別に進める。標準3公理のみ。

- `DeadPartRule` / `DeadPartsRules` と `def_parts_dead` は実際の makes・defPartsJ のリスト帰納法に、mine/単射/dead の Live を通す。num、fn、変数全体の take のコピー・移動、普通の lend .one をその規則に接続した。各 Part の条件を渡すだけで、列全体の事後状態を仮定していない。標準3公理のみ。

- `def_ordinary_parts` / `def_ordinary_split` が通った。実際の Judge.does を defPrepare（実際の Part 列＋metadata）、gets、defTail、cleanJ に分けられる。 #print axioms は標準公理のみ。

- Make.same、empty、wrap の実際の built と Fits/Said を証明。bare は Shape.make が false。empty の未使用スロットが none である場合、数を保持すべき要素型でないことは Shape.make の現状から直接出ないため I の EmptyRoomRule を残した。 #print axioms は標準公理のみ。

- `defMetadata_merge` はポインタ型でない宛先の場合、実際の metadata の find は Fact を保ち、結合した Got をそのまま返すことを証明。`defPrepare_merge` と `def_ordinary_after` で実際の Judge.does の前半から後半まで接続し、same 以外の `defTail_at` は Cov/Typ/Tab を保つ。ポインタへの raw metadata と same の counts は別の義務。標準公理のみ。

- `event_def_aggregate_live`: 通常の非same・非raw 宛先の def を実際の makes / defPartsJ、MakeReady と make_ready（tup/array/alt/own/empty/wrap）、metadata、assign_dead、defTail_at、cleanup、実際の辺に接続した。静的形・個別Partの条件・受理と cleanup/edge は名前付き義務で、既存代入先の live 自体は仮定しない。一般same/mark/clo、pending new/fill、残りの Part は別。標準公理のみ。

### mine の全例検査

追加の mine 検査は第1・第2巡の全172,558例、234,238,499出来事を不一致0件で完走。更新した dead-check.patch と [mine-check-ja.md](mine-check-ja.md) に再現・件数。I の実行可能な `mineCheck`、別の入口 `mineEntryCheck`、受理からの `mineCheck_dest` / `mineCheck_no_overlap` を Lean で証明。指摘された捕捉変数の end/turn/fail/def を拒絶する例も通る。G の CallFrameRule の帰納は未完。

### 部分の列のレビュー反映（prior の総当たりは実行中）

`DeadPartRule` の W は実際の prefix に固定し、`DeadPartsRules` は W と先行 Got の列を添字にして defPartJ の実際の .2 と .1 で再帰する。`carriedVF l = prior.map (·.v)` により値の列の VF を固定。各組の g/st と実行値以外の任意の Fact/VF を要求しない。数・型・aside 等は各固定 prefix で必要な条件だけ。take の full は `hand_full_ok`（find→there→usableAt→usable）から、通常 lend .one の full も `lend_one_root_full`（begun または貸出しの usableAt）から導き、dead_part_*_rule の full 仮定を除いた。

`EventPriorCheck` の `defPriorCheck` は各 actual defPartJ と、先行 Got の loans から whole move の priorOff を検査する。`defPriorCheck_sound` は実際の W/先行 Got の再帰的な `DefPriorPlan` を生成し、`priorOff_actual` は先行 VF の一致から実行中の Off を出す。move の定理では任意の運搬値に Off を要求しない。call/open の候補についても順序どおりの hand/part を走らせる検査を用意した。総当たり結果の確定前なので、これらの条件がコンパイラ出力すべてで成立したとはまだ言わない。修正後の依存先 Make/Meta/Ordinary も再コンパイル済み。標準公理のみ。

- `callPriorCheck_sound` と `openPriorCheck_sound` も通った。call の先行 Got と hand の移動に対する同じ Off 条件、open の whole-variable take に対する先行 Got と asked を固定した条件を生成する。open のネストした take と最後の spend/apart は別：そこでは経路ごとの書込み・最後の無効化を示す必要があり、この全体名の検査だけで安全を言わない。総当たりは進行中。

### Mean の追加検査（不一致で停止）

`EventSettledCheck.lean` に take-mv、Settled の def/swap/open/begin、EmptyRoom の実行可能な検査を作った。実際の `Load ... 1` の Mean 列で prior と併せて検査するため、実験用 runner を準備した。64例で軽量 dump と完全 dump の再構成列・型等の fingerprint が一致。primitive は Judge.solve が本体を検査しないので対象外。

サンプル15例目 `表bool-says slice glob` の通常関数 t_ の出来事37 `def x17 .same [take glob9 false]` は bool の全体 global 読み（ソース `x = gb_`）で、指定の Settled 検査に通らなかった。コンパイラ・判定ともに別理由で拒絶済みだが、Mean 列に対する条件は偽。ここで停止。全体の再検査および Live の Settled・World 強化は未完。詳しい [報告](mean-check-ja.md) と [入力](mean-settled-glob.ku) を置いた。global の全体 read の安全性保証又は Mean の .num 化について方針が必要。

### Mean の第2回検査（停止）
bool の global 全体読みを lone に統一。Mean の3コピー同一、Load の .empty/begin list 変換を Mean.machineWhat に一元化。take-mv は型が付く場合だけ、型が付かない数は別計数。empty-room は機械列で検査。新旧 native runner で判定を比較した。
2,318例は受理・拒絶が同じで新検査も通過。c2_near の271例目の mkc/mkd、要素が [3]u8 の [..2][3]u8 の空リストで停止。D.numbers は真、isNum は偽、machineWhat の ps は [] のまま。元の例は別理由で両方拒絶。全件検査と Settled/Live の新しい証明は未完。未検証の証明変更は含めない。詳細は [第2回報告](mean-check-v2-ja.md)。
Kind.walks の隠れた q$p (.ptr) を .lent として扱う検討は後続課題、現在は変更しない。

## small の保存と実機の Live（2027-01-01）

EventSmall.lean: Same に small の一致を足し、num/eval/place/part/makes・書き込み/掃除/変数作成・全 evE の保存を示した。step_small は rest の保存を帰納仮定として全 Todo に対して成り立ち、run_small、run_real で実行の最初が false なら最後も false。Base.Fun.does は任意のコールバックを表せるので、ここだけ OutsideSmall（G の契約）が要る。Promise.run は fills と Out.make の相互帰納法により promise_small が成り立ち、G がライブラリの Promise.run への対応を示せば outside_small_of_promises で出る。
LiveBase に real : st.small = false を足したので、Live と mask の pre/clean/edge に同じ条件が入る。Same、実際の write/set/new/ends、arena_back から保たれる。呼び出しのフレームには small の保存が要るが、CallFrameRule と同じく G の帰納法で出す。EventSizeFull の SizeRules.real は削除し Live.real と eval_small から導出。EventCheck の改訂版は Live.real を使い、sure なら範囲内を示す I の omitted 条件から .bad に行かない。
空の out から156ファイル（Event108個）を Lean 4.37.1 で再構築、すべて通過。sorryAx 0、標準公理のみ。f-small-build.log。旧ファイルの判定・機械は変更していない。

### World 固定と tag/drop
Form.S、LiveBase.world を追加。Grown は S を保存する。PartRule/DeadPartRule は固定 S で関数署名と Shape 条件を求める。EventLiveTag は実際の st.place、enum の読み出し、Fine.ask、asked の更新、辺の選択を接続。EventLiveDrop は DropLiveRule を名前付き掃除契約として done_live_dead に接続する。159 ファイル（Event 111）を空の out から再構築し、エラー・sorry・追加 axiom は 0。事象表は f-events-ja.md。

### change の部品
EventLiveChange: 任意の入れ子の list count の実際の書込みから LenFrame・Lasts・Typ の型保存・Live.count_write を証明した。Judge の change_judge/change_after（実際の Judge の行と同じ形）、change_acts、LenFrame.acts_cov で変数/外の事実の弱化をつなぐ。list_count_fit は長さが縮む場合と数の要素の場合に追加仮定なし。数でない要素を伸ばす場合だけ、元の count 以降の新たな有効要素が .none でない必要があり、put の f.more から出す項目。まだ全事象・出口は未完。追加 axiom/sorry なし。

### 深い初期値の型
EventZeroFit.lean: zero_fits_deep と globalSlots_fits は同じ燃料に沿った帰納法。zeroReady D Defs.deep t（hasArray のとき）と globalInputOk D Defs.deep t v を I の検査候補にする。zero が .none を返す参照などを無条件に strict Fits と言うのは偽。beginValue は実際の Mean.begin_ の値。EventLiveBegin は non-array の .none を Fits true として認め、非none の時だけ strict Fits を使い、実際の値の ScalarReady と参照/コードなしも導出。全160ファイル再構築+新 EventZeroFit/変更 EventLiveBegin の確認、合計161ファイル（Event113）、追加 axiom/sorry 0。表は f-events-ja.md。

### more の意味（17:25 指示）
EventMore.lean に More と AtMore (At + More) を追加。実際の場所、リストの k 番目の非none と型を記録し、同じ objs の状態に対する再評価の結果も要求。join/has、read の actOn 保存と非read の消去を示した。数だけ・0・縮小・len+1 の Fits の部品は通った。縮小は ListPlaceExact を I の添字と Live から導く仕事、伸長は put の実際の last 書込みから More を作って共通 At に移行する仕事が残る。まだ change/put の完全事象を済みに数えない。

### 強い MorePlace と実際の last 書込み
MorePlace は root の .part だけ、または root の .to の後に .part だけ。EventMorePlace の at_parts_replay, place_last_append, last_slot, put_last_address で実際の場所分解。EventMoreStore の list_slot_write_fit は実際の St.write、Typ、元の読み出しから l[n] に値があることと strict Fits、place_more_after は参照 root と list の入れ物が同じなら矛盾することから実番地不変、more_of_put_last で postplace の仮定なく More を作る。EventMoreJudge は tri_there_more / tri_num_more / tri_write_more_none と change_allowed を証明。独立コンパイルのすべてで標準3公理のみ。次は AtMore を done/Edge の入口出口に接続し、別の物の更新で More を保つ枠を示す。

### AtMore 共通出口と change 全体
EventMoreFrame: 同じ root lookup・root read・list read から More.transport。new_env と書込みの枠、数/bool 型が root/list と一致しない事から More.new_scalar/More.write_scalar。EventMoreControl: goes_more で実際の Judge の全辺の more が同じ事を示し、新しい Form.morePre/morePost, MoreEdgeRule, MoreCleanRule, done_more_live_dead で Live と AtMore を運ぶ。EventChangeMoreLive: change_allowed_cases (実際の R1) の4分岐を機械の計算と場所に接続、count_write_fit/Live.count_write から書込み後の型と Live、change_writes_none から More 消去を示し、新しい出口を使用。全新定理は Lean 4.37.1 で標準3公理のみ、sorry 0。全体の空 out 再構築中。

### put の手渡し、last の find、strict Typed
EventLiveHand.hand_live: 実際の Judge.hand と Base.hand の At・Live・Said・strict Fits・非none を E と C から導出。EventPutLast.find_last_eq / put_last_find: 強い MorePlace により実際の Judge.find の last を prefix find と一段の on に分け、Base の実際の count と突合。空きスロットは .none を許す。EventPutTyped.set_list_fit / list_slot_write_typed は書き込んだ実際の値と既存の型から strict Typed を出す。掃除を挟む held/Said、store の全列、Typ.outs/Tab と最終出口は未完。change を含む168ファイル(Event120) の空 out 再構築が成功し、追加した定理も独立コンパイル済み。
