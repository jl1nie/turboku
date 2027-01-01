# F の23事象の進捗（2027-01-01、23時台）

> ファイル名は並べ直す前の物。今の名前は `f-files-ja.md` の表にある。

ここでは past 導入後の **AtCore / Live** を基準に数える。○ は共通 G/H/I 契約の下で事象の実 step と判定を入口から出口まで結合した形、△ は部分分岐のみを接続した形。旧 AtMore／Typ.outs/WriteOutSafe を使う証明は完成数に入れない。全形接続は保守的に12/23、部分11/23。全体の帰納定理、G/H/I の契約解消は別途残る。

| 事象 | Live を受け取る | Live を返す | 残った仮定・次の仕事 |
|---|---|---|---|
| join | ○ | ○ | I: DeadEdges/選択/EdgeFacts、G/H: 掃除 |
| either | ○ | ○ | 同上、I: 分岐選択 |
| head | ○ | ○ | 同上、I: ループ辺 |
| out | ○ | ○ | 同上 |
| point | ○ | ○ | 同上 |
| begin | ○ | ○ | I: mine、zeroReady、NoVarOuts、H/I: Aside |
| def | △ | △ | ordinary Make（same/tup/alt/own/empty/wrap）、clo（parts空）、mark（最終MarksOkのみ）、new fresh/既存 pending を新形へ接続。Part: num/fn/whole take/text/plain部分take/lend one/all/cut/some_。残り E: metadata付き部分take、rest/other、extra/ptr、reset後の一般.to。I: prior/型/ScalarReady/予定、H: mark/arena、G: closure契約 |
| put | △ | △ | last suffix のMore生成、root/nested suffix、whole mine/capture非arena実事象。残り: 一般place/hand/cleanupからsuffix接続、arena分岐。H: anew後のCov/More/Said、G: Rely/Apart/node、I: MorePlace・型/段階Ok |
| swap | △ | △ | 非whole の実 gather→write→old代入、whole mine/nonarenaのghost→物理write→old set→辺を新形接続。残りarena、一般.to/OutRenewReady、H: mark rename、G: コードと捕捉、I: slot/型/段階Ok |
| fill | △ | △ | nested（no-to/old=false）と pending root（mask解除→通常辺）を新形に接続。残り: 一般.to、pending中のその他の形、G/H/I: Rely/Apart/Aside/noArena・予定 |
| look | △ | △ | no-to shallow/deep。新deep実訪問のtouch/past記録・Fact保存済み。残りE/G: DeepReady と実到達の接続、reset後一般.to |
| aim | △ | △ | no-toおよびold=false経路。残りE/G: reset後.to来歴と後続の実使用の対応 |
| tag | △ | △ | no-to、実bound/空gone、Cov edge接続。残りE: 一般.to、I: tag gone空の新版検査 |
| check | △ | △ | no-to数式。残りE: 一般.to、I: numTy/Ok/fine/enabled、数の範囲 |
| size | △ | △ | length write/More保存を新形接続。残り: E一般数式、lenRange不変条件、H: arena、I: 数の契約 |
| change | △ | △ | 4 R1場合分け・write/Liveを新形に接続、残りE: ThereCoreFor の完全化、I: 型/数/MorePlace、H: root NoArenaAt |
| open | △ | △ | nonapart・印なしの単数/複数数値名、cached root variantと実逐次foldを接続。残り: owner/apart/spent/一般borrow/take、E/G/H/I: 実read・assign・mark |
| call | ○ | ○ | G: CallCoreRule、CallFrameRule、実翻訳と再帰呼出し、OutsideSmallはPromiseから。I: prior/型/dead |
| drop | ○ | ○ | G/H: drop掃除契約、I: 辺・dead |
| end | ○ | ○ | I: mine/dead、G/H: 掃除・EndLocal |
| turn | ○ | ○ | I: dead（ループ辺）、G/H: 掃除 |
| fail | ○ | ○ | I: dead（失敗辺）、G/H: 掃除 |
| ret | ○ | ○（終端） | G/H: 実returnの掃除・RetFrameRule、次辺なし |

以下は途中の経緯を残す。旧証明の名称は当時の状態を示すための記録で、上表の新形完了数とは区別する。

## 新しい Settled
Settled g ρ st は ρ.lookup x = some o で、(g.T o).ty が整数または bool の変数だけ。NumLink.at_out は裸の変数の実際の番地と Here の型を使う。LiveBase.settled に持ち、Same・write・new_env・kill/ends/back の保存を証明する。実際の新しい値が数または bool の変数に入る場合は ScalarReady を要する。直接の数、参照、none、数型でない集成はその場で証明。begin では I の settledBegin 相当の条件を用いる。G の戻りでは caller の Settled 保存が残る。

## SizeRules
* unique: own の x に関して Live.inj と捕捉変数の番地が base 未満であることから導出済み。
* settled: Live.settled から導出済み。
* lenRange: 参照長の保存を Live に加える未完項目。型の長さ上限、実際の借用元と数値の長さ、library/text の契約に接続する。
* arena: NoArenaAt は「x の物そのものが node でない」より強い。別の物 b の arena の整数が x の番地の arena と一致しないという条件で、Fits.slice や Typ.vars が b.arena の由来を決めない。H のアリーナ識別子と所有場所の対応から消す。今は名前付きで残す。
* numTy / numOk / usableOk: I の型検査・判定 Ok。fine / enabled: 数の式の I チェックと nums が有効なモード。counts: NumOf の長さ対応、数の契約。
* G OutsideSmall: 任意コールバックには保存契約が要るが、Promise.run の場合は outside_small_of_promises で証明済み（約束から出る）。

## World 固定・tag/drop
Form.S と LiveBase.world で g.S を固定し、Grown で保存する。def の関数の署名と lend の Shape 条件はこの固定 S に対して与える。tag は実際の場所・読み出し・asked の更新から Live を保存して、選ばれた辺へ渡す。drop は名前付き掃除契約から done_live_dead を通す。159 ファイル（Event 111）、空の out から Lean 4.37.1 で全て成功。sorry/追加 axiom なし。

## zero の型
EventZeroFit: zero_fits_deep、numerical_zero_fits、globalSlots_fits。zeroReady は燃料内で初期化可能な型の実行可能検査、globalInputOk は実際のダンプ値と型の再帰的な照合。ポインタや通常の参照など zero が .none を返す型では strict Fits を無条件に主張しない。event_begin_live で実際の beginValue から Fits true、非none時の strict Fits、ScalarReady、参照/コード無しを導出。全160ファイル（Event112）を空 out で再構築した上で EventZeroFit と EventLiveBegin をコンパイル（既存 EventLiveBegin を import するファイルなし）。合計161、Event113。sorry/追加 axiom 0。

## more の意味の部品
EventMore.lean の More は実際の p の場所と count k の非none の要素、型 Fits を持つ。AtMore は At の強化形で、まだ既存の全 At の使用箇所は移していない。More.has/join/actOn/same_objects、More.inc_fit（実際の len+1）、numeric_count_fit/zero_count_fit/exact_sub_fit が通る。exact_sub_fit は同じ場所の決定的な再評価 ListPlaceExact を前提にし、それを I の添字条件と Live から出す仕事は残る。put の末尾書込の More 生成は次の追記で証明済み。tag の gone / more の .any,.near は tag-more-check.py で全集合検査中。

## 17:41 指示: 強い MorePlace
MorePlace は .part だけ、または先頭 .to の後に .part だけ。EventMorePlace は実際の last の分解、n<l.length、同じ実番地への再評価、EventMoreStore は実際の write が l[n] だけを置換し count/長さを保つこと、型 Fits、書込みが参照 root を変えないことを証明。more_of_put_last は actual write、型、v≠none から More を導き、postplace を仮定しない。EventMoreJudge は read の more 保存と非read の消去、実際の R1 を Ok から取り出す。共通 done/Edge と各事象の移行はまだ残る。

## AtMore の共通出口と change
EventMoreFrame は More.transport、新変数、別の物への書込みを証明。数/bool の root とリストの物は型から別であるため More.new_scalar, More.write_scalar は disjoint を仮定に置かない。EventMoreControl の Form.morePre/morePost, MoreEdgeRule, MoreCleanRule, done_more_live_dead は事象の出入口だけ AtMore を運ぶ。goes_more は実際の全種類の辺が more を保つことを証明。古い局所 At の定理は移行の間残している。EventChangeMoreLive.change_event_more_live で実際の Judge R1 の4分岐から strict Fits を出し、実際の機械の write で Live を保存、非空の judge write の列で more=none となるので AtMore も出口に通す。条件は上の表。その他の事象は新しい出口へ順次移行する。

## put の接続の途中
EventLiveHand.hand_live は一般の実際の hand の At/Live/Said/Fits/非none を返す。EventPutLast.put_last_find は find の末尾 .last を型付き prefix の find に分け、実際の count で番地を選び、Way を返す（対象 slot の nonnone を仮定しない）。EventPutTyped.list_slot_write_typed は新要素の strict Fits と実際の write から全 Typed を保存。これらは独立コンパイル成功、追加公理/sorry 0。前段の change を含む 168ファイル（Event120）の空 out 再構築は成功。

## put の表と型の保存
EventPutTables.nested_write_tab は E の Lay と実際の Wr から、global/node の全表を保存する。挿入参照だけ Lay、既存参照は元の表の事実を使い、Tab を仮定しない。nested_write_typ は非空の道の実際の書込が global の非none と生存性を保つこと、元の out の参照を Coll.get_set で追えることを証明。新しい参照についてだけ WriteOutSafe（overlap する out または firm parameter から見える global への挿入時に node でない）を G/H/I の局所条件として残す。3定理とも標準公理のみ、sorry/追加公理なし。put はまだ部分証明。

EventPutSuffix.put_last_suffix は実際のリスト count の読出しから書込成功を導き、E の Acts/Sto/Kept と Said/Fits を用い、書込後の AtMore と Live を返す。古い slot は none でもよい。Typed、Tab、Live、More は後状態の仮定ではない。Judge の実際の列から E の関係を取り出し、hand/cleanup/find と接続する所は残る。標準3公理のみ。

EventPutJudge.put_nested_judge / put_after は実際の Judge.does の非空 way の put を hand → clean/stands → find → prep → writes → base → stores → more の列に分解する。put_more_fact は実際の最終更新を同定する。Lean 4.37.1 で3定理成功、標準公理のみ。

EventPutRelations は実際の put の prep（arenaTy=false の場合、Ok から owner の拒否条件を排除）、base が状態を変えないこと、writes から Acts と fitG の Free、last のすべての loan.way は非空、stores から weak Sto と Kept を証明。5定理とも標準3公理のみ。

EventPutAfterClean.put_last_after_clean は掃除後からの実際の機械ステップ（place、loses、write）と判定側（find、prep、writes、base、stores、more）を接続し、AtMore と Live を返す。find の fact 保存、strong=false、Said の fitG 変換を実際の定理から出す。arenaTy=false の last put。G/H/I の残りは掃除契約、Rely、Apart、node/OutSafe、Aside、型と段ごとの Ok。標準3公理のみ。

EventPutLastLive.put_last_event_live は last の非arena形について、実際の Base.step を hand→kept→掃除→place→loses→write→onE と展開し、実際の Judge.does の fact から AtMore/Live を辺に渡す。PutCarryClean は実際の事前掃除の契約、PutLastSide は型・Rely・Apart・node・OutSafe・Aside の局所条件であり、書込後の At/Live を仮定しない。last_kept は非空 way から自明。標準3公理のみで成功。put 全体としてはまだ部分証明。

EventNestedTyped: set_strict と nested_write_typed は任意の非空 way の実際の write で strict Fits と Typed を保存する。以前の last 専用から一般化し、空き slot の none の置換と raw inactive enum の spoilt も扱う。spoilt_strict を証明。3定理とも標準公理のみ。swap と nested fill にも使える。

EventPutMoreNone: 実際の Judge.store が more を保存（intoVar/Glob/Node/Out、aged）、非空の writes が more を消すこと、last でない putMoreJ が何もしないことを証明。普通の put の AtMore 出口に共有できる。標準公理のみ。

EventPutGeneralStores: 実際の store の strong は loan が1個かつ way が空という条件。任意の r.at_ で同じ putStrong を使えること、true の時は [q] かつ q.way=[]、実際の全 store から Sto/Kept を出すことを証明した。普通の put の次の注意: Base.place の more=true は、終端の list の添字を count より1つ広げる（.last だけではない）。従って通常の find（more=false）と無条件に同一視しない。終端添字の実際の番地と Fits は prefix から組み立てる必要がある。判定・機械は変更していない。

EventPutNestedSuffix.put_nested_suffix は任意の非空実番地への普通の put の write 部分を接続した。実際の read（旧値 none 可）、E の Acts/Free/Sto/Kept、Said と strict Fits から、書込の成功、AtMore（more=none）、Live を返す。強い store と弱い store の両方を扱う。実際の place と Judge の対応は別の部品で接続する。

EventPutPlace: 終端が .elem でない道なら、途中の any/near/var に関係なく Base.place true と false が等しいことを Lean で証明。EventPutOrdinary.ordinary_put_after_clean は実際の find とこの対応から非空の実番地へ書き、Judge の strong/weak store・more 消去と接続して AtMore/Live を返す（arenaTy=false）。終端 elem の一般形は prefix から扱う必要があり、実番地が空の時は root 更新の別証明が必要。4定理とも標準公理のみ。

EventPutOrdinaryLive.put_ordinary_event_live は終端が .elem でない非空の道かつ実番地が非空の put を、hand から事前掃除、find/write、onE/MoreEdgeRule まで接続。put の more=true/false 同一性は実際の機械から証明済み。PutOrdinarySide は局所条件（実際の道が非空の分岐に限定）であり post-At/Live を置かない。標準3公理のみ。

EventPutRootSuffix.root_write_typ / put_root_suffix は実番地の way=[] の場合にも、実際の書込から AtMore と Live を返す。条件は旧値非none、NoArenaAt（whole reset が他の node を消さない）、ScalarReady、E の実際の Acts/Store/Fits、OutSafe/Aside。root_write_typ は新値の strict Fits から global の非none を導出し、Tab は nested_write_tab の一般形。これを通常 put の deref/global root 分岐に接続する。標準公理のみ。

EventPutOrdinaryRoot / EventPutOrdinaryAll / EventPutOrdinaryRootLive: 普通の put の実番地が空の場合は root_write_suffix、非空なら nested_write_suffix に分ける。Judge の「whole」は裸変数のみで、global は空の way でも通常分岐であることを実際の does から証明。終端非elem の global、deref、field put を Base.step から onE まで接続した（arenaTy=false、root では NoArenaAt/ScalarReady を局所条件として残す）。標準3公理のみ。

EventPutPlaceEnd.at_put_append/place_put_append: 任意の非空 suffix に対し、機械の put の more=true は prefix の全処理（any/near を含む）では false と同じである。最後の添字だけを実際の more=true で評価できる形に分解する。標準3公理のみ。

EventPutElement.put_list_elem: more=true で実際の list の any/lit/var の終端を評価し、stop または長さ未満の実番地を返すことを証明。count+1 の slot が none でも、read は成功し型は要素型。sure=false と IdxOk は E の tri_idx の条件。last は別の証明、near は Shape の外。標準3公理のみ。

EventPutElementHere.put_elem_same / put_elem_here は配列・slice・list の任意の型付き prefix (Here) から、実際の more=true の普通の終端要素が stop または同じ物の型付き .idx 実番地と読める旧値（none 可）を返すことを証明。配列と slice は more=false の E の定理を再利用、list は上の拡張した count の部品を使う。標準3公理のみ。

EventPutElemJudge: names=false の stepOn は p の root だけに依存する。普通の末尾 elem を、任意の prefix の find と idx、lastFound（loan の末尾を追加する処理）に分解した。IdxReady（実際の Fact の full と sure=false）と prefix Ok から idx が状態を変えないこと、実際の find の結果と fact を同定する。標準3公理のみ。次は E の tri_idx と Way を結ぶ。

EventPutElemFind.put_elem_find は実際の prefix の find、tri_idx の IdxOk、more=true の末尾要素と、実際の Judge find の loan/型を対応させる。実番地は非空、読める旧値を返し（none も可）、空 slice は実際に stop。last_found_elem_way は配列/list/bare slice の Way を E から作る。終端 elem の一般形の機械/判定対応が通った。標準公理のみ。

EventPutElemAfterClean / EventPutElemLive.put_elem_event_live: 普通の終端 elem（array/list/slice、any/lit/var）の put も、Base.step から actual hand/掃除、実際の more=true の選択、write、Judge fact、AtMore/Live と次の辺まで通した。IdxReady は実際の掃除後 Fact の full と sure=false、I/H の局所条件として残す。末尾 .last は別の定理、.near は Shape で不可能。arenaTy=false。標準3公理のみ。

EventPutWholeFacts: countsAs は実際の Fact.nums だけを更新する（NumOnly）、says は実際の flags だけを更新する。says_at は新しい flag が some z のとき当該変数が本当に整数 z を持つことから、At を保存。countsAs_only / says_fact / says_at は標準公理のみ。

EventPutWholeRest/Local: 裸変数への put（mine、arenaTy=false）の実際の書込は既に生きている変数の Base.set と等しい。既存の C set_keeps と E gets・実際の countsAs/says から At/Live を保存し、more=none の時 AtMore を返す。nums の妥当性・lit の値の対応・実際の掃除後の ExistingSlot/ScalarReady/Aside、more が残らないことは名前付き条件。more が残る形は別途 frame が必要。標準3公理のみ。18:20 のスナップショットの Event135個＋依存42個（計177）は空 out から全て通り、sorry/追加公理0。以降は増分で各定理を確認している。

EventPutWholeJudge / EventPutWholeAfter: 実際の Judge.does の裸変数 put は hand、掃除（持ち運ぶ値を held）、gets、countsAs、arenaTy、says、外の変数なら store、の列と等しい。whole_put_run は入力の fact/nums を固定した actual state-run の分解、put_whole_after は judgeAfter と同定。標準公理のみ。

EventMoreEmptyFrame: 古い root の値が none なら、既存の More の root にもリストを含む物にもなれないことを実際の read/place から証明。More.write_empty_root は別々の番地であることを仮定に置かず、書込後の More を保存する。gets が古い Fact の has=none で more を残す場合に使う。標準公理のみ。

EventGetsMore.gets_more_fact: 実際の Judge.gets は、旧 Fact の has が none なら more を残し、そうでなければ clears の write が more を消す。後続の knows/loses/marked/renames/aged は more を変えない。More.write_empty_root とつなげるための分岐を導出。標準公理のみ。

EventHandMore.hand_live_more: hand が owner を移す時、実際の moveOut は more を消す。コピーの場合は there/inLoc が more を保存し、機械も同じ状態のまま。従って hand はもとの AtMore から AtMore/Live/Said/Fits を返す。標準3公理のみ。この部品を put/swap/fill/def/call の共通境界で利用可能。

EventPutWholeMore.whole_put_after_clean_more は裸変数の local/非arena put の more=none 仮定を消す。実際の gets_more_fact に従い、旧 has が none なら旧値が本当に none であることを Cov から出し、More.write_empty_root で保持する。それ以外は実際の Judge が more を消す。掃除後 AtMore から AtMore/Live を返し、標準3公理のみ。

EventWriteCarry.said_after_write / Carried.write: 実際の Wr、元の strict Fits、Judge.bringing が検査する Free から、運んでいる別の値の Said/Carried を書込後も保存する。swap の旧値を新値書込から old への代入まで運ぶ時に使える。標準3公理のみ。

EventPutWholeLive.put_whole_mine_event_live: 裸変数の mine/非arena put を実際の Base.step と Judge.does から全事象接続。hand_live_more、PutCarryCleanMore（value と More の事前掃除契約）、whole_put_after_clean_more、MoreEdgeRule を組み合わせ、More の消去を仮定しない。数・lit・既存 slot と arena 識別子の G/H/I 条件は残る。標準3公理のみ。

EventArenaWrite: resetArena は実際の root write と同じ arena 番地で node を kill する。Live.resetArena は g.mine の変数は node でないことと C kill_mem、Settled.kill から Live を保持。whole_write_lasts_dead は NoArenaAt より弱い NoLiveArenaAt（dead node の表行は残ってよい）で、以後の root write が live bit を変えないことを証明。H の anew との Cov/Said 対応を別に接続する。標準公理のみ。

EventArenaCommute.resetArena_write は実際の空 way の St.write が、root 自身が reset 対象でない時、先に同じ arena の node を resetArena で消してから root を書く結果と厳密に等しいことを示す。機械を変えずに H の reset と E の通常書込みを切り分けられる。標準3公理のみ。

EventStoreStable.weak_store_cov は機械を変更しないまま実際の弱い Sto が古い Cov を保存する（追加 loan/code、stale/renew/fresh の向き、bad guard の対応から導出）。印と数の Aside だけ別部品。捕捉変数の put の gets 後に続く store に使う。標準公理のみ。

EventPutCapturedSet.existing_capture_set_more は捕捉変数にも実際の Base.set/gets を接続する。g.mine や base 未満の物との disjoint を仮定せず、G の生きた slot（BaseExistingSlot）と新規挿入参照の WriteOutSafe を使う。Typed/Tab/Cov/Live/More を書込から導出。捕捉変数の書込を一律禁止する必要はまだ見えていない。標準3公理のみ。

EventPutCaptureRest: mine=false の裸変数 put の実際の Judge tail は says の後、tell writes、必要なら tell swaps、弱い store に分解される。captureStore_relation は実際の store から weak Sto と more 保存を出す。標準公理のみ。

EventPutCapturedLocal.captured_put_after_clean は裸の捕捉変数の非arena put を事前掃除後から、実際の Base.set と Judge gets/countsAs/says/tell/store の末尾まで接続した。追加の store は弱い Sto から Cov を保つので、二度目の機械の書込を仮定しない。More も gets の実際の保持/消去と store の保存で出す。G の live slot、OutSafe と数・印の条件は残る。標準公理のみ。

EventPutArenaSuffix.put_root_suffix_dead: reset 後の NoLiveArenaAt を使って、既存の root の E の書込証明をそのまま通した。ArenaResetRule は H に残す局所契約（実際の anew の直後の At と運搬中 Said、機械は resetArena のみ）で、事象全体の正しさは仮定しない。

EventPutCapturedLive.put_whole_capture_event_live は裸の捕捉変数の非arena put を実際の Base.step と Judge.does から次の辺まで接続。capture_kept は旧値の実在を Cov と実際の keptFull 条件から導く。G の生きた slot、既存の掃除契約、OutSafe、H/I の局所条件は残す。AtMore と Live の両方を返し、標準3公理のみ。裸変数の mine/捕捉の両方が接続済み。

EventSwapJudge.swap_judge は実際の does の swap 分岐を単独の J と同定。EventSwapRead.swap_read_prefix は Shape の非bare-slice の条件のもと、実際の there と Base.place/read を接続し、旧値が none でなく strict Fits、実番地に slice view が付かないこと、型一致、AtMore/Live の保持を導出した。stop は許す。標準3公理のみ。次は旧値の loans/codes を actual was から出す部分と、書込中の2つの値の保持、oldへの束縛。swap 全体はまだ未完。

EventSwapGather.tri_swap_gather: swap の非whole旧値に使う inLoc の union ループを Gathered の forIn として取り出し、Fact が変わらず、既に集めた loans/codes が保持され、Found' の実際の loan が示す旧値の全参照について Tells/There の証拠が集まることを証明。コード・closure捕捉の適合性は次の部品に残す。標準3公理のみ。

EventSwapWas.swapWas_other_actual は非whole の旧値生成の実際の inLoc ループ・node loan 追加・ages・fit が swapWasOtherJ と等しいことを示す。swapWas_other_said はその結果の Fact 不変、Said、full を E の fit_said と gather の証明から出す。SwapOldCodes は G の実際に集めた metadata についての closure/codes 条件だけを残す。標準3公理のみ。

設計上の判断（1/1 18:59–19:09 の議論）: 言語仕様を狭める必要が生じても、捕捉変数の所有物の移動・再束縛、部分初期化中の値の外部への流出を制限するなら実用上の影響は小さい見込み。arena は Ku の主要なメモリ管理手段なので一般的な利用を狭めるのではなく、生きた参照を無効化する再初期化・mark による巻き戻しだけを必要に応じて制限する。これは設計方針であり、現時点で仕様変更を決めたものではない。まず生成IRの条件・抽象機械との対応・G/H/I の契約で解けるかを確認する。

EventSwapWrites.swap_writes_relation は非whole swap の実際の bringing [G.v,was.v] と write の列から Acts、Told、新値（fit後）の Free、旧値の Free の両方を導出。swap_old_after_write は実際の E の Wr とこれらから、旧値の Said が機械の書込をまたいで保たれることを示す。標準3公理のみ。次は weak store と old への Base.set/gets の接続。

EventSwapNested.swap_nested_write: 非空の実番地への actual swap write/store を証明。store は putStoresJ r G {} と同一で、strong の条件も実際の単一loan/空wayから導出。AtMore/Live/Said（旧値）を同時に返す。more=none は actual write/store から出す。残るのは H の mark 変更と old の Base.set/gets、続く掃除、辺の接続。標準3公理のみ。

EventSwapRoot.swap_root_write は非whole分岐の実番地が空の場合（global、捕捉変数、deref先など）も、実際の root write/store で AtMore/Live と旧値 Said を保存。NoArenaAt と ScalarReady は root 用 H/I 条件として残る。標準3公理のみ。

EventSwapBind.swap_bind_old: 非whole の旧値への代入 gets は Base.set と C の assign_dead により Grown・AtMore・Live を返す。write が消した more を gets が復活させないことも actual gets_more_fact から導出。旧値 scalar の ScalarReady は I、slot/数/印の Aside は従来の局所契約。標準3公理のみ。

EventSwapMarks.swap_marks_plain / swap_mark_rule_plain: 実際の非whole swap の mark 付け替え段は marky=false の時、Judge の W を変えず、AtMore・旧値の Said をそのまま保存する。marky=true の場合だけ SwapMarkRule を H の局所契約として残す（機械を書かず、この段の Fact と元の旧値を対応させる条件）。標準公理のみ。

EventSwapAfterRead.swap_other_after_read: 非whole の旧値読取・Said 取得後から、実際の write/store、mark 段（通常型は証明済み、marky は H）、old の Base.set/gets を1つの Safe と Grown/AtMore/Live に接続した。実番地の root/nested の両方を扱う。掃除・辺と、先行 hand/there/旧値の read からの全事象結合は次段。標準3公理のみ。

EventSwapTail / EventSwapStages: Judge の do の分岐中に続きが埋め込まれる形を continuation の等式で分割。swap_cont_eq と swapJ_stages により、実際の swapJ を hand→there→whole/非wholeの旧値生成→実際の tail の各 W と Got に同定できた。通常型（arenaTy=false、marky=false）の非whole tail が swapBound と cleanJ の列に等しいことも証明。実際の does との等式 swap_judge と接続できる（追加公理なし）。次段はこの分解を swap_other_after_read / hand_live_more / cleanup と組み合わせる。

EventSwapTailLink.swap_after_other: 非whole・非arena swap の actual judgeAfter を hand/there/was/write/store/mark/bind/clean の段階結果へ完全に同定した。marky=true でも分解自体は成り立ち、H の SwapMarkRule は mark 段だけに適用する。標準3公理のみ。

EventSwapOtherLive.swap_other_event_live: 非whole・非arena swap を実際の Base.step と Judge.does の全事象として接続。hand_live_more → actual there/read（Sameも返す） → 旧値 metadata → actual write/store/mark/bind → done_more_live_dead。新しい束縛の Grown と AtMore/Live を次の辺へ返す。名前付き条件は SwapOtherSide と実際の旧知識の codes、段ごとの Ok、辺/掃除であり、事象全体の At/Live を仮定しない。標準3公理のみ。whole mine 分岐と arena reset を続ける。

EventSwapGhost: whole swap で Judge が旧値を take/moveOut してから gets するのに対し、機械は1回だけ write する。証明専用の空スロット swapGhost を置き、時刻・log を変更せず旧値だけを none にした状態に Left と Lasts を証明。実際の final write は swapGhost からでも元の状態からでも完全に同じ（log/now/arena reset を含む）ことを swapGhost_write で証明した。機械の実装は変更していない。標準公理のみ。

EventSwapGhostLive.swapGhost_mem/live/typ_tab: 証明専用の空スロットは実際の C の Mem/Fine、変数の生存/inj と ScalarReady、Typ/Tab を保つ（元の local 番地が対象）。Left と Lasts を使って既存の参照を追い、仮の書込ログを追加しない。標準3公理のみ。

EventSwapTake.swapTake_eval: whole の actual take p true false は通常 hand がコピーする型でも強制 moveOut する。metadata は既存 hand と同じこと（swapTake_value）、moveOut の実際の Fact（swapTake_state）、Ok なら通常 hand の metadata も Ok（swapTake_hand_ok）を証明。旧値の Said は E の hand_said_before を再利用できる。標準3公理のみ。

EventSwapHeld.handMeta_held は裸変数の actual there/inLoc/metadata が held を保存することを Tri の部品（touch/act/holders/usable/looks）から証明。whole swap の新値を held に積んだ状態の moveOut から Off を導くために使う。標準3公理のみ。

EventSwapWholeGhost.swap_whole_ghost: whole の actual take（新値を held に追加→旧値を強制 take/moveOut→held 復元）と証明専用空スロットを接続。旧値の Fits/Said と full、新値の Said、AtMore/Live を同時に返す。新値の Off は actual moveOut が held をチェックすることから導出し、仮定から消した。旧値自身の self-borrow の Off、Lone/Aside は名前付き条件。標準3公理のみ。

EventSwapWholeSet.swap_whole_set: ghost の Base.set/actual Judge bringing [was.v] (gets y G) を元の物への1回の実 write と完全一致させる。AtMore/Live を証明し、旧値の Said も Off から Free を出して書込み後に保存。mark rename が不要な場合は SwapRenameRule を証明し、必要なら H の mark 段にだけ残す。標準3公理のみ。

EventSwapWholeBind.swap_bind_whole: whole の old 代入で移る marks を実際の swapBindJ と同定し、C の assign_dead から Grown/AtMore/Live を返す。more=none は実際の gets の規則から。標準3公理のみ。

EventSwapWholeTail.swap_after_whole: 非arena の actual Judge.does の whole 分岐を hand/there/was/rename/gets/old束縛/clean の列と同定した。EventSwapWholeReady.swap_whole_old_ready: 裸変数の旧値に対する ScalarReady は Live.Settled と型一致から出す。I の余分な仮定にしない。標準3公理のみ。

この形式証明を処理系設計へつなげる方針と具体例は [f-theory-process-ja.md](f-theory-process-ja.md) に整理した。

EventSwapWholeReady.hand_read_value / hand_scalar_ready: actual St.hand が返す値は元の変数を読んだものと同一であり、scalar なら元の Live.Settled から ScalarReady が成り立つ。whole swap の新値の条件も仮定せず導出できる。標準公理のみ。

swap_whole_more_none と swap_whole_gets_more_none: whole の実際の moveOut が more を消し、続く gets でも空のままとなることを段階の補題として分離した。標準公理のみ。

EventSwapWholeAfterRead.swap_whole_after_read: whole の旧値の実際の読出し後、ghost take→mark rename→実 write→old への Base.set を1本の Safe/Grown/AtMore/Live に接続。新・旧値の ScalarReady はこの部品の呼び出し元で Live.Settled から供給できる（旧値はこの定理の内部で導出）。標準3公理のみ。残るは actual hand/there と doneE の接続。

EventSwapWholeLive.swap_whole_event_live: whole mine の非arena swap も actual Base.step/Judge.does の全事象として、hand→there/read→ghost take→実 write→old の束縛→掃除→辺を接続した。ghost の余分な write/log が実機に混入しない等式を使用し、旧・新の ScalarReady は Live から出す。標準3公理のみ。非whole と whole の両方が全事象の出口まで通り、arena reset だけを H の局所契約との接続として残す。

EventFillNestedLive.fill_nested_write_live は、通常の nested fill について actual store＋C/E write から Cov/Typ/Tab/Live を導出し、AtMore を返す。fill は Judge の more を消さないことを fill_stores_more で確認したので、この版では入る時点の more=none を I の名前付き条件にしている（全例検査の対象に加える。more を保ったまま別の物を書く場合は frame が必要）。標準3公理のみ。

EventFillNestedLive.fill_nested_place_live: E の actual tri_find から機械の place/read の成功・stop、型、実番地の loan を出し、nested fill の実 write/store と AtMore/Live へ接続。標準3公理のみ。次は hand と doneE の全事象接続。

EventFillNestedEvent.event_fill_nested_live は非pending の ordinary nested fill を actual Base.step と Judge.does の全事象として hand→find/write→掃除/辺まで接続。AtMore/Live が入口・出口。I: more=none、rootFull/型/辺、G/H: FillFree/Rely/Apart/node/OutSafe/Aside/掃除（具体的段の条件）。標準3公理のみ。pending root の mask+Live は引き続き移行する。

EventMaskedHandDead.masked_hand_live_dead: pending mask のままで actual hand がコピーなら同じ Live、所有物の移動なら actual write から Live を保存する。既存の PendingAt/PendingFresh と Said の証明を利用し、inj/alive を含む full Live へ移した。標準3公理のみ。

EventFillRootDead.fill_root_live_dead: pending root node の fill Root は旧 LiveBase の Cov/Typ/Tab を再利用し、実 write と C の Fine から full Live（inj/alive を含む）を保存。node の番地は変数の番地でないため ScalarReady の追加条件は不要。標準3公理のみ。

EventFillRootEventDead.event_fill_node_live_dead は pending root node の actual fill を full Live で hand→node write→unmask→掃除→MaskEdgeRule に接続。DeadEdges で次の集合に弱める。既存の LiveBase だけの定理から inj/alive も渡せるようにした。標準3公理のみ。pending AtMore と対象形の網羅確認は別に行う。

EventDefLendSlice.dead_part_lend_slice_rule: def の lend .all/.cut（通常の判定 extra=false/ptr=false）を実際の Base.Part.make / Judge.lend に接続。配列/list の Fits と実際の count、既存の bare/zero slice の長さから Bad を除外し、E の lend_val と C の part_keeps で strict Fits/Said/At/Live と以前の Carried を保つ。rootFull は actual lend の usableAt から導出し、仮定しない。Seeable/Shape、数の対応は局所 I 条件。標準3公理のみ。

EventAppendPlain: text のような非nodeオブジェクトを末尾に追加する時、既存の値の There/Said を保つ補題と Cov/Typ/Tab を保持する補題を作った。名前や caller out の範囲は Live.NewBoundary から供給し、印・数の Aside だけを別条件にする。標準3公理のみ。text Part と既存 Carried の成長に利用する。

EventDefText.dead_part_text_rule: 文字列 Part の actual .text n は型付き junk の [n]u8 を確保し、読み取り専用sliceを返す。textG の表を伸ばして strict Fits/Tells/There/Said を導出し、Mem/Fine/Cov/Typ/Tab/Settled/Live と以前に運搬した値の Carried を同時に保存。Grown を返す。Aside の印・数の条件のみ。今後の lenRange で text 長の上限は I の静的検査として使う。標準3公理のみ。

I の追加検査 fill-more-scan.lean / fill-more-check.py: 実際の判定の最終巡で、fill の hand の後にも more が残る回数を数える。併せて .var + [.to] の root 候補とそれ以外の syntactic fill を分ける。受理例で fill_more が出たら例を保存して止める。native runner の先頭64例で実行を確認、全コーパスを続行中（この時点では全例0を確認したとは言わない）。

EventDefTakePlain.dead_part_take_plain_rule: 所有物・参照・関数の metadata を持たない型の take p false（field/index/その他を含む）を、実際の there と Part.make の read/saw に接続。旧値が nonnone/strict Fits、loans/codes 空で full の Said、Carried/At/Live を導出。裸変数以外の plain take を扱える。段ごとの actual there の Ok は名前付きの I 条件として残し、full は仮定しない。標準3公理のみ。

EventNewFreshDead.event_new_fresh_live_dead: .def x .same [.new] の fresh 変数について actual pending node allocation→表の Grown→fresh variable→mask→掃除/辺を full Live で接続。古い物の live bit は allocation で変わらず、新変数は Live.new_env で単射/生存を保つ。DeadEdges で次の集合へ弱める。標準3公理のみ。

EventNewExistingDead.event_new_existing_live_dead: .new の再利用される mine 変数の形も actual Base.set→mask→掃除→次の辺を full Live で接続。ExistingSlot の place は Live.alive から出し、VarOutDisjoint は Live の呼び出し境界と mine から出す（captured 条件不要）。標準3公理のみ。

EventDefScalarMore.assign_dead_scalar_more: put と change の間に入る scalar の def は実際の gets の more 保持/消去と既存 More の scalar-frame（fresh/再束縛の両方）から AtMore/Live を返す。more=none を仮定しない。標準3公理のみ。

EventDefLiteralMore.event_def_literal_more_live は数リテラル def を full AtMore/Live に移行した。実際の counts/lit flag が more を変更しないこと、scalar の fresh/既存の書込が pending slot を保つことを導出し、次の辺まで接続。more=none の仮定なし。標準3公理のみ。

EventDefTailGeneral.defTail_at_more_general: ordinary def の末尾を実際の flag/lit 更新と数の更新（num、裸take、all lend、text の4形）へ分ける。数の実際の評価対応と literal が本当にその値である条件から AtMore を導出し、more が復活・消去されないことも示す。事象全体や post-Cov は仮定しない。標準3公理のみ。

EventDefNumMore.part_num_more_live: 数の Part（数式評価を含む）を actual num/Part.make に接続し、Same と actual tri_num_more から AtMore/Live/Carried を返す。結果が必ず .int であることも導出。put と change の間の +1 の def の証明に直接使う。標準3公理のみ。

EventDefNumEvent.event_def_num_more_live は .def x .same [.num e]（数式一般）の actual Base.step と Judge.does を最後の辺まで接続。実 Part の評価、metadata が default full、実結果が .int、literal の情報一致を証明し、scalar assignment の More frame を使用。put-last と change の間の +1 の数を作る def でも AtMore を失わない。Live/Grown を返し、数の valuation/範囲と局所型・辺の I 条件を残す。標準3公理のみ。

EventDefOrdinaryMore.event_def_ordinary_more_none_live は ordinary def の same を含む MakeReady の全形を、actual parts/Make/gets/flags/nums/掃除/辺と結び、AtMore/Live を返す。actual gets の後の more=none を I の局所条件として使う。scalar def の more が残る形は別の event_def_num_more_live で証明済み。parts が機械と判定で異なる .empty は次に分離する。標準3公理のみ。

EventDefEmptyLive.event_def_empty_live: .empty の actual Mean.machineWhat とJudge の ps=[] の違いを分離。numbers の要素は shape の junk スロット、非numbers は実際の dummy [.num (.lit 0)] で none スロット。空リストの Fits/Said、Base.set/gets/tail/clean/辺を AtMore/Live まで接続した（actual gets.more=none は I 条件）。機械の ps と Judge の ps の一致は仮定しない。標準3公理のみ。

EventEndsMoreLive.event_ends_more_live: end/turn/fail の3つを、実 machine/Judge の同じ ends としてまとめ、AtMore/Live を次の辺に渡す。非空の変数列では act .gone が more を消すことを実際の endOneJ と列の帰納法から証明。空列では objs が変わらないので掃除後の More を保持する。more=none の追加仮定を置かない。EndRules/EndLocal、掃除、辺の条件は従前どおりで、G/H/I の組み立てが残る。標準3公理のみ。

EventRetLive.event_ret_live: 値を運ぶ hand と used は AtMore/Live を保ち、full は hand の E 補題から出す。掃除後には実 Env.ends の Live 保存を使う。ret は局所の次の辺がないため、G の RetFrameRule に実際の return summary と掃除前 AtMore、閉じた frame の Live、返す値の Fits/Said を渡す形。RetMoreCleanRule と RetFrameRule は名前付き仮定のままで、G/H で導出する必要がある。標準3公理のみ。

EventArgsLive.args_live_more: call の引数を実 argsRun と machine fold の順で運びながら、AtMore/Live と先行 payload の Said/Fits を保存する。full は実際の hand の Ok から導出し、先行 payload の Off は I の prior 検査（実際の列）に対応する。標準3公理のみ。

EventCallLive.event_call_live: 実引数列と whoE の選択、再帰 .call の G 契約、実 Base.set/gets、掃除と辺を接続し、AtMore/Live を次の辺へ返す。CallLiveRule は実際に選ばれた callee の返り値と caller の Fine/Settled/asked/small だけを要求し、Live は CallFrameRule と Live.call_frame から再構築する。戻り先の型/ScalarReady/AssignDeadRule と actual callStored.more=none は I/G/H の明示条件。OutsideSmall は Promise から供給する。標準3公理のみ。

EventOpenHead.open_prefix_uncached: cached discriminant が無い時は実 St.find が St.place に一致する。E の tri_there から FoundZ、AtMore、Live を返し、St.right の所有変数検査も実 St.place の裸変数番地から導く。cached の位置との対応は別に必要。open の本番の列と spent/apart まではまだ証明していない。標準公理のみ。

20:07 独立再構築監査。19:50 のスナップショットから空の出力先へ依存順に全234モジュール（Event*.lean 201）を再構築し、さらに変更がないことを diff で確認して追加14モジュールを同じ出力先へ追加構築。Event*.lean 215、依存込み248、エラー・sorryAx・sorry警告0。836件の #print axioms は標準3公理の部分集合のみ。f-proof-audit-1950.log と f-proof-audit-extension-2007.log に結果を保存。未完成の open の試行ファイルは監査・push に含めていない。

EventOpenJudge.open_judge: Judge.does の open を、there と取得した asked/marks、実際の Part 列 openPartsJ、全結果を後で登録する openBindJ、moveOut/marks/clean の openFinishJ に分けた。同値は実際の Judge.does を展開して証明済み。機械の openE は各 Part の直後に set するのに対し、Judge は parts 全ての後で gets するため、先行名前の実値が後続の読取りと干渉しない枠の証明が必要。標準3公理のみ。

EventOpenBind.openBindJ_forM: 実際の all.filter/holds.any の印判定は、対象の名前が all に含まれるため、その名前の型の marky と等価である。実際の openBindJ を名前ごとの openBindOneJ の forM に分解した。全リストを仮定する必要がなくなり、逐次 set と遅延 gets の対応を証明する部品になる。標準3公理のみ。

EventOpenParts.openPartsFrom_cons / names / took: open の Part 列を実 Judge の前段と asked のリセットを固定した再帰へ展開した。得られる Got の名前列は入力と同じ順で、took は実際の Part.take true の有無に一致する。これで後の gets の入力を任意のリストでなく実際の計算結果に固定できる。標準3公理のみ。

EventOpenSingle.open_single_judge: 名前1つ、印を持たず、move も apart もしない open について、actual judgeAfter が there → actual Part → gets → cleanJ になることを証明した。これは判定側の局所展開で、機械側の cached find と Part の接続は別に進める。標準3公理のみ。

EventOpenNum.tri_open_there / open_named_num: names=true の本物の there が Cov と more を保つことを E の read から証明。open の数値 field/variant を受ける .num (.cut ... (.at_ q)) は通常の Part.num と異なり、機械の既知番地を使用する。実際の cached find が FoundZ になる対応だけ OpenKnownRead として分離し、型付き読み取りから int（junk の時も St.num が int を選ぶ）、AtMore/Live/Said/Fits を導出した。OpenKnownRead 自体の一般導出は残る。標準3公理のみ。

EventOpenSingleLive.event_open_single_num_live: 実際の .open_ p [(x,.num (.cut ... (.at_ q)))] false を、開始の read、Right、cached Part、Base.set と gets、掃除、次の辺まで接続。More が残る場合も scalar assignment で保持する。OpenStartReady（開始番地）と OpenKnownRead（cached からの field/variant 番地）は狭い対応条件として残す。uncached 開始は E から導出済み。複数名と owner/mark の場合はまだ局所接続していない。標準3公理のみ。

### 20:34 全証明再構築監査

walker修正後、空の出力先から開始した再構築を20:27までの監査ログで確認し、環境の停止後に同じ永続出力を依存順・更新時刻で再開した。追加の EventOpenParts / Single / Num / SingleLive も含む全254モジュール（Event 221）完了。sorryAx / sorry 警告なし、#print axioms 854件は標準3公理の部分集合のみ。f-proof-audit-walks.log に最終結果を保存。局所接続の残条件は前記のとおり。

EventOpenCached: cached root から1ステップの field/variant read を実際の St.find と Judge.find/there（names=true）で接続した。E の step_on を再利用し、Doomed は実際の touch から排除する。variant のタグ条件は Cov.asked の singleton tag から出し、root のオブジェクト番号も singleton root loan の Way/From から出した。OpenStartReady は root cache の way=[]、s=none、since=none のみ残る局所形条件（実番地の一致は仮定しない）。任意の projected root と複数名・印・所有は未完。標準公理のみ。

EventOpenCached.cached_variant_preconditions: root enum の singleton tag/loan と cached root shape から、単一数値 variant open の OpenStartReady と OpenKnownRead の両方を導出。実際の there の read が Asked を保持する補題（tri_there_asked）も証明。先読みしたタグが実際のキャッシュと結び付いた場合の数値名に対する2つの接続条件が消えた。root cache shape はまだ保存不変式として繋いでいない。標準公理のみ。

EventOpenCached.event_open_cached_variant_num_live: actual Base.step/Judge.does から数値1名の named enum root open の More/Live まで、前2つの stage assumption なしで直接接続した。singleton Asked と root cache shape、型・AssignDeadRule/掃除/辺のみ残る。任意の projected root、複数名、移動・印の open は未完。標準3公理のみ。

EventOpenCacheShape: RootCacheShape（root のキャッシュの way/s/since が空）を独立の局所状態不変式として定義。actual St.place の root read、tag での記録、tag cleanup の asked 保存、Same/write/set/hand の保存を証明した。これで root cache shape は tag 生成時の事実から得られる。全事象と呼出しの不変式に組み込む接続は残る。新axiomなし。

EventOpenNums.open_numeric_judge: 任意個の数値名の open (apart=false、各名が印を持たない) を分解。実際の openPartsFromJ は名の順を保持し全 Got が既定値、took=false。openBindJ はその順の gets x {} と一致し、judgeAfter が全 Part の後に遅延 gets、最後に cleanJ を行う式に展開されることを証明。機械の逐次 set とこの遅延 gets の交換を証明する土台であり、複数名事象の安全性そのものはまだ未完。

EventOpenFrame.open_cached_num_frame: 実際の Base.set が別の cached source object の read を保持し、oracle を消費しないことを fresh / existing（NoArenaAt と異なる object）で証明。cached immediate field/variant の St.find は固定番地で、St.num の実際の値選択と残り oracle は先行 set の影響を受けない。よって複数の数値名を逐次 set しても後続 cached numeric Part の読取り値と oracle が変わらない（実際の clock/log は比較同一を求めない）。判定側の act/gets 交換と全逐次接続は次。標準公理のみ。

EventOpenCommute.gets_empty_num_fact / plain_get_read_commute: 空の名に実 gets x {} を適用した際、共有/ビューなしの型なら、判定 Fact の更新は既定数値（full・loanなし）の上書き、flags/asked の局所更新、loses の数更新に正確に一致する。さらに Cx.actOn read とこの Fact 更新の順序交換を Array.ext で証明。既定数値にはloanがないので read がそれを bad にしない。これで複数名の判定側で遅延 gets と逐次 read を交換する単位が得られた。実際の Judge の W 全体と Ok をつなぐ帰納は残る。標準公理のみ。

EventOpenReadFact.actual_variant_get_read_commute: actual there (names=true、単一 root variant field) の Found/Fact と now の保存を、touch/usable/act の実際の monadic 列から導出。空の数値宛先の actual gets は Fact だけを更新する W の等式も得た。両方の読み順が Ok なら、逐次 gets → read と read → 遅延 gets の Fact が等しいことを証明。次は early read の Ok を late から出す局所条件（root の使用可能性、Asked tag、保持中loan）と複数名の帰納。標準3公理のみ。

EventOpenReadOk.actual_variant_early_ok: actual there (root variant、singleton Asked、root usable、held=[]）が Fact と touch sum だけを変更する状態等式を証明。空数値名の gets が source root と Asked のloan集合から離れていれば、早い gets の後の actual read の Ok は遅い read の Ok から出る。これで単位交換の早い側の Ok を仮定せずに済む（root usable、名前の非干渉、held=[] は明示条件）。複数名の帰納は次。標準3公理のみ。

- open の複数の数値名に向け、`actual_variant_get_read_state_commute`（EventOpenReadOk）で、同じ cached root の variant read と、別の空の数値変数への gets が、Fact だけでなく W 全体について交換することを示した。時計・Sum・held も含む等式。root usable、singleton asked、held 空、書く名前の root との相違及び asked の loans からの除外を用いる。Lean 4.37.1 で通り、標準3公理のみ。複数名の実イベントへの接続はまだ。

- EventOpenSchedule の `variant_serial_delayed`：実際の judge から取り出した read と空数値 gets の W 変換について、任意の長さの名前リストで「各 read の後に代入」＝「全 read の後に全代入」を示した。各 read/gets の実際の成立条件は前ファイルの定理で別に示す必要があるため、まだ複数名の事象が済んだとは数えない。3定理を Lean 4.37.1 で確認、標準3公理のみ。

- EventOpenScheduleActual の `actual_variant_delayed_serial` は、上の交換則を実際の `openPartsFromJ` と `numOpenGets` の合成へ接続。各 part の Asked 再設定、cut の there、実際の gets を含む W 全体の等式。残る条件は、各読みの root usable/asked/held の `VariantReadReady` と、遅延代入ごとの空・数値型の `VariantGetReady`。今後それらを静的条件と前の状態から導出し、機械の逐次処理を AtMore/Live に接続する。4定理を Lean 4.37.1 で確認、標準3公理のみ。

- `variant_get_ready_after_reads`：各 delayed gets の readiness を、最初の状態で名前が相異なり、空、かつ数・bool 等の views/shares のない型であることから導出。全 read が空の名前を空のまま保ち、gets が別の名前を変えないことを使うので、prefix ごとの仮定は不要。残る `VariantReadReady` の導出と機械への接続へ進む。4補題追加、Lean 4.37.1、標準3公理以内。

- EventOpenReadReady の `variant_read_ready_of_off`：各 read の root usable、asked、held を、最初の root usable・asked・held と `RootNoWriteBack`（root の VF には自分自身へ書き込む loan が無い）から帰納的に導出した。global root では RootNoWriteBack は自明。実際の read の Cx.hits/left/actOn を用いて root の VF 全体が変わらないことを示す。root の個別prefix条件を消したが、初期の RootNoWriteBack の導出または I 条件の分類と機械への接続が残る。5定理、Lean 4.37.1、標準3公理以内。

- `open_variant_numeric_judge_serial` は actual judgeAfter（実際の事象・gone・cleanJ）を任意個数の numeric 名の逐次 read/get の W と結んだ。判定側の入口は there p false の結果であり、その時点の root usable、RootNoWriteBack、asked、held、名前の相異・空・scalar を用いる。ここで判定の逐次性は証明済み、機械での複数名の set 安全の接続は未完。標準3公理で通った。

- EventOpenSerialReady は機械順の各 read/get に必要な Judge の root usable/noWriteBack/asked/held・空・scalar 条件を `variant_serial_ready` で入口の事実からまとめて導出。根とは別で Asked の loans に含まれない相異なる名前に絞った。さらに `variant_serial_ok_back` は実際の Sum touch の単調性から、末尾の Ok が各前段の Ok を含意することを示した。段ごとの Ok を仮定しなくてよい。5定理、Lean 4.37.1、標準3公理のみ。

- EventLendSomeMachine の `some_make_at_elem`：修正後の実際の .some_ は `St.at_ ρ false a [.elem .any]` と同じ選択・状態を返すことを証明。空窓は stop、正の窓でだけ要素を選び、since/now から born を保存する。C/E の既存の goes_elem/found_on を再利用する入口。Base修正後で Lean 4.37.1、標準3公理のみ。なお現在の Shape.part は .some_/.other/.rest を拒否するので、これらの C/F の型条件は補題を追加してから Shape への接続を検討する。全依存証明の再構築と5例の回帰は実行中。

- Base の .some_/.other のゼロ分岐変更に伴う既存 EventSmall.part_small の分岐だけを調整。成功時の small 保存、step_small、run_small、run_real を再確認、全7項目標準3公理のみ。後続の再構築は継続。

- 再構築で OwnerParts.part_light の既存の proof script がゼロ分岐の新しい Got に合わないことを確認し、.some_ の stop と .other の outside（Calm は twice/again のみを排除）だけを場合分けした。定理の文、判定、所有権の条件は変更していない。part_light 再コンパイル・#print axioms 標準3公理のみ。

### 21:14 レビュー対応（past 判定変更の前の確認）

SelectedRule と TagSelectedRule の入口に Settled を追加し、Live/LiveBase の実際の .settled から供給。selected_when の FlagTyped 条件にも Settled を渡し、selected_when_of_types は flag_typed_of を使って変数型の事実から導出する。At だけの過去の局所定理は SelectedAtRule/TagSelectedAtRule と改名し、F の Live 経路と区別する。実際の Live 呼出しと旧局所定理を含む変更25ファイルを、新 Base・past追加前の Judge で再コンパイル済み（標準3公理以内）。Typ.outs を使う追加の接続は保留。

### 21:21 past 修正について

ユーザーのレビューに従い Judge に past を追加した。旧 Typ.outs と toNode に依存する新規証明の追加は停止。Eの tri_stales/tri_looks/inLoc、Finds.Clean と Typ.outs、Fの VarOutDisjoint/NodeOutDisjoint/WriteOutSafe/Live の out 条件を新しい G の契約に合わせて再検討する。past は Summary の契約であり、初回の場所がノードではないことと、その内容の参照を次に使用する時には次の場所も past として伝わることを区別する。現行の lies'/Firm の過大な範囲と renew の d=2 例外も検証し、証明できないことを新たな全事象仮定にはしない。past前の機械修正と F の前提修正に対する再構築は並行途中、past追加後の再構築・証明はこれから。

- PutLastSide、PutElemSide、PutOrdinarySide、PutOrdinaryRootSide の node 条件を実際の st.place ρ destination true = .ok (a,s) の書込み先 a.o である場合に限定。4つの後半証明も同じ局所条件に変更し、既存の実行等式 hp を使う形にした。変更8ファイルは Base修正済・past追加直前の Judge の依存再構築で全てエラーなし、標準3公理のみ。past 追加後の全再構築は別に実施する。

### past の E 側の復旧（21:33）
`Logic.Up` に past の包含を足し、実際の `passed` を `tri_passed` で証明。Fact をそのまま保存し、old=true の out に対して「d=2 かつ out1 が renew」または固定点の `c.said.past` の要素であることを出す。例外は `PastExempt` として明示し、勝手に無視しない。`tri_passed_f` は Fact 保存だけが必要な act/stays/toldIn の修正用。Lean 4.37.1、sorryなし、標準3公理のみ。依存元の修正を続ける。

21:37: `tri_passed_frame`（sum に依存しない状態述語保存）、`tri_passed_loans_f`（stores/retへの準備）、`tri_stales_past` と `tri_looks_past` が通った。実際の stales を rfl で passed と残りの試験に分解し、後者の終了条件を示した上で `PastClean` の out 分岐を `l∈renew ∨ PastExempt f x d ∨ l∈c.said.past` にした。PastExempt は Judge の d=2・out1 renew 時の記録省略そのもの。静的 toNode は後半の既存の判定受理条件を示す中間述語だけに残り、新 PastClean の非ノード保証には使っていない。まだ Finds.Clean/Typ の新契約への接続は未完。

### 21:37 前提点検（WriteOutSafe / Typ.outs）
追加の受理回帰 a–c はコンパイラ・旧新判定とも受理、各 ok 12/12、bad/lost/stop 0。WriteOutSafe の direct/firm と Typ.outs は撤去対象であり、これらを仮定した既存の局所証明は新契約で再検証する。put/fill/swap にノードを書かない条件を追加しない。
EventPastContract.past_all_from_firm_conflict は、単純な「past の out に対する全 From のノード禁止」も強過ぎることを Lean で示す。深さ2以上で firm の out が past に入り、表に任意のノードがあると、From の firm 分岐は無関係なそのノードも含むため矛盾する。実際の入口到達範囲と汎用の Firm の区別が必要で、G での firm/inner/outs の契約と合わせて扱う。Apart の own/vars/alone/other は R8/R14 から G で導く方針、one/noin はその契約の確定まで残る。Aside（MarksOk と数の条件を満たす ν の存在）は事象後の未証明の H/I 条件であり、Fの局所証明が通ったこととは区別する。

21:43: EventPastContract に、入口で固定した直接の outs だけを対象とする EntryPast を追加。型表の node 属性から実機の OfNode を除けること（EntryPast.nonnode）、既存番地の型表拡張で不変なこと（EntryPast.grow）を証明。現在の値の中にノード参照を書かない条件ではない。加えて、calls の past 検査の実際の内側ループ（翻訳済み as_ のローン列）について tri_past_mapped / tri_past_mapped_all を証明：各ローンは .node ではなく、mine 以外なら呼出し側の said.past に入る。Fact は保存する。Lean 4.37.1、sorry なし、標準3公理以内。as_ の実際の到達経路および firm への接続は G の残件であり、EntryPast はまだ Typ.outs の完全な置換ではない。

21:46: G への橋渡しを追加。EventPastContract の EntryFrom は out のみ入口の実際の outs を使い、通常の From の firm 分岐をここでは使わない。mapped_entry_nonnode、mapped_is_nonnode は pastMapped と呼出し側 EntryPast、変数/グローバル/text の通常の非node 属性から、入口の実際の番地が非nodeであると示す。mapped_entry_contract は、翻訳結果が実際の番地をすべて覆う（Is）なら、全番地が非nodeであることを示す。Lean 4.37.1、sorryなし、標準公理以内。残るのは翻訳 seenAs の実際の到達範囲の証明（CallLink の tri_seenAs は旧 Call/Sig の形のため現行に合わせる必要あり）と、入口契約を現在の値の来歴・renew/stale に接続する E/H 部分。

- known 引数の .out x 1 について、実際の seenAs は元の引数のローンの変換だけ（状態を変えず0段）であることを seenAs_first で示し、calls の実際の内側検査をつないだ tri_past_first / tri_past_first_contract が通った。引数を渡す時のローンが実際の番地を覆うことを前提に、入口の非node契約を返す。深さ2以上・捕捉・不明な関数・firmの後からの書き込みは残件。標準3公理以内。

21:49: 新しい TypCore を導入。Typ のうち旧 outs 以外を持ち、固定した EntryPast を加えた。旧 Typ の投影は移行用で、outs 自体は一切使わない。nested_write_typ_core が通った。入れ子の書込みで新しい値の参照先が node でないという前提を一切要求せず、型保存・global/first の値の存在を示す。TypCore.same も通った。EventPastUse の tri_act_past は実際の act の「actOn より前」の Fact について past 記録を引き出し、tri_past_loans は outgoing loans 全件について同じ記録を出す。past_recorded_entry_nonnode は非例外の実際の直接入口番地に適用する。4+3補題 Lean4.37.1、sorryなし・標準3公理以内。
Finds.Clean を PastClean にし、新 tri_stales/tri_looks/tri_looks' が使うようにした。旧 inLoc の証明は LegacyClean 明記の移行中の条件付き経路として残る（Typ.outs を使うため完成ではない）。Moves は Up.past と passed のFact保存に適応しコンパイル済み。次は TypCore の全局所保存と E の inLoc/step/there を移し、put/fill/swap の WriteOutSafe を実際のイベント定理から除く。

- root_write_typ_core：根への書込みも WriteOutSafe なし。Wr.back と Wr.new の厳密な Fits から Typed を直接示し、global/first を保存。TypCore.grow も通り、元の番地の型表を保ちながら EntryPast も保存（vars/outs/globs の番地上限は Live/Fine から出す）。いずれも Lean4.37.1 標準3公理以内。再構築の Acts/Fitted も past 追加後に通ったので機械的なUp欄・passed保存の修正を記録する。

- EventInLocCore の tri_inLoc_tells は、実際の inLoc の全分岐（var/glob/out の直接・firm・node/text/raw）を TypCore に移し、値に含まれる各参照について対応する Tells が出ることを示す。旧 Typ.outs に頼らない。tri_inLoc_clean は新 Clean と Seen を返し、tri_inLoc_core が両者をまとめる。この段階で「値を読んだだけで全参照の There が成り立つ」とは主張しない。実際の次の使用の時点に passed/renew/stale と結びつける残件を明示。Lean4.37.1、sorryなし、標準3公理以内。

21:54: past新版での全例再実行は重複を除き5,541/172,558例（c1_tab 完了933、c1_ways 1088、near 1696、wrap 1824）まで。旧新受理1,873、拒否3,495、木なし173、判定変化0、新受理 bad/lost 0、受理ok0 は8例。既知の再開重複は除外し、集計は past-full-checkpoint.json に固定。Stores/Gone/Lend の passed/Up の機械的移行も新Judgeでコンパイル済み（旧の意味論の前提を解消したことは意味しない）。

- tri_looks_recorded と tri_inLoc_recorded を追加。looks/inLoc の実際の passed で、renew 当該位置でも d=2/out1 renew の明示例外を除き過去の使用を記録することを示す（Clean の「renew 又は past」より強い記録結果）。mapped_way_cases は、呼出しで翻訳された Way が非nodeであるか、唯一残る From の深い firm 分岐か、を具体的に分ける。後者を無関係な全 Firm への禁止で消さず、実到達の契約で扱う。Lean4.37.1、標準公理以内。新Judgeの依存再構築は97ファイルまでエラーなし（旧前提の解消とは別）。

### 22:02 事象境界の新しい形
EventPastControl.lean に AtCore（Cov, TypCore, Tab, More）を導入。Form.corePre/corePost、CoreCleanRule/CoreEdgeRule と実際の onE/doneE の接続を証明した。CoreSelectedRule は分岐後の Cov のみを求め、TypCore・Tab・More・Live は選択がメモリを変えないので補題から出る。.any の選択は selected_any_core で導出可能。join/either の実際の Base.step と Judge.does の接続も新境界で通った（2/23移行済、G/H/I の名前付き条件は残る）。旧 Typ.outs/WriteOutSafe なし。標準3公理のみ。
EventReturn.lean の retTailJ は past の記録を実際の Judge と揃え、ret_judge を再検証。依存再構築の heartbeat 不足を解消、sorryなし。全例再検証は near 2112/wrap2432/c1_ways1344 の再開点から継続、受理 bad/lost 0。
- head：Lean4.37.1 で再検証、sorry なし、標準3公理以内。AtCore/Live の事象境界へ移行済み。
- out：Lean4.37.1 で再検証、sorry なし、標準3公理以内。AtCore/Live の事象境界へ移行済み。
- point：Lean4.37.1 で再検証、sorry なし、標準3公理以内。AtCore/Live の事象境界へ移行済み。
- drop（CoreCleanRule と同型の DropCoreRule を使用）：Lean4.37.1 で再検証、sorry なし、標準3公理以内。AtCore/Live の事象境界へ移行済み。
- fillの旧条件付き証明のheartbeatのみ増やし再コンパイル成功：Lean4.37.1 で再検証、sorry なし、標準3公理以内。新契約への移行は別。
- end/turn/fail：EventPastEnds.lean の ends_typ_core は実際の kill の生存ビット変化から型Coreを保存。EndRules（個別の alias/Tab と H/I の Aside）、EndLocal の既存条件で新 AtCore/Live に完全接続（9/23事象が新境界へ移行）。旧 Typ.outs は使わない。Lean4.37.1、標準3公理のみ。
- EventFindCore：.to を含まない道の実際の find/there を新 TypCore だけで証明（part・elem・in_ と zero、idx、doomed、根、反復を含む）。旧 Typ.outs の仮定は不要。参照を辿る .to は別の残件。
- EventNumCore：数式に含まれる全ての place の読取り定理をパラメータとして tri_num_core_of を証明し、no-to の具体的な実例 tri_num_core_no_to を閉じた。
- EventPastCheck：実際の check の Base.step/Judge.does を新 AtCore/Live に接続。数式中の全 place が no-to なら E 側も済み、一般の .to は ThereCoreFor の証明が残る。More は判定の num loop が保存することから渡し、改めて仮定しない。check は部分移行として数える（9/23全形、checkはno-to形）。全補題標準3公理以内。

22:08: EventPastReach/EventInLocDeferred を追加。旧 inLoc の過強な There を、実際の read 時の OutRenewReady（old かつ node なら source out が renew）を条件に持ち越す。全 inLoc 分岐で Tells と条件付き There が通った。out_ready_direct_next は、次の直接入口 out の使用が past に記録されるか、d=2 例外なら元が out1 で renew であることを使い、この条件を解消する。深い firm と書込み後の値の来歴・実際の use まで連結する証明が残る。標準3公理以内。Typ.outs を仮定しない。

22:09 総当たり停止：c2_near 4402（0始まり）。旧新判定とも受理、機械とも ok 2 / outside 10。13,830本完全集計（失敗本は別）、判定差0、accept lost 0、ok 0 の受理74。数リストを rev で回す最中の logical count=0 に対し、機械の .other で親の count を読んで outside にする。seed0 の実状態で backing values [1,2,junk,junk]、count=0、既存の参照は o44.part0.idx0、St.read は ok 1。従って count=0 から既存参照が無効とは言えない。以前 .other n=0 は元の参照を返した。診断上の候補はその形に戻し、物理的に読める対象なら元の参照を維持すること。判定を変えず、機械の正式修正と比較再開は保留。失敗例と確認の短いトレースを past-stop-4402 に保存。
診断用コピーで .other n=0 だけ元の参照を返すよう戻し、同一 dump/新 Judge の12seed：受理、ok11/stop1/bad0/lost0。正式な機械修正はまだ行っていない。ユーザーへ報告・判断依頼済。
- EventStepToCore：.to の実際の stepOn を、新 inLoc の条件付き There と、一つの実際の source loan の局所 readiness（OutRenewReady または既に There）だけで証明。これは最終定理の新たな仮定ではなく E の残件を局所化したもの。
- EventFindBeforeReset：f.old=false の場合はその readiness を従来の Cov から出せるので、実際の find/there の任意の道（.to を含む）が新 TypCore のみで通った。no-to は old の真偽を問わない。残りは old=true かつ .to の、呼出し側の実到達・書込み来歴・renew の接続。Lean4.37.1、標準3公理以内。
- EventPastReads の重要な実行証明：act .read が old/renew を変えないので、read_loans_past は最後の全ローンについて開始時点の PastRecorded を返す。step_records_or_forwards は .to で実際に inLoc が全入力ローンの past を記録し、それ以外の step は同じ loc を次のローンへ渡すことを示す。steps_then_read_records は任意長の残りの道＋最後の touch/read について、最初の全ローンが必ず記録されることを帰納的に証明。先に実機の参照を読む必要があっても、後に Judge が検査する past の証拠を固定点の said から利用できる道がつながった。次はこの証拠を実際の .to の Tells/There と結合し、deep firm/書込み来歴を分ける。Lean4.37.1、標準3公理のみ。
- EventStepToLater：.to の実際の返すローンについて、非Sharedなら far が変更されても対応する out が残るため、未来の read の PastRecorded を局所 deref に返す証明。step_to_then_read_core は実際の残りの stepsOn/touch/act を結合し、未来の記録を仮定に残さない。step_to_direct_next_read は直接入口の次の out の来歴がある場合に、実際の後続検査で OutRenewReady を解消（d=2例外も含む）。未証明は実際の来歴の確立（G/H、書込み・深いfirm）、Shared が node に変換される分岐および read 以外の use への接続。aim は find の後に out への act がないので、後続実際の使用・I の列との接続確認が必要。標準3公理のみ。

22:16: EventPastWrites/EventPastFillSwap：Live.write_core と arena_back_core は TypCore.vars から変数がnodeでないことを出して Live を保存。実際の put の根/入れ子 write と store の suffix、fill の入れ子 write、swap の根/入れ子 write・old値の運搬を、新AtCoreで WriteOutSafe を仮定から完全に削除して証明した。実際にノードへ書く場合の正当な There/Firm、Apart/Rely、Aside は従来の G/H/I の残件。find/hand/cleanup/old binding の前後接続はまだ移行中のため、3事象は部分移行。Lean4.37.1、標準3公理のみ。
- 4402停止の証明面：EventListSlot.lean の numeric_list_physical_slot は論理長 k に無関係に数リストの全物理スロットを読め、noneではなく strict Fits と示す。retained_list_slot は一般の非noneスロットも同様。従って .other の count=0 だけでは元の参照が無効とは言えない。正式な機械修正はユーザー判断待ち。標準2公理のみ。
- EventPastPutLast：リスト末尾への実 write から More を生成する put_last_suffix_core、arena reset 後の死んだnodeを許した根 write suffix を AtCore に移し、WriteOutSafe を除去。More 用安定経路は添字なしから直接導出（Live/Typ に頼らない）。
- EventPastSet：既存 mine/capture の実際の Base.set、fresh の割当と型表の拡張、new_typ_core、assign_core が通った。新しい変数に node への参照を書ける。旧 VarOutDisjoint/CapturedOutTypes は型保存に不要。More は空の既存 slot か新規番地の場合だけ実際の保存から導出。既存スロット生存は Live、Gの捕捉別契約による。EventPastDefLiteral は def の数値リテラル全事象を新境界で通した（def は他のMake/Partが残るため部分）。全て Lean4.37.1、sorryなし、標準3公理以内。
- 旧の条件付き証明の移行再構築：EventLiveFillGeneral/EventPutWholeLive/EventPutCapturedLive は判定が大きくなったため heartbeat の上限のみを増やした。EventPutCaptureRest は Up の past 節、EventSwapHeld は act/looks に入った passed の held 保存を追加。再コンパイルでエラー、sorryAx無し。この再構築は旧 At の前提解消とは別。
- begin：EventPastBegin の実際の割当、再束縛、Cov と型表拡張、Live の dead から x を外す処理が新 AtCore で通った。beginJ の gone による More 消去も証明。これで新境界10/23事象（begin, join/either/head/out/point/drop/end/turn/fail）接続。ほか def/put/fill/swap/check は部分。

22:32: `EventPastTag.lean` の tag を新 AtCore/Live に接続。実際の enum 読みから Fits.alt により tag < many を導き、選んだ枝が prune されないことと free/asked の更新を Cov だけから証明。More、TypCore、Tab、Live を個別に保存。判定の gone=[] を I で確かめることを条件に、空の .vars は Base.step の直接の等式 `empty_vars_step` を使い、TagLiveClean は不要。`event_tag_core_no_to` は no-to の実読取りで通り、一般の .to は check と同じ未解決の E/ThereCoreFor に限る。tag は部分移行に数え、全形10/23は据え置き。Lean4.37.1、sorry・新公理なし（標準3公理以内）。

22:34: EventPastLook.lean に found_read_core/readP_safe_core（zero slice は TypCore.first の実在から読む）、shallow/deep の read→実 step→clean→edge を追加。More は there/deepTail の Fact 保存から、TypCore/Tab/Live は Same から返る。no-toの具体形も通った。deep は従来の DeepReady と一般 .to は E の ThereCoreFor が残るので部分移行。標準3公理以内。

22:34: EventPastAim.lean に tri_aim_core_of（実行される find の局所証明を受け取り、根が未初期化なら usable による拒否を両経路で証明）、tri_aim_fact と実 aim の step→cleanup→edge を追加。no-to と f.old=false の二つは E の既存 find から閉じた。old=true かつ .to では aim 以後の実際の利用との接続が残るため部分移行。More は判定の Fact 保存から自動的に引き継ぐ。標準3公理以内。

22:35: EventPastHand.lean。実際の Judge.hand の there/inLoc/fitG/moveOut を新 TypCore だけで接続し、実機 St.hand の copy/move 両方で AtCore/Live/Said/strict Fits を返す `hand_live_core`。元を空にする書込みの型保存・Tab は move_typ_tab_core で旧 Typ.outs 完全不使用、More は copy 保存/move 消去を導出。既存の移動条件 Lone/NoArenaAt/Off/Aside（G/H/I）は残る。退避されていた複数事象の前半を共通化できた。Lean4.37.1、標準3公理以内。

22:35: ret の両分岐（none/一変数返却）を新 AtCore/Live へ移行。`ret_hand_core` は手放す実値と retResult の Said、used の数の更新、More を保存し、RetCoreCleanRule で本物の掃除、RetCoreFrameRule で Env.ends の後の呼出し契約を接続した。旧 Typ.outs/WriteOutSafe 不使用、G の frame と搬送中の掃除契約/H/I は未証明と区別。標準3公理のみ。全形局所接続11/23、残り12（部分移行含む）。

22:36: call の実引数列（args_live_core：前の payload を後の hand が壊さないことを Off から示す）、実機 whoE の関数/クロージャ選択（who_safe_core）、実再帰 call、Live.call_frame と実際の Base.set/Judge.gets、cleanup/edge を新 AtCore に接続。CallCoreRule の前後は実際の呼出しだけに限定し、TypCore と More（呼出しで残る場合の実位置保存）を返す。Gでこれと CallFrameRule を示す必要がある。戻り先の割当で旧 Typ.outs/WriteOutSafe や f.more=none を仮定しない。全形局所接続12/23、残り11（部分移行含む）。標準3公理のみ。

22:38: `EventPastFillNested.lean` の tri_find_core_ready は no-to 又は old=false の実 find を共通化。実 hand から先の入れ子 fill を E の find / store / 実 write / cleanup / edge まで AtCore と Live でつないだ。WriteOutSafe は廃止。実際の書込み先が node の場合だけ There/Firm。More=none は I 検査、根の Shared/mask と old=true/.to は残件。fill は部分移行。標準3公理以内。

22:39: EventPastSwapOther.lean で非 whole の実 swap を新境界へ接続。実際の there/old-value read→inLoc gather→書込み→old値の Said 保存→印の付替え→Base.set への返却→cleanup/edge。旧 Typ.outs/WriteOutSafe は不要。GatherReady は実際に読み出す旧値のローンについて OutRenewReady（old=false なら無条件）、一般の old=true の実来歴とコードの G 契約は残件。SwapCoreMarkRule は H、marky=false では自動で成り立つ。swap の whole 分岐は別。標準3公理のみ。

22:40: EventPastDef.lean に実際の defPartsJ の prior と途中状態に固定した DeadCorePartRule/DeadCorePartsRules を移植。数（no-to）、関数値、変数全体 take の copy/move（priorOff 実検査から前の搬送を保存）を新 AtCore と Live で証明。ordinary def は parts→make_ready→assign_core→flags/number→cleanup/edge まで接続。More を空と仮定せず実際の数・flag保持と代入の結果を受け渡す。残りの Part（部分 take/lend各 view/new/closureなど）と非ordinary Make/mask は未証明、def は部分移行。標準3公理のみ。

22:42: EventPastChange.lean の LenFrame.typ_core と count_write_fit_core は旧 Typ.outs を参照せずリスト長変化の型保存を実 write から示す。change の全 R1 場合分け（数のみ、0、短縮、More の +1）と実際の Base.step / Judge.writes / Cleanup を新 AtCore/Live に接続した。一般の数式・placeの .to 読取りは共通 E/ThereCoreFor が残る。More 消去は実判定から導出。標準3公理以内。

22:43: EventPastSizeMore は、size が More の根であるスライス自身を書き換える場合でも、.part の列と先頭 .to の実番地の物・道は変わらないため More が保存されることを証明。スライス型の物自身は list の番地ではないので他の場所の値は変わらない。EventPastSize は数式評価→実際の slice 長の write→LenFrameの型・Cov・Tab保存→Live→cleanupを新境界に接続。従来の SizeRules（lenRange はまだ Live へ統合前、arena は H の所属契約、数の一般 E 読取り）を区別して残す。標準3公理のみ。

22:45: EventPastOpen/ EventPastOpenCached は single numeric open の実 starting address・known part・Base.set/Judge.gets・cleanup/edge を AtCore に移行。cached variant ではキャッシュの asked が singleton の tag と対応することを Cov から取り出し、step_on_no_to(names=true) により実機の cached field 読みの一致を導出（旧 Typ.outs 不使用）。uncached/一般の経路は E の ThereCoreFor または実キャッシュの局所対応、複数名の schedule・owner 等は未接続。open 部分移行。標準3公理のみ。

22:49: EventPastMask/ EventPastNew の新しい静的 pending mode と MaskCoreEdgeRule/実 edge の対応を実装。new の fresh/既存スロットの両方で、実機の空node追加と型表拡張、Shared handle だけ mask、実 gets、cleanup→pending 次辺まで証明した。More は pending node が旧番地を変えないこと、実際の代入時に保持又は消去されることから導く。旧 Typ.outs/VarOutDisjoint は型保存から消えた。def の .new 分岐は新境界へ移行。pending 中の他の事象と根 fill の接続は別。標準3公理のみ。

22:49: fmt.room と .other 修正後の再比較13,748例（新旧受理6046、拒否7159、木なし543、受理bad/lost 0、差0、受理ok0=74）。前の停止地点near4402を含む範囲は通過済み。past-fmt-full-checkpoint.jsonに保存。比較継続。

22:54: 341e4dc の深いlook修正。`deepTail` を実 Judge.does と揃え `deepLook_judge` の等式、`tri_deepTail_f`（非var訪問・aheadAll の Fact保存）、`tri_deep_visits_actual`（実 forIn の非var 全訪問の Seen/PastRecorded）、`tri_aheadAll_recorded`（実bounded ahead の保持された各非textローンで Seen/PastRecorded）を標準公理のみで証明。EventLiveLook と EventPastLook も再コンパイル済。DeepReady の実参照到達との接続は残る。回帰12×24seedでユーザーの訂正を確認、3ed5bcd記録。再比較0から開始済。

22:57: EventPastMaskedHand.lean の masked hand の copy/move と metadata の Cov、TypCore/Tab/More/Live 保存を PendingCore で証明し、fa2d2a2 にpush。標準3公理のみ。根 fill の接続を確認中。

独立確認（ユーザー報告、22:50）: Rust が拒否した25,473本から理由別と無作為で4,037本を抽出。Lean受理319本の48通りの走りで bad/lost/changed は0、ok 0は3本。深いlook修正後も319本の受理維持。これは標本であり、全件の健全性証明ではない。

23:01: EventPastFillRoot（e1365a5）で pending Shared の実 hand→rootのwrite→unmask→通常AtCore/Live→掃除→通常次辺を証明。旧Typ.outs、WriteOutSafe不要。H/IのAside、pending schedule、実loanのnoArena、GのRely/Apartは名前付きの残件。入れ子新境界も部分証明があるが全fill経路は未接続。標準3公理のみ。
23:04: EventPastOpenMany（14d7860）、EventPastOpenManyEventで任意個の数値名の実foldlMを帰納し、逐次のread/getsが判定の遅延順の状態と一致する補題に結合、実stepからcleanup/edgeまで接続。各名前には特定のJudge prefixに限定した実アドレス・代入条件を渡す。owner/apart、一般borrow/take名は残件。旧OpenReadFact/ReadOk/SerialReadyのpassed/Up修正も標準公理確認済。

23:04: 深いlook修正版の全例再比較 7429例のチェックポイント（新受理2641、拒否4562、木なし226、受理bad/lost=0/0、判定差0、受理ok0=27）。比較継続。

23:06: EventLendCore と EventPastDefLend に .lend .one の実 find・lendAt・insider・機械Part.make を新AtCoreで証明（no-to又は reset前）、Moreは実 read で保持／valueで消去する補題を一般Viewについて証明。Partの帰納列DeadCorePartRuleへ接続、標準3公理のみ。all/cut/rest/some_/otherとold=trueの一般.toは残件。

23:07: .lend .all/.cut を EventPastDefLendSlice で新AtCoreに移行。Fits から実 count を得て .bad にならず、実Part.make→新 lend_val_core と strict Fits→More/Live→DeadCorePartRule。標準3公理のみ。一般.to（reset後）、other/rest/some_は残件。

23:08: EventPastPutWhole / EventPastPutWholeEvent の変数全体 put（mine と捕捉変数の通常non-arena両方）を Base.step/Judge.does の実経路から証明。hand→kept→cleanupの搬送値→実place/loses/write→代入型・Cov/Tab/More/Live→数/flag→on/edge。捕捉の kept は実fullから導出済。arena reset と部分putの一般.toは残件。標準3公理のみ。EventFillRootEventDeadの再構築調整も確認済。

23:08: EventPastDefText。実text allocation の型表拡張、旧物の読み不変からMore、Live、Said/Fitsと prior Carried を保存し、DeadCorePartRule に接続。標準3公理のみ。

23:10: EventPastSwapGhost（0637011）、EventPastSwapWhole（1d1320f）、EventPastSwapWholeEventで通常whole-variable mine/nonarena swap の実step→hand→read→証明上だけのghostでheld/newとoldのローンを保持→物理writeへ戻す等式→oldのset→cleanup/edge を新AtCore/Live接続。旧Typ.outs/WriteOutSafe不要。旧値のScalarReadyはLiveから導出、new側Offは実moveOutで導出。H mark rename、G/IのLone/oldOff/AssignDead等は残る。nonwholeも前に部分接続済だがarenaや一般.toのE契約は残件。標準3公理のみ。

23:11: EventPastDefTakePlainで非owner・参照なし・コードなしの部分take(copy)を、実there/Part.makeとread-onlyのMore/Live保持から新DeadCorePartRuleへ移行した。no-to又はreset前。標準3公理のみ。

23:12: EventPastDefLendSome。空の .some_ が実stepで.stopとなる修正の上で、.some_と実 .elem .any の等式、選んだ要素のFound'/strict Fits/Said、More/Live保持、Judgeの実 usable から root full を導き、DeadCorePartRule へ接続した。Shape.part の iterator-specific な形の包括検査はIに残る。標準3公理のみ。

23:12: 深いlook修正版再比較 13844例、新受理6051、拒否7222、木なし571、bad/lost=0/0、判定差0、受理ok0=74。比較継続。

23:15: EventPastDefClosure（167e307）とEventPastDefClosureEvent。実の captures forIn/getsFuns の探索を通って全捕捉変数が full、Fact不変を証明。実 .code の capture 番地を EnvT と static capture 型から strict Fits/Said に結び、実Base.step/Judge.does の .clo（parts空、Meanが出力する形）を set→cleanup/edgeまでAtCore/Live保存。Gのclosure呼出し・gets summaryの意味は別の契約、Iの parts空はMean 260行の生成由来。標準3公理のみ。
新Judge下の再構築は既存依存318ファイル全部通過、追加証明込み332ファイルまで再構築成功（このclosure追加前）。

23:17: EventPastSetMarks（94f7cef）で H の marks/nums 条件を最終Factにだけ置く代入補題（既存／fresh）を証明。途中で印が登録されていないCovを仮定しない。EventPastDefMark で実defPartsJ→markの実built（任意引数から実markを作る）→getsと印設定をまとめた最終Fact→Base.set→cleanup/edgeまで新AtCore/Live。H MarksOk、I numeric条件は最終状態について残る。標準3公理のみ。

23:18: EventPastArena で arena reset の実killについて、live残存物は旧物・型表保持、Tabはlive物減少から、Liveはmineの非nodeから保存。Hの残りは実anewのCov/Moreと搬送値Saidのみ。0番予約物のnode=false（入口glob領域からG/Iで出す条件）を明示。既にresetした根writeについてNoLiveArenaAtからLastsを得て新AtCoreの実put suffixを証明。標準3公理のみ。

23:19: 新規EventPast*.leanの一括importを EventRevisedAll.lean で確認（最終定理ではない）。EventPastArenaの根write補題はEventPastPutLastに既にあったため二重定義を除去し、同時importも成功。

23:22: EventPastDeepNoView。views=false の型に入る実参照はすべて Shared（又は長さ0の特殊sliceでrefs無し）で、St.wholeはSharedの先を読まないことからDeepReadyを導出した。strict Fitsに沿った任意深さの配列・構造体・enum・own・count内listについて、全typeof子にnoneが無く、普通の参照へ進まないことを帰納。非bareのdeep look では Beyond Eの一般there以外のDeepReady条件を消せる。標準3公理のみ。

23:24: EventPastAround で .rest/.other の実aroundを証明。実idxのread成功から親のreadとcountが必ず得られ、論理count=0でも実際に読めるbacking slotなら .other は元の参照を返す。Part.make は .bad を返さず Same を保存する（返った参照のstrict Fits/Saidと実loan path の対応はまだE/Iの残件）。全標準3公理のみ。

23:23: 深いlook修正版再比較 27732例、新受理12924、拒否13770、木なし1038、bad/lost=0/0、判定差0、受理ok0=204。比較継続。追加証明込み338依存ファイルの再audit成功、deep_noviewおよびaround追加後は個別コンパイル済み。

23:25: EventPastDeepClosure。bounded onward が成功した時、初期ローン全てを含み、実nextの閉包になることを証明。DeepLoc（初期ローンと実VFの変数ローンからの帰納的到達）全てが実deepの返す列に入り、各varはfull、各非varは実訪問ループによってSeenとPastRecordedを得る。従来の単に訪問列の各要素を仮定する補題を到達閉包に接続した。Gの実out変換とaheadAllの実Firm到達との対応は残る。標準3公理のみ。

23:27: EventPastDeepClosureの追加で実inLocが返すローン列をFact/contextの関数deepStartLoansとして等式化し、実deepTailのforInを全起点のdeepOneへ等式化。任意の実起点ローンからDeepLocで到達するvarはfull、非varはSeen/PastRecordedという事実を**deepTail全体**から出す。aheadAll後にも保存。実機のout/firm到達の対応はG/Eの残り。標準3公理のみ。

23:27: 全体再比較30868例、新受理14540、拒否15264、木なし1064、bad/lost=0/0、判定差0、受理ok0=230。継続。

23:33: EventPastDefTakeMeta。metadataあり・非owner・部分take(copy)で、実 take の metadata gather と非whole swap の実 gather が同じ W と VF を返すことを証明。実read→strict Fits→実gather Said→Same/AtCore/More/Live→DeadCorePartRule。Gの捕捉コード来歴、EのOutRenewReady、Iの実 there Ok は対象の実prefixと読んだ番地に限定。標準3公理のみ。

23:35: EventPastAroundRest。実restの二乱数の区間が必ず親リスト/配列のcount内に収まること、親のFound'とactual loan pathの対応（.restと親.cutのviewed loans）があれば返るsliceのstrict Fits/Said/Thereを導出。親が生きている事・対応loanの由来はE/Iとして残す。標準3公理のみ。

23:35: ユーザーから held の参照先を辿らない holders の不足について連絡。深いlook版の比較をユーザーの要請で停止。完了41123例、受理18635、拒否20891、木なし1597、bad/lost=0/0、判定差0、受理ok0=234。別3915本のユーザー側検査終了まで一切再開しない。
23:37: Judge全3コピーに非readでheldローン閉包をチェックする修正を反映（8708bd1）。燃料切れで暗黙受理しないため、到達部分をさらに一回展開して新ローンがあればR8エラーとする。EventReachedに実reachedの初期ローン保持、1歩展開のmembership、閉包なら任意の帰納的HeldReachを含むこと、実holdersが受理なら非readで全到達loanのhitsがnone（readは直接のみ）を証明。標準3公理のみ。旧Move/Acts/Goneの直接ローン自由性はこの強い補題から出す移行中。ユーザー報告の90拒否/8受理/320標本差なし及び5365別組でbad0は独立報告として区別し、今回の全比較結果に混ぜない。

23:40: EventLendCoreExactで、lendの証明の存在的なFoundを実findの返値そのものに固定した（実tailのLent/Firmly/loansを証明）。.restの親が同じ物/正しい型/実view経路である条件をRestParentReadyとして実selected sourceに限定し、実Part.makeの二乱数とaround、Said/Fits/More/Live、rootFullの実usable、DeadCorePartRuleまで接続。parent対応とShapeのiterator形の検査、no-index fallbackは残件。標準3公理のみ。


23:43: EventReachedWrite。実actの書き換えで旧ローングラフの全辺が残ることと、成功した書き込みで書く前の全HeldReachローンにhitsが無いことを証明（tri_write_reached）。標準3公理のみ。


23:43: EventReachedGone。実move-outは変数の行を消した後に検査するが、その変数に達する経路は消えた行を辿る前に検出される。実tri_leaves_reachedで書く前の全HeldReachローンが移動変数を指さないことを証明。標準3公理のみ。

23:44: EventRevisedAll に追加の holder/write/gone と rest/take の証明を含め、一括importが通りました。総当たりは停止のままです。


2027-01-02 00:15: EventMeanwhileHeld。実 Judge.meanwhile の式を calls の入口状態と終了状態に展開し、closure 自身以外の実引数と以前のheldを入口に保持し、callsから戻った時に元のheldへ戻ることを証明。受理されたmeanwhileは実callsも受理（印の片付けでエラーを隠さない）。入口heldが保たれている実holders検査では各引数の全到達ローンにHolderCheckedが出る。Gでは実callsの各操作までheld保持をつなぐ。6定理の公理は標準3以下。総当たり186220例は5c7bbf0固定のGitHub Actions run 53156782009へ移管。

00:25: EventOtherSelected。実 .other の親のcountと同じ乱数選択が C の普通の要素選択と一致することを証明（other_parent_pick）。選ばれた実referent の Found' と実Judgeのloan path 対応があれば strict Fits、Val'、There を導出し、Same時の Found' 保存も証明。標準3公理のみ。次は actual Part.make + AtCore/Live/Carried に接続。parent path対応はE/Iに残す。

00:31: EventPastAroundOther。実 Part.make .other の親無し／count=0 fallbackと正のcountの sibling の全分岐を実findと実loanからstrict Fits/Said/AtCore/Live/Carriedに接続。親Readyは実selected sourceと親のtype/pathに限定、text条件とviewsはIに残す。元varのfullは実usableを通ることから導出しDeadCorePartRuleまで接続。全定理は標準3公理のみ。Shapeのiterator除外は依然I残件。

00:32: EventRestFallback。実 .rest の親idx無しfallbackで、既存bare sliceの窓をそのまま返す場合のstrict Fits/Said/There、実Part.makeとAtCore/Live/Carried、DeadCorePartRuleを証明。実sourceの有効なbare窓とloan path一致をRestFallbackReadyとして限定。ゼロ特殊sourceと一般Shape/E対応は別残件。標準3公理のみ。

00:33: EventRestReady。parent/fallbackの選択を実機のplace/read結果で1箇所に限定したRestReadyから、その状態に対応する2つの実証明を場合分けして単一のDeadCorePartRuleとして接続。実place/readの決定性を使い、全状態で一律の枝を要求しない。標準3公理のみ。

00:35: EventPastDefExtra。Mean.holdのextra事象は機械が.one/.all、Judgeが.other（readのみ）を行う違いを、実findのbare条件でloan paths等式化。実機のPart.make、実Judge.defPartJ true ptrをShape/typed readからstrict Fits/Said/AtCore/Live/Carriedへ、DeadCorePartRuleまで接続。ExtraViewReady（.one又は.allでbare）とShape/I条件は次の検査対象。ptr flagはextraで無視されるので両方対応。標準3公理のみ。

00:37: EventRestZero。特殊0番の長さ0のsliceはrefs無しで、任意の要素型へFits.zeroが成立する。実sourceがZeroなら実Part.make .rest の0窓参照、AtCore/Live/Carried、DeadCorePartRuleを証明。標準3公理のみ。RestReadyへこの第3場合を統合する。

00:38: EventRestZeroにRestReadyAllとdead_core_part_lend_rest_all_ruleを追加し、実sourceのparent、bare fallback、Zeroの3場合を単一のDeadCorePartRuleへ統合。実place/readの決定性で枝を選び、状態全部で固定枝を仮定しない。標準3公理のみ。

00:40: EventIteratorShapeBoundary。現Shape.partは.some_/.other/.restの貸し出しを全てfalse、また.ptr型への貸し出しも全てfalseとすることをLeanで明示。したがって新しいiterator部品の局所証明は、生成されたsafe loopを定理に含めるShape/Mean/Load側の拡張なしではF全体完了に数えない。標準2公理のみ。変更はまだ行わない。

00:38: EventRevisedAll に今回の新規meanwhile、other、restの3枝、extra、Shape境界の証明を全て追加し一括import成功。新環境で327 oleanを必要依存順に再構築済み、標準3公理まで確認。F全体定理は未完、23事象は全形12・部分11の保守的分類。ユーザーの追加rest 3500例は旧Mean・5c7bbf0 Judgeの別CIで検証し、Mean所有型初期化更新は既存CIと分離する。

00:46: ユーザーのowned-begin.patchをMean全3コピーへ正確に反映、同一SHA-256 9d38a8cb9eeb0b5591edc79593d31f826e6223eaa5d7096f52e0b9a88056b15f、Lean4.37.1で3コピー成功。beginValueを実hasArray && !unmadeに合わせ、begin_value_owned_noneを証明、begin_value_fits/refs/codes/scalarを更新。EventLiveBeginとEventPastBeginのzeroCheckも実zeroが必要な時だけに弱め、両イベントの証明再構築成功、標準3公理のみ。Judgeは5c7bbf0のまま、Val'.emptyも維持。旧全比較CIは旧Mean固定で継続、更新後の対象型だけを別比較する。17回帰はユーザー提供。

00:48: Shape境界の補足。Kind.walksの隠れた.ptrを.lentへ置換するMean.eventsT修正は既に20:13に入っている（walks-ja.md参照、asIs=false限定、値コピー・read/write回帰は済）。今回のShape.false補題が示す残件はiterator viewの.some_/.other/.restのShapeへの追加と、明示的な実.ptrの範囲、およびwalker変換の正当化であって、隠れwalkerの置換を再実装する必要はない。

00:49: EventOwnedBeginSelect。hasArray && unmade=falseの型について旧begin値と新begin値が等しい、差があれば必ず選別条件true、選別型では新値noneという3定理を証明（標準2公理）。新旧差分のI選別は実Loadの変数型全体にこの条件を掛ける。プログラム全体の型列不変は別のMean対応義務。外部CI旧総当たりは継続。

00:52: EventDefMetaReady。defMetadataの実整数アドレス判定をmetadataRawとして実post-parts状態に固定し、任意の実intCheck/anyMがFactを保つこと、raw=falseなら実defPrepareがmergedGotと同じであることを証明（noPtrを丸ごと要求しない）。.lend/.text/.new/.fnだけの列はaddressFreePartからmetadataRaw=falseを導出。標準3公理のみ。一般defへの接続を続ける。

00:55: EventMakeShapeReady。実Shape.makeが通るordinary Makeのsame/struct/array/alt/own/empty/wrapについて、Shape.partsが通る型列とMakeReadyを定理で導出。shape_make_ready_uniformは型列tsを先に固定し、実値列の長さだけで全vsについてMakeReady。空きnumeric storageのEmptyRoomRuleもShapeの実検査から導出。標準3公理のみ。F defのready仮定を削る部品。

00:56: EventMakeShapeReady追加。実makes成功で値列長=Part列長、GrownでMakeReady保存、Shape.makeから型列とShape.partsを固定し任意の実成功makes/Grown後MakeReadyを導出（shape_make_ready_after_parts）。F ordinary defのMakeReady仮定の消去に使える。標準3以下。

00:59: EventMakeShapeReadyのmakeTypesを実World・Make・型・partsの関数として定義し、Shape.makeが通ればその**固定された**tsでShape.partsと任意の実値列にMakeReadyが成り立つことを証明（shape_make_types_ready）。任意の型列に対するparts ruleを要求しない。標準3公理のみ。

00:59: EventPastDefMeta。実event_def_ordinary_metadata_coreでnoPtr（参照型全除外）をなくし、実post-partsのmetadataRaw=falseだけでBase.step/Judge全def接続。event_def_ordinary_shape_coreではMakeReadyを仮定から消し、実Shape.make及び具体的makeTypesに固定したDeadCorePartsRulesから証明。既存makes/Grown/実assign/cleanup/edgeでAtCore/Liveを返す。標準3公理のみ。ReadyScalar/AssignDeadRule/数・G/H/I条件は残る。

01:01: EventScalarDefReady。実 .num成功はintでnaked junk無し、whole-variable copyは入力Live.Settledとその変数のscalar型からjunk無し。ScalarDefSource（数/boolの.sameは.num又はscalar変数全体take、入力状態で限定）から実makes・builtのScalarReady導出、他MakeはMakeReadyから自明。標準2公理のみ。ordinary defのreadyScalarを消す部品。

01:01: EventPastDefScalarで実ordinary defのreadyScalar（完成値の仮定）を消去し、入力ScalarDefSource（実Part形式/入力scalar元型）とLive.Settledから導出。Shape.make固定型列/actual metadata/実機Base.step・Judge・AtCore/Liveまでつなげた。標準3公理のみ。なおAssignDeadRule・G/H/IとShape適用範囲の条件は残る。

01:02: EventDefLiteralExactで実defLit(.same・単一.num(.lit))と実makes/built結果=int zを証明し、EventPastDefExactでordinary defのliteral完成値仮定も消去。新event_def_ordinary_exact_coreはmetadata/MakeReady/ScalarReady/literalを実入力・実処理から出す。標準3以下。AssignDeadRule/数/GHI契約とShape適用拡張が残る。

01:03: 新Meanに対してactive F umbrella＋指定A–E前提（NumLink/NumRight/Lend/Kept/OwnerRun/OwnerTable/Theorems）を必要依存順に再構築。353モジュール、#print axioms約1266表示、エラー/sorry/新公理0。EventRevisedAllに最新のdef metadata/MakeShape/scalar/literal/owner選別を含めた一括import成功。verify/found/f-audit-owned-mean.jsonに実集計。全ファイル無差別ビルドで見つかった旧G実験CallLink.leanはactive Fチェーンに未import・旧G定義不整合のため今回の監査対象外（Gで要移行）。F全体の定理はまだ未証明。

01:04: EventPastAssignSetup。ordinary def代入のNoArenaAtをNoLiveArenaAtへ弱め、既に死んだarena行は許す。実lookup・Live.alive・notDeadと固定boundからdestinationを導出し、AssignSetupにGのApart、H/IのAside/arena/mine/dead/境界だけを明示。existing_set_no_live_coreとassign_setup_coreは標準3公理のみ。生存nodeを消す実arena resetはH接続が別残件。

01:05: EventPastDefSetupでactual ordinary def/Shape/固定ts/実metadata/入力scalar/実literal/AssignSetupを一つのevent_def_ordinary_setup_coreへ統合。Base.stepとJudgeからAtCore/Liveを返す。NoLiveArenaAtで死んだarena行を許し、destinationはlookup/live/deadから導出する。標準3公理のみ。Hの生きたarena reset・G Apart・I/数/guard/edge/cleanupなどは別残条件。

01:06: EventMineApart。Liveのstart/locals/outs_before/inj、型表の変数非node/非textから、mine変数の物を全Locの別名が指さない（firm out fallbackも排除）ことを証明。これでmineへの書き込みのApart.own/vars/aloneを全て導出、base/otherはmineで自明、残りone/noinだけをG入口のApartEntryに集約。標準3公理のみ。ユーザー指摘のG契約を局所書き込み側から大幅に狭めた。

01:07: MineApartをAssignEntrySetupへ接続し、event_def_ordinary_entry_coreでordinary defの代入Apartを丸ごと仮定せずLive/型表から導出。G入口のApartEntry.one/noinのみ明示（Gの契約として1回）。Base.step/Judge・AtCore/Live、他の既存入力条件を保持。標準3公理のみ。

01:07: MineApart/AssignSetup/DefSetup/DefEntryを含むEventRevisedAllの新Mean共同import再確認。active依存357モジュール、#print axioms1273表示、エラー/sorry/新公理0。指定A–E前提も再構築済み。旧G実験CallLinkは未importのため除外。旧Mean総当たりnear48,316例完了、03群中残c1a/wrap、対象owner配列型は必須再比較により置換する。

01:12: AssignDeadRule の共通化。EventAssignChecked の assignSiteCheck は実際の machine event の writesSlot、mineCheck、CFG dead 集合、実際の Judge assignment prefix の vs.size を検査し、mine/bound/notDead を導出。EventMineApart と合わせ、実 lookup/Live の既存・fresh 分岐を使う。EventAssignGrow では Cov の marks/made/classes/last/nums を newVarG へ運び、代入前 oldAside を除去（I: arenaNamesCheck、last と marks.arenas に text が無いこと。全例検査は未実施）。EventAssignSites の ordinary def・call・単数数値 open は、旧 AssignDeadRule/AssignEntrySetup を要求せず、共通の assign_checked_grow_core を実際の Base.set と Judge prefix に適用。G: ApartEntry.one/noin、H: 活きた arena の reset 接続、H/I: 代入後 Aside、I: site/arenaNames の検査を残す。複数 open・owner/pending・swap への完全移行はまだ。3ファイルと共同 import を Lean 4.37.1 で確認、11本の #print axioms は標準3以下、sorry/新公理0。38,024例の旧Mean受理bad/lost=0、ok=0の803例は独立標本でpanic/無限ループを確認、終了性と安全性を区別。該当own配列型は必ず新Meanで置換。

01:14: EventAssignOpenMany で cached variant の複数数値 open も同じ共通代入へ移行。実際の open の names から writesSlot の所属を証明し、各 serial Judge prefix で site/arenaNames を検査。実 foldlM を帰納し、Grown・AtCore・Live を次の名前へ渡す。旧 AssignDeadRule なし。2定理と共同import成功、標準3公理のみ。

01:17: Shape 拡張の第一段 EventShapeIterator。iteratorPartShape / partShapeExtended の候補を別ファイルに定義し、既存 Shape が落とす some_/other/rest を正確な lent/slice 型・書き込み可否へ結ぶ。some_ は実 Shape.place と stepTy により要素型、other は非bareの元の型、rest は非bareかつ末尾の明示 .elem の型に限定（bare fallback をまだチェックへ広げない）。各チェックから既存の DeadCorePartRule を導く。other/rest の実親・パス対応、数、一般 .to は E/I/H の残条件。raw ptr は通さない。7本すべて標準3以下で共同import成功。まだ既存 Shape.make/ev の変更・全例検査・一般 rest は未完。

01:20: EventShapeMakeExtended の parts/make/ev 拡張候補を実型列 makeTypes と MakeReady に接続。旧Shapeが受理するPart/Make/evは拡張も受理する単調性を証明。旧判定・既存Shape本体はまだ変更していない。型付きsome_/other/restを受理、raw ptr/不一致型は拒否する5つのLean rfl回帰。EventShapeDefExtended の event_def_ordinary_extended_core は実Base.step/Judge.def、拡張Make、固定実型列、共通代入を接続し、個別DeadCorePartRule/G/H/I前提でAtCore/Liveと次辺を返す。全例検査、parts ruleを拡張checkから全て構成、一般rest/親path/old=trueのE、pending、F帰納は残る。標準3以下、joint import成功。

01:33: ユーザー独立標本1250/受理487、assignSiteCheck/arenaNamesCheck約25万箇所外れ0（ordinary def実parts後、call/openは事象前後のみ、実途中は未確認）。Shape標本受理334・到達事象約55.6万、失敗8438→8429、全事象OK9→9。ライブラリ8282,ユーザー147。Kind.madeのptr一律lent化はput型246件を新生し不採用。優先をscopeへ変更。EventScope: Judge.solveのrunsのroot/edgeをそのまま再現した燃料付き閉包、閉じていることを別検査、最小到達集合との同値を証明。machineNamedはopenのfn/明示own destructorも検査。eventScopeはCFG前向き閉包と実辺の保存。外部はLibrary.promises/rooms/throughの正確な名前に限り、実Base.stepに対するExternalStepContractをGの明示前提にする（Promise.runだけで本物を保証したとしない、raw pointerというだけで免除しない）。間接call/cleanupのコード来歴はGの残件。scopedShapeCheckと実reachable eventのShapeチェックを証明。標準3公理以下、共同import成功。ユーザー提供のShape走査を shape-scope-scan.lean に拡張：all/reached/conditional（既存の名前付き外部契約除外）の3尺度、Judge runsの独立コピーとの一致、closedScope、外部名・unknown prim・残失敗を報告。Lean --run空入力で型検査確認、実標本未実施。wrap旧Mean 37876例、受理14438/拒否23132/木なし306、受理bad/lost0、ok0=758、旧受理→新拒否30（96seed bad未観測、断りすぎ候補）。結果は暫定、own配列型の必須再比較を待つ。残CI c1aのみ。

01:36: EventBareMake。Make.bare は active variantの1欄のみなら実builtでstrict Fits、CarriedのSaid/refs/codesとfullも保存できると証明。空の別variantは実builtが .int 0 を返すため、Shared(.ref)のstrict Fitsは偽（bare_empty_shared_boundary Leanで証明）。単純にShapeのfalseをtrueにしてはいけない。barePartShapeは実takeのenum型・nicheタグ・単一欄の型・shares/views一致を検査。bareRootActiveCheck は実Fact.askedが当該rootのsingleton tag/singleton root loanであることを検査し、RootCacheShape/cached_root_object_core/cached_single_tag_coreから実Part.make成功値のtagを導出（post値仮定なし）。このroot形の検査が実コーパスのbareを覆うか未測定。全8定理標準3以下・共同import成功。一般bareのnull表現を許す方向は、nullを実際に使わない条件または新しいnicheの型不変条件が必要。無条件にSharedのFitsにint0を追加しない。次は走査でどのbareが実際にactive確定するかを数える。

01:37: ユーザー提供assignスキャンを assign-prefix-scan.lean に発展。既存CFG流れとmay-dead集合からactual defPrepare、callCleared（comesの時）、open delayed（mark準備後）/single/numeric serial、noarena swap whole/other の実代入prefix Factに assignSiteCheck/arenaNamesCheckを適用し、各stage別件数、外れ、dead/arena有りを記録。bare総数とroot/singletonAskedを別集計。Lean --run空入力型検査済、実コーパスはまだ。mark/cloやarena swapの未測定prefixは明示。ユーザーの独立実測と混同しない。

01:40 ユーザー独立の到達scope実測：既存c1受理334中231、追加受理313中225、総456/647=70%（旧Shapeと拡張Shape同数、全関数9/334）。失敗分類を消した場合の見込みarena.markのみ554/647、bare追加600/647、chain追加625/647（実証結果ではない）。arena.mark のみ通常bodyを外部契約として認める scopedPolicyCheck/ScopedPolicyCalls・scoped_arena_mark_contract を追加、既存primitiveにも名前付き契約要求。Shape走査にMARK_ONLYとBARE_STATIC_POTENTIAL（active tag未確認）、PROG別記録追加。ユーザー添付は走査ソースであり実dumpではない。EventCursorRest: 実some_成功値は末尾idx、otherもindexed元からidx保存、strict lent FitsとtyAtから元配列/list親の型を導出、実St.place .to はその同じ親を返す。CursorElemという別来歴の条件でのみ .to のrest を型検査へつなぐ候補、親loan pathのE/Live保存、compilerのcursor識別とmutabilityはまだ。Kind.made全置換しない。全11定理とscope2定理標準3以下、共同import成功。ユーザー独立測定の比較対象scopeを先に固めた。

01:43 EventScopeCall: direct callは検証済実machineNamed辺からscope所属、動的callはactual argsRun後のFact.vs.codesがscope内という実行可能whoScopeCheckと、who_safe_core（実whoEとCov）から実target所属を導出。ScopedCallCoreRuleはscope内の呼先だけの帰納仮定を要求し、event_call_scoped_coreで実Base.stepとJudge/共通assignへ接続。実code setの閉包確認をIに、cleanupのown destructor来歴はGの残件（cleanupScopeCheck/cleanup_scope追加）、実機scope閉包全体は未証明。6定理標準3以下・joint import成功。独立800本固定sample CI 2235d4b / run53167553078を開始、指定Lean/Rust/Judge/Mean・同一ソースからdumpを生成し、実チェック定義を証明ファイルからそのまま抽出して最小依存native runnerで all/reached/mark-only/bare potential を集計、sample/manifest/dump/logをartifact保存。ユーザーの647受理標本とは別の固定標本。旧総当たり残c1a。対象型新Mean再検証は旧全完了後に必須。

01:45 EventBareDef: event_def_bare_root_core はShared宛先の .bare tag [take root] を実Base.step/Judgeに全suffix接続。barePartShapeから入力enum/active型列/shares/viewsを導出、w.f.askedのsingletonとRootCacheShapeから実take成功結果のtag、strict Fitsから1欄、Carriedとbare_active_saidから完成値strict Fits/Said/full、ScalarReadyはShared型から、共通assign_checked_grow_coreとdone_core_live_deadへ。実parts rule、metadata、H/G/I条件とroot cacheを残し、active tag未証明の一般bareはまだ受理Shapeに混ぜない。標準3公理のみ、joint import成功。

01:47 EventEachCursor：chain.rsの普通のeach降下では値を読む場合だけptrの.p、場所渡しは最初からLent(t,places==2) と確認。型付きTS.eachの実cursor引数を再帰収集（TE.do_とclosure含む）し、非named・非param・非caughtのptrだけlent falseへ変更、その他と既存Lent/mutは不変。Kind.made一律変換でない。別loadEachCandidateで同じdumpから候補Mean.eventsTを生成し、現行Mean3コピー/Rustには未適用。each-cursor-scan.leanは同じdumpの旧/候補Judge受理差、markのみ除外した到達Shape通過数、双方受理のpaired比較、変更対象の新受理12seed実機bad/lost STOPを集計。Leanコンパイル/空入力走査成功。次は固定800dumpが得られたら数える。chain.start の .t は別の起点/自己step/書込・比較専用sentinelを区別する必要。変更を実測前に採用しない。

01:48: 独立800固定sample CI success（accepted 353、missing0）。全関数5/353、到達のみ266/353(75.4%)、arena.markのみbody契約311/353(88.1%)、既存全Promise名を除外しても同じ311。Judge runsコピー対比差0、functionScopeCheckの閉包/実machineNamed差0、eventScopeCheck差0。bare静的型条件25/25、全部activeと仮定した見込み336/353(95.2%)であり実証ではない。artifact 18412802580 のzip SHA照合済、正確なsample/dumpを取得、manifestとlog/結果JSONをpush。実prefix・bare singleton / Each候補を同じdumpでlocal再走中、group0..7を100例ずつ。f3d650a root bareイベントの条件付き全suffix補題を活かし、active tagを実測から導く。ユーザー647受理標本とは別。

01:49: ArenaMarkContract を既存 Library の exact arenaMarkSpec (pre=[outlives 0], out=mark 0) と実Base.stepのExternalStepContractに明示。名前の一致から同じPromiseのspecを取得する2定理を追加、G/HはI.Pre/Postにoutlives・mark条件を入れて実body契約を満たす必要がある。EventScopeCallと共同import再構築し標準3以下。800sampleのprefix/each実行をgroup0から開始、まだ完了群なし。

01:54 旧Meanの総当たり全189,720例完了（c1a 48,342 accepted23779、reject23595、no-tree968、受理bad/lost0、ok0=144。旧accept→新reject30は96seedでもbad未観測）。全体旧Mean暫定: 新Judge受理78,010／拒否106,501／木なし5,209、受理bad/lost0、ok0=1,752、旧受理→新拒否754（12seed bad420、96seed追加4、未観測330）、旧拒否→新受理0。own配列型の旧結果は安全性の根拠にせず差分対象CIで置換する。旧main5群＋rest完了後、指示通りowned-begin-targeted.ymlで6partitionの対象型検査を起動。
独立固定800sampleのEach候補CI成功: selected9/12 slots、旧新受理353一致、両方向差0、Shape（到達＋arena.markのみ契約）311→316、変更対象の受理5本×12seed、bad/lost0。実Meanはまだ変更せず、ユーザーが承認する範囲の候補比較として記録。ユーザー独立bare51箇所はaskedなし、root35非root16。全236箇所が直後lookの条件分岐、空側で再初期化前の使用0。nullable Fitsの案は採らず元Optionを先にtagしてSome側だけ取り出す。直接3921/間接234/型由来destructor182のscope脱出0、実owner由来はGに残す。

01:57: ユーザーの提案に従いnullable Fits不採用。EventNicheMatch は実typed if-then cast+nonzero形→MatchE（tag/open）の初期候補。EventNicheRewrite はより正確に実def bare+次look＋when肯定＋単一前任を検査し、元の型をniche/非owner非solo/Shapeで確認、空側到達CFGで再束縛前の使用がないことを構造的に検査。実tag p→Some側で同じpをcached open、.in_ tag 0 none、空側にはxの値を入れない。既存event indexを維持し再評価による別番地を読まない、該当しないbareはそのまま。niche_pair_checked, false no-use、niche_ref_true/branch等標準3のみ。本物のMeanはまだ変更しない。実例 c1_tab @81 drop function: old/new受理、機械ok12双方bad/lost0、bare1→0、mark除外Shape失敗1→0。固定800のbare含む例のみ新旧Judge/機械を比較するCI、両方向判定差・未変換bare・受理bad/lost停止、旧受理新拒否でbadなしなら96seed再検。先にこの結果を見てMean全コピー適用を判断する。ユーザー独立の51/236箇所、scope呼び先数は前段に記録済。

01:58: own配列型必須再比較CI run53169199204 rest group success。rest3500中対象773（旧受理210／新271、旧拒否563／新502）、旧拒否→新受理61全compiler受理、旧受理→新拒否0、新受理bad/lost0、旧受理bad/lost0、ok0=0。ユーザーの独立結果(773/61/0/0)と完全一致。未対象2727は旧結果を維持し、全群完了後merge。残5group進行中。niche固定標本CI run53169548502開始確認。

01:59: 800固定sampleのassign-prefix-scan 先頭500例(受理179)完了、中間集計を保存。def.prepare82262、call.cleared8397、open.numeric.serial2567、open.single2850、open.delayed2878、mark.parts267、swap.other11、swap.whole2、各bad=0（重複prefix段は別カウント）。全関数のbare50、root17、singletonAsked0。local session12910 group5..7進行中、消失時はartifactから復元しgroup5以降だけ。既存partial数を最終値としない。
