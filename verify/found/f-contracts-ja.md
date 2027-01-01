# F の残りの約束(2027-01-02)

`f_scoped_right` の前提は2つ:`FLocalContracts B pr` と、プログラムの入口。`FLocalContracts` の欄が使う述語を全部、示す人ごとに並べた。

- **入口**:`verify/lean/proof/Ku/FContracts.lean`。これ1つを import すれば、`f_scoped_right`、23の出来事の `…Site`、埋めるための補題が全部そろう。
- **抜けの検査**:`FContractsCheck.lean` が `FLocalContracts` の欄を機械でたどり、一覧に無い述語があるとビルドが止まる。一覧にあって使われない物でも止まる。
- 表に無い欄は2種類:どの出来事か・判定がそこで何を計算するかの等式(`hf`, `he`, `hj` など)と、そこまで判定に文句が無い事(`ok…`)。実行と `Judge.check` から来る。
- 「出す補題」は、結論がその述語の定理。構造体から欄を取り出すだけの物は除いた。補題にもそれぞれ前提がある。**空欄は、その形を結論にする定理がまだ無い物**。`EventInt*` は、整数だけの例の物。
- 「示す人」は目安。1つの構造体に2人分の欄が混ざる時は、意味の欄に書いた。

## G:呼び出し

呼んだ関数が呼ぶ側のメモリに何をするか、何が戻るか、片付けが何を動かすか、入口で何が正しいか。

| 述語 | 定義 | 意味 | 使う所 | 出す補題 |
|---|---|---|---|---|
| `entry` | EventFInduction | 呼び出しの始めから終わりまで正しい事(`Call` と、外から受け取った名前)。入口で1回だけ示す。中身はGが選ぶ | `ScopedBoundary`, `Steady` |  |
| `also` | EventFInduction | このプログラムのどの実行にも言える事で、別の証明で示す物(例:呼び出しは呼ぶ側の変数を変えない)。中身はGが選ぶ | `FLocalContracts`, `Steady` | `runs`(EventIntProg) |
| `Steady` | EventFInduction | `entry`・`bound`・`lit` が次の出来事へ行っても正しいまま。`bound` と `lit` はプログラムだけの検査なので、その2つはI | `FLocalContracts` | `steady`(EventIntProg) |
| `Quiet` | EventFInduction | 片付ける物が無い時の片付けは何もしない | `Steady` | `quiet`(EventIntProg) |
| `KeepsCall` | EventFInduction | 関数1つ分の呼び出しが、選んだ不変条件を守る(燃料の帰納の呼び出しの段) | `FLocalContracts` | `callStep`(EventIntProg) |
| `KeepsClean` | EventFInduction | 片付けが、選んだ不変条件を守る(燃料の帰納の片付けの段) | `FLocalContracts` | `cleanStep`(EventIntProg) |
| `ScopedCallCoreRule` | FCall | 呼んだ関数の実際の実行が、要約 `calls` の言う通りになる。`Grown`・`AtCore`・`Live`・`Called` を返す | `CallSite` |  |
| `CallFrameRule` | FCall | 呼び出しのあとも、呼ぶ側の変数が指す生きた物は生きている | `CallSite` | `call_frame_rule`(GCallFrame), `call_frame_args`(GCallFrame) |
| `Called` | FCall | 呼び出しのあとの状態と戻り値が、要約の言う通り(`ScopedCallCoreRule` の結論) | `CallSite` |  |
| `ApartEntry` | EventMineApart | `one`:正確な外の場所の実体は1つで、深さは2未満。`noin`:firm の場所は inner に無い。firm は深さも言う | `AssignAfterContracts` |  |
| `ArgsLiveRules` | FCall | 引数を左から1つずつ渡す間の条件。動かした引数は、もう渡した値から指されていない | `CallSite` |  |
| `CoreCleanRule` | EventPastControl | `e.gone` の片付けが、判定の `clean` の言う通りになる。中で呼ばれるのは使う人の `.own`。アリーナの分はH | 18個の Site | `clean_none`(EventIntSite) |
| `PendingCoreCleanRule` | FDef | 上と同じ。作りかけのノードを1つ持ったまま | `ExistingNodeDefSite`, `FreshNodeDefSite` |  |
| `PutCarryCleanCore` | FPut | 上と同じ。`put` で動かしている値を1つ持ったまま | 6個の Site |  |
| `DropCoreRule` | FDrop | 上と同じ。`drop` の1つの変数 | `DropSite` |  |
| `EmptyVarsRule` | FTag | 空の片付けは状態を変えない。機械の1歩から出る | `TagSite` | `empty_vars_step`(FTagMore) |
| `RetCoreCleanRule` | FRet | 上と同じ。返す値を持ったまま | `RetSite` |  |
| `RetCoreFrameRule` | FRet | `ret` のあと、呼ぶ側に約束した事(`MaskForm.Ret`)になる | `RetSite` |  |
| `SwapOldCodes` | EventSwapWas | swap で出て来る古い値の関数とクロージャが、判定の集めた物に入っている | `OtherSwapSite` |  |
| `SwapGatherReady` | EventPastSwapOther | swap で出て来る古い値のノードの参照は、アリーナを作り直したあとなら、新しくした場所から読んだ物だけ | `OtherSwapSite` | `swap_gather_before_reset`(EventPastSwapOther) |
| `Apart` | Writes | 別の名前で届く物を、この書き込みが壊さない。自分の変数なら `apart_mine` が `ApartEntry` から出す。外と、捕捉した変数は残り | `PendingFillSite`, `BaseExistingSlot`, `ExistingSlot`, `FillNestedCoreSide` | `apart_mine`(EventMineApart) |
| `Rely` | Put | 呼ぶ側に言った `stores` が、外の場所・大域変数・ノードに入れた物を覆う。`shown` は `ApartEntry.noin` と両立しないとGの側で分かり、firm の深さで直す予定 | `PendingFillSite`, `FillNestedCoreSide`, `PutArenaRootCoreSide`, `PutElemCoreSide`, `PutLastCoreSide`, `PutOrdinaryRootCoreSide`, `SwapOtherCoreSide` |  |
| `EntryPast` | EventPastContract | 入口で、作り直しより前の参照に使う物が無い | 間接 | `grow`(EventPastContract) |
| `Lone` | Gone | この変数の物を、ほかの誰も指していない | `GiveUpRule`, `HandMoveRule`, `MaskMoveRule`, `SwapGhostRule` | `int_lone`(EventIntSwap) |
| `There` | Cover | 値の参照の先が生きている。ノードに入れる値に要る | `FillNestedCoreSide`, `PutElemCoreSide`, `PutLastCoreSide`, `PutOrdinaryRootCoreSide`, `SwapOtherCoreSide` | `new_there`(EventNew), `text_there`(EventDefText), `filled_there`(FFill), `there`(EventLengthFrame), `pending_there_old`(FDef) ほか7 |
| `Firm` | Cover | 値の参照の先が、形の変わらない場所。ノードに入れる値に要る | `FillNestedCoreSide`, `PutElemCoreSide`, `PutLastCoreSide`, `PutOrdinaryRootCoreSide`, `SwapOtherCoreSide` | `firm_of_still`(Ways), `firm`(Put) |
| `Listed` | Moves | この書き込み先は、関数の要約に書いてある(または、ノードか生のメモリ) | `FillFree` |  |

## H:印とアリーナ

`Aside` と、書き込む物をアリーナにしたノードが無い事。

| 述語 | 定義 | 意味 | 使う所 | 出す補題 |
|---|---|---|---|---|
| `Aside` | Gets | 印(`MarksOk`)と、数の範囲。**数の方はI**。状態か事実が動くたびに1つ要る | 5個の Site | `aside_int`(EventPlain), `aside_newVar_of_cov`(EventAssignGrow), `aside`(EventIntSwap) |
| `HandMoveRule` | EventHandGeneral | 持ち主のある値を変数から動かす時の条件:ほかに指す物が無く、その変数の物をアリーナにしたノードが無く、動かしたあとも `Aside` | 9個の Site |  |
| `MaskMoveRule` | FFill | 上と同じ。作りかけのノードを1つ持ったまま | `PendingFillSite` |  |
| `NoArenaAt` | EventHand | この物をアリーナにしたノードが無い | `ChangeSite`, `PendingFillSite`, `BaseExistingSlot`, `ExistingSlot`, `GiveUpRule` |  |
| `NoLiveArenaAt` | EventArenaWrite | この物をアリーナにした、生きたノードが無い | `AssignAfterContracts`, `PutOrdinaryRootCoreSide` | `noLive`(EventAssignGrow), `resetArena_noLive`(EventArenaWrite) |
| `GiveUpRule` | FOpen | 分解や取り出しのあとに残りを捨てる変数:誰もそこを指さず、アリーナでもない。捨てたあとの印と数 | `OpenNamesReady`, `OpenTakenReady` |  |
| `FindReady` | EventThereReady | 場所の道に参照をたどる段が無いか、`Ku.G.Renewed`(アリーナを作り直したあと、引数の参照の先のノードが見つかるのは、そのあと書き直した場所だけ)。まだ作り直していなければ `Renewed` は自動で成り立つ。読む・書く出来事の全部が使う | 9個の Site | `less`(EventThereReady), `same`(EventThereReady), `before_reset`(EventThereReady) |
| `AssignDeadRule` | EventLiveAssign | 変数への代入の行き先と、前後の `Aside` | `ClosureDefSite`, `SwapOtherCoreSide`, `SwapWholeCoreSide` |  |
| `AssignMarksRule` | FDef | 上と同じ。印を別に決める形(`.mark` の `def_`) | `MarkDefSite` |  |
| `AssignAfterContracts` | EventAssignGrow | 上と同じ。引数を読んだり呼び出しをしたりしたあとの代入。`entry` はG | `CallSite`, `OrdinaryDefSite` | `assign_int`(EventIntSite) |
| `ExistingSlot` | EventLiveNew | すでにある変数への書き込み:結び付きがあり、死んでいるかもしれない方に入っておらず、アリーナでなく、`Apart` | `ExistingNodeDefSite`, `AssignDeadRule`, `AssignMarksRule`, `PutWholeSide`, `SwapWholeCoreSide` |  |
| `BaseExistingSlot` | EventLiveNew | 上と同じ。捕捉した変数で、物は生きている | `PutCaptureCoreSide` | `base`(EventLiveNew) |
| `SwapGhostRule` | FSwap | swap で古い値を取り出した直後の条件 | `WholeSwapSite` |  |
| `SwapCoreMarkRule` | FSwap | swap で印を付け替えたあとも不変条件が残る。印の無い物は示してある | `SwapOtherCoreSide` | `swap_core_mark_rule_plain`(FSwapMore) |
| `SwapRenameCoreRule` | FSwap | 上と同じ。変数を丸ごと入れ替える時 | `SwapWholeCoreSide` | `swapRename_core_plain`(FSwapMore) |
| `ArenaCoreResetRule` | EventPastArena | アリーナを作り直したあとも、事実と、運んでいる値について言う事が正しい | `PutArenaRootCoreSide` |  |

## I:事実の表と、プログラムだけの検査

どの出来事にどの事実があるか、どの辺を通るか、型と数。

| 述語 | 定義 | 意味 | 使う所 | 出す補題 |
|---|---|---|---|---|
| `MaskEdgeFacts` | EventMask | 次の出来事の事実が、今の出来事から出る事実より弱い。到達した辺ごと | `ExistingNodeDefSite`, `FreshNodeDefSite`, `PendingFillSite`, `SiteStep` | `facts`(EventIntSite) |
| `DeadEdges` | EventCore | 死んでいるかもしれない変数の一覧が、辺にそって増えるだけ | 7個の Site | `dead`(EventIntSite) |
| `CoreGuardRule` | EventPastControl | 数で分かれる辺で、選んだ側の条件が成り立つ | `BeginSite`, `SiteBind`, `SiteOn` | `guard`(EventIntSite) |
| `CoreSelectedRule` | EventPastControl | 実際に選ばれた辺に、判定が事実を出している | `BeginSite`, `SiteBind`, `SiteOn` | `selected_any_core`(EventPastControl), `selected`(EventIntSite) |
| `TagSelectedCoreRule` | FTag | 上と同じ。`tag` の、variant ごとの辺 | `TagSite` | `selected_tag_core`(FTagMore) |
| `ReadType` | EventRead | この場所の型と、そこまでの道。型の表と場所の検査から | 10個の Site |  |
| `WhoReady` | FCall | 呼ぶ相手の変数が full で、関数かクロージャの型 | `CallSite` |  |
| `ScalarReady` | EventSettled | 数の型の所に、初期化していない値を入れない | `CallSite`, `PutArenaRootCoreSide`, `PutCaptureCoreSide`, `PutOrdinaryRootCoreSide`, `PutWholeSide`, `SwapOtherCoreSide` | `swap_whole_old_ready_core`(FSwap), `scalar_ready_int`(FOpen), `make_ready_scalar`(FDef), `scalar_ready_ref`(EventSettled), `scalar_ready_from_def_source`(FDef) ほか3 |
| `ScalarDefSource` | FDef | 数を作る `def_` の元が数の型 | `OrdinaryDefSite` |  |
| `CheckNumbers` | FCheck | `check` の2つの数が同じ読みで成り立ち、検査を省いてよいのは中だと分かる時だけ | `CheckSite` |  |
| `UsedNumbers` | FRet | 返す変数を使ったあとも、数の範囲が成り立つ | `RetHandRule` |  |
| `SizeRules` | FSize | `size` を短くしない機械の条件と、数の型 | `SizeSite` |  |
| `EndLocal` | FEnds | 終わる名前の物は、大域変数でも物0でもない | `EndSite` |  |
| `EndRules` | FEnds | 終わる変数ごとの条件:ほかに指す物が無く、そのあとも `Aside`(Hの分) | `EndSite` |  |
| `PartsOk` | FDef | 部品を1つずつ進めた途中でも、判定に文句が無い | `MarkDefSite`, `OrdinaryDefSite` |  |
| `DeadCorePartsRules` | FDef | `def_` の部品を左から順に作る | `MarkDefSite`, `OrdinaryDefSite` |  |
| `DeadCorePartRule` | FDef | `def_` の部品1つ。貸す、数、関数、読む、動かすなど、形ごとに補題がある | `DeadCorePartsRules` | `dead_core_part_lend_rest_rule`(FAllMore), `dead_core_part_lend_rest_all_rule`(EventRestZero), `dead_core_part_lend_extra_rule`(EventPastDefExtra), `dead_core_part_lend_slice_rule`(FAllMore), `dead_core_part_take_plain_rule`(FDefMore) ほか16 |
| `okIdx` | Finds | 添字の型が整数 | `PutElemCoreSide` |  |
| `FillFree` | FFill | 埋める場所への書き込みで、別の事実が使えなくならない | `FillNestedCoreSide` | `mask_fill_free`(FFill), `node_fill_free`(FFill) |
| `NoVarOuts` | FBegin | 外の場所の事実に、自分の変数が出て来ない | `BeginSite` | `join_outs_noVar`(FBeginMore), `actOn_outs_noVar`(FBeginMore) |
| `DeepRule` | FLook | 深い look が見て回る所が、実際のメモリにある | `LookDeepSite` | `deep_rule_plain`(EventDeepPlain), `deep_rule_noview_core`(EventPastDeepNoView) |
| `OpenStartReady` | FOpen | `open` が見る最初の場所と、判定の場所が合う | `NamesOpenSite`, `TakenOpenSite` | `open_start_ready_cached_root_core`(FOpenMore), `open_start_ready_uncached_core`(FOpenMore) |
| `OpenPartRule` | FOpen | `open` の名前1つが貰う部品。そこにあり、型が合い、判定の言うとおりの物である。数、写し、借りる形の補題がある | 間接 | `open_part_num_rule`(FOpenMore), `open_part_copy_rule`(FOpenMore), `open_part_lend_rule`(FOpenMore) |
| `OpenTakenRule` | FOpenTaken | `open` で取り出される部品(または写す部品)。取り出す前に見つけた所で言う | 間接 | `open_taken_rule`(FOpenMore) |
| `TakePlace` | FOpenTaken | 取り出す部品は、その変数の中の決まった場所にある。写す時は持ち主の無い型 | `OpenTakenReady` |  |
| `TakenThere` | FOpenTaken | 取り出す値が、メモリのその場所にある | `OpenTakenReady` | `map`(FOpenTaken) |
| `OpenTakeRule` | FOpenTaken | 取り出す部品、写す部品、数の部品の、どれかの条件 | 間接 |  |
| `OpenTakenNum` | FOpenTaken | 取り出す部品と一緒に読む数。数か、中身の分からないバイトがそこにある | 間接 | `open_taken_num_rule`(FOpenMore) |
| `Lain` | FOpenTaken | 部品の場所に今ある値 | 間接 |  |
| `Comes` | FOpenTaken | 名前が受け取る値。中身の分からないバイトからは、どの数でも来る | 間接 |  |
| `there` | Theorems | 出来事の無い所へ行かない | `FLocalContracts` | `there`(EventIntProg) |
| `NumTy` | NumLink | 数の式の型 | `ChangeSite`, `CheckNumbers`, `SizeRules` |  |
| `NumPlaces` | EventNumCore | 数の式が読む場所 | `ChangeSite`, `CheckSite`, `SizeSite` | `imp`(EventNumCore) |
| `Free` | After | 書き込む場所を、この事実は指していない | `FillFree`, `FillNestedCoreSide` | `off_free`(FSwap), `free_leftOut`(After), `free_left`(After), `free_hits`(After), `free_nil`(After) ほか2 |
| `Off` | Gone | この変数を、この事実は指していない | `HandMoveRule`, `MaskMoveRule`, `OpenTakenReady`, `SwapGhostRule` | `priorOff_actual`(FDefMore) |

## 出来事ごとの束

上の物を、1つの出来事の形に合わせて束ねただけの構造体。欄の中身は上のどれか。

| 述語 | 定義 | 意味 | 使う所 | 出す補題 |
|---|---|---|---|---|
| `PutWholeSide` | FPut | 変数を丸ごと `put` | `MinePutSite` |  |
| `PutCaptureCoreSide` | FPut | 捕捉した変数を丸ごと `put` | `CapturePutSite` |  |
| `PutLastCoreSide` | FPut | 一覧の最後の要素へ `put` | `LastPutSite` |  |
| `PutOrdinaryRootCoreSide` | EventPastPutOrdinaryRootEvent | 参照の先、大域変数、物の一部へ `put` | `RootPutSite` |  |
| `PutElemCoreSide` | EventPastPutElemEvent | 配列の要素へ `put` | `ElemPutSite` |  |
| `PutArenaRootCoreSide` | EventPastPutArenaEvent | アリーナを、大域変数か参照の先へ `put` | `ArenaPutSite` |  |
| `FillNestedCoreSide` | FFill | 中の場所を `fill` | `NestedFillSite` |  |
| `OpenNamesReady` | FOpen | 名前がいくつでもある `open`:判定の順と機械の順が同じ事実になる事、名前の条件、分解する時に捨てる残り | `NamesOpenSite` |  |
| `OpenNamesRules` | FOpen | `open` の名前を、機械と同じ順に1つずつ見た時の条件。実際に着いたメモリだけについて言う | `OpenNamesReady` |  |
| `OpenTakenReady` | FOpenTaken | 部品をいくつか取り出す `open`:残りを先に捨てる順でも同じ事実になる事、部品と代入の条件 | `TakenOpenSite` |  |
| `OpenTakenParts` | FOpenTaken | 名前ごとの `OpenTakeRule`。どれも、まだ何も取り出していないメモリで言う | `OpenTakenReady` |  |
| `TakenGetsRules` | FOpenTaken | 名前ごとの代入の条件(`AssignAfterContracts` など)。残りを捨てたあとの順に言う。最後の名前のほかは、もう束縛してある | `OpenTakenReady` |  |
| `SwapOtherCoreSide` | FSwap | 中の場所と `swap` | `OtherSwapSite` |  |
| `SwapWholeCoreSide` | FSwap | 変数を丸ごと `swap` | `WholeSwapSite` |  |
| `RetHandRule` | FRet | 返す変数を動かす | `RetSite` |  |

## どの Site にも共通の部分

`EventFInduction.lean` の4つの構造にまとめてある。どの `…Site` もこの1つを広げた物で、自分の欄はその出来事だけの事を言う。

| 構造 | 言う事 | 示す人 |
|---|---|---|
| `SiteBase` | どの出来事か(`fn`, `e`, `hf`, `he`)、判定の側の片付けが同じ(`gone`)、判定の事実(`fact`) | 実行と判定の結果から出る |
| `SiteStep` | `SiteBase` と、作りかけのノードが前にも後にも無い(`pending`, `next`)、次の出来事の事実が弱い(`facts`) | I |
| `SiteOn` | `SiteStep` と、選ばれた辺の事(`dead`, `guard`, `selected`)。名前の指す先が変わらない出来事 | I |
| `SiteBind` | 同じ。名前の指す先が変わるかもしれない出来事なので、どの環境でも言う | I |

`SiteStep.at_` が今の事実を、`SiteStep.edge` が次の出来事への帰納法の仮定を出す。

## 直した前提

数の名前がいくつかある `open` の前の形(`ManyNumOpenSite`)は、覚えている場所がどんなメモリでも合う事を求めていて、名前が1つでもあれば満たせなかった。今の `OpenNamesRules` は、実際に着いたメモリだけについて言う。

`look`・`tag`・`change`・`check`・`size`・`swap`・`open` は前に `ThereCoreFor` を求めていた。「どの事実からでも読める」と言うので、参照をたどる道では誰も出せず、アリーナを使わないプログラムでも `*p` を読む所を埋められなかった。今は `FindReady` だけを求め、残りは `there_ready`・`num_ready` が示す。

参照をたどる道は、前は同じ関数でアリーナを作り直したあとには使えなかった(`old = false`)。今は `Ku.G.Renewed` があれば使える。G の呼び出しの側も同じ物を求めているので、H が示す物は増えない。

配列の要素への `put` は、添字の検査を省いていない事(`IdxReady`)を前提に求めていた。検査を省いた添字は判定が断る(R13)ので、いまは判定に文句が無い事から出る(`find_elem_ok`)。穴ではなかった。

## 形の穴:F にまだ定理が無い形

上の約束を全部示しても、`…Site` に入れられない形がある。コンパイラはこの形を出すので、そういうプログラムには `FLocalContracts` を渡せない。G・H・I の仕事ではなく、**F の残り**(2 は H と一緒に G の側で受け持つ)。どの形にも入らない出来事は `EventForms.lean` の `formGaps` で数えられる。数は `f-forms-ja.md`。

1. **`open` の残り**。名前がいくつでも、写しでも、借りる形でも、分解でも、部品の取り出しでも `OpenSite` に入る(`FOpen.lean`)。無いのは、
   - 部品を取り出す名前と、貸す名前が一緒にある形。標本には無い

   持ち主の無い型の分解(`apart = true`)は、前は穴だった。判定は変数を「空」とし、機械は値を残していた。いまは判定も、空にするのを持ち主のある型だけにする(`took || apart && owned`)。生成した 113,221 本で、直す前と後の判定と、機械を比べた。新しく受理に変わったのは 1,820 本で、どれも最後まで走り、壊れた物も、値の変わった物も無い
2. **アリーナの型の変数を丸ごと書く・入れ替える**:`MinePutSite`, `CapturePutSite` と `swap` の2つは `arena = false`、`anew = false`。大域変数と参照の先への `put` だけは `ArenaPutSite` がある。
3. **生のポインタの変数**は、貸して持つ所まで入る(`EventDefPtr.lean`)。値の形 `Fits.raw` は、先に何があるかを何も言わない。そこにある物の型も、書いてよいかも言わない。先をたどる関数(`unsafe`)は証明の範囲の外。コンパイラが自分で足す `def_` で `*T` へ貸す形と、要素・切り出しの見方で貸す形は、標本を数えて要ると分かれば足す。

`OrdinaryDefSite.shape` は前に `Shape.make` を求めていた。配列やリストを回る時にコンパイラが作る見方(`.some_`・`.other`・`.rest`)はそこで断られるので、その `def_` は Site に入れなかった。いまは I の検査 `scopedShapeCheck` と同じ `makeShapeExtended` を求める。数える道具もこの検査を見る(`shapeGaps`)。

`FPutSite.lean` で、示してあったのに最後の定理につながっていなかった `put` の3つの形(参照の先や大域変数を丸ごと、配列の要素、アリーナ)をつないだ。

