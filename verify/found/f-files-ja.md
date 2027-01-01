# F の並び(2027-01-02)

`f_scoped_right` の証明項から使われている名前を Lean で集め、出来事ごとにファイルをまとめた。定理の文と定義は変えていない(並べ直す前と後で、型と定義の式を機械で照合した)。

## 入口

- `FContracts.lean`:G・H・I を始める時に import する1つ。残りの約束の一覧(`f-contracts-ja.md`)。`FContractsCheck.lean` が一覧の抜けを調べる。
- `EventFInductionAll.lean`:`FLocalContracts` と `f_scoped_right`。ビルドの根。
- `EventFInduction.lean`:`ScopedBoundary`, `Steady`, `inv`, `EventSites`, `site_name_event`。
- `EventWitness.lean`:仮定なしの4つの例。

## 出来事

それぞれに、機械の1歩、判定の同じ部分、`…Site`(足りない前提を並べた構造体)、`…_name_event` がある。

| 出来事 | ファイル | 行 |
|---|---|---|
| `def_` | `FDef.lean` | 2684 |
| `put` | `FPutSite.lean`(つなぐ所), `FPut.lean` | 1867 |
| `swap` | `FSwap.lean` | 1626 |
| `fill` | `FFill.lean` | 1238 |
| `look` | `FLook.lean` | 408 |
| `aim` | `FAim.lean` | 298 |
| `tag` | `FTag.lean` | 346 |
| `change` | `FChange.lean` | 852 |
| `check` | `FCheck.lean` | 275 |
| `size` | `FSize.lean` | 631 |
| `open_` | `FOpen.lean` | 1642 |
| `call` | `FCall.lean` | 581 |
| `drop` | `FDrop.lean` | 98 |
| `end_ / turn / fail` | `FEnds.lean` | 573 |
| `ret` | `FRet.lean` | 267 |
| `begin_` | `FBegin.lean` | 550 |
| `join / either / head / out / point` | `FControl.lean` | 330 |

## まだ最後の定理が使わない物

G・H・I が `…Site` の前提を埋める時に使う。

- `FAllMore.lean`:`def_` の部品が貸す形(`dead_core_part_lend_*`, `dead_core_part_some_checked` など)と、覚えている variant の `open_`
- `FDefMore.lean`:`def_` のほかの部品(`part_num_core`, `dead_core_part_take_*`, `dead_core_part_fn_rule`)、作る前の検査、型の検査の拡張
- `FOpenMore.lean`:`open_` の前の読み(`open_start_ready_*`, `actual_variant_*`)
- `FPutMore.lean`:最後の要素への `put` の読み替え
- `FBeginMore.lean`:大域変数の最初の値、ゼロの値、`intoOut_noVar`
- `FCallMore.lean`:`dynamic_call_scope`, `direct_call_scope_check`
- `FSmall.lean`:`St.small` は変わらない(`run_small`)
- `FChangeMore.lean`:一覧の長さ(`tri_lend_more`)
- `FSmallMore.lean`:すでにある変数への代入(`existing_set_at_live`)
- `FSwapMore.lean`:印のない swap
- `FTagMore.lean`:`selected_tag_core`
- `FAimMore.lean`:`tri_aim`
- `FEndsMore.lean`:`EndRules.names`

2つ以上の出来事が使う物は、前と同じ `Event*.lean` の名前のまま。外側の書き込み、番兵、配列の要素、アリーナの `put`(`EventPastPut*`)も前のまま。この3つは並べ直しのあとで `FPutSite.lean` から最後の定理につないだ。

## 古いファイルはどこへ行ったか

名前が変わったファイルだけ。`消` は、中の名前を誰も使っていなかった物。中身は 25aa5f5 にある。

| 前 | 今 |
|---|---|
| `EventAim` | `FAim`, `FAimMore` |
| `EventAllocatePending` | `FDef`, `EventAllocatePending` |
| `EventArgs` | `FCall` |
| `EventArgsLive` | `FCall` |
| `EventAssignSites` | `FDef`, `FOpen` |
| `EventBareMake` | `EventBareMake`, `FDefMore` |
| `EventBegin` | `FBegin`, `EventBegin` |
| `EventCLink` | `EventCLink`, `FDefMore` |
| `EventCall` | `FCall` |
| `EventCallBody` | `FCall` |
| `EventCallHead` | `FCall` |
| `EventCallLive` | 消 |
| `EventCarry` | 消 |
| `EventChange` | 消 |
| `EventChangeMoreLive` | `FChange` |
| `EventCheck` | `FCheck` |
| `EventCountFit` | `FChange` |
| `EventCountShape` | `EventCountShape`, `FSize`, `FChange` |
| `EventDeep` | `FLook`, `EventDeep` |
| `EventDefBuild` | `FDef` |
| `EventDefForm` | 消 |
| `EventDefJudge` | `FDef` |
| `EventDefLiteralExact` | `FDef` |
| `EventDefLiteralMore` | 消 |
| `EventDefMake` | `FDef`, `EventDefMake` |
| `EventDefMeta` | `FDef`, `FDefMore` |
| `EventDefMetaReady` | `FDef`, `EventDefMetaReady`, `FDefMore` |
| `EventDefNum` | `FDef`, `FDefMore` |
| `EventDefNumEvent` | 消 |
| `EventDefNumMore` | 消 |
| `EventDefOrdinary` | `FDef` |
| `EventDefOrdinaryMore` | 消 |
| `EventDefParts` | `FDef`, `FDefMore` |
| `EventDefPartsDead` | `FDef`, `FDefMore` |
| `EventDefScalarMore` | 消 |
| `EventDefSetLive` | `EventDefSetLive`, `FSmallMore` |
| `EventDefTailGeneral` | `FDef` |
| `EventDefTake` | `FDefMore`, `EventDefTake` |
| `EventDefText` | `EventDefText`, `FDefMore` |
| `EventDrop` | `FDrop` |
| `EventEither` | `FControl` |
| `EventEnd` | `FEnds` |
| `EventEndFrame` | `EventEndFrame`, `FEnds` |
| `EventEnds` | `EventEnds`, `FEnds`, `FEndsMore` |
| `EventEndsMoreLive` | `FEnds` |
| `EventFInduction` | `EventFInduction`, `FControl`, `FEnds`, `FDrop`, `FRet`, `FBegin`, `FCall` |
| `EventFInductionChecks` | `FCheck`, `FSize`, `FChange`, `FTag` |
| `EventFInductionDef` | `FDef` |
| `EventFInductionFill` | `FFill` |
| `EventFInductionOpen` | `FOpen` |
| `EventFInductionRead` | `FAim`, `FLook` |
| `EventFInductionWrite` | `FPut`, `FSwap` |
| `EventFailCase` | `FEnds` |
| `EventFill` | `FFill` |
| `EventFillCompleteNode` | `FFill` |
| `EventFillCov` | `EventFillCov`, `FFill` |
| `EventFillGeneral` | 消 |
| `EventFillNestedEvent` | `FFill` |
| `EventFillNestedLive` | `FFill` |
| `EventFillNodeCov` | `FFill` |
| `EventFillRootDead` | 消 |
| `EventFillRootEventDead` | 消 |
| `EventFillStep` | `EventFillStep`, `FFill` |
| `EventFlagEdges` | 消 |
| `EventGetMask` | `FDef` |
| `EventHead` | `FControl` |
| `EventJoin` | `FControl`, `EventJoin` |
| `EventLengthFrame` | `EventLengthFrame`, `FSize` |
| `EventLiveAssign` | `EventLiveAssign`, `FSmallMore` |
| `EventLiveBegin` | `FBegin` |
| `EventLiveCallLink` | `FCall` |
| `EventLiveChange` | `FChange` |
| `EventLiveEnd` | `FEndsMore`, `EventLiveEnd` |
| `EventLiveFill` | `FFill` |
| `EventLiveFillComplete` | 消 |
| `EventLiveFillGeneral` | 消 |
| `EventLiveState` | `EventLiveState`, `FDef` |
| `EventLiveTag` | `FTag` |
| `EventMakeShapeReady` | `FDef`, `FDefMore` |
| `EventMask` | `EventMask`, `FFill`, `FDef` |
| `EventMaskOtherSet` | 消 |
| `EventMaskedHand` | `FFill` |
| `EventMaskedHandDead` | 消 |
| `EventMaskedMove` | `FFill`, `EventMaskedMove` |
| `EventMore` | `EventMore`, `FChange` |
| `EventMoreJudge` | `EventMoreJudge`, `FChange` |
| `EventMorePlace` | `EventMorePlace`, `FChange`, `FChangeMore`, `FPut`, `FPutMore` |
| `EventMoreStore` | `FPut`, `FPutMore`, `EventMoreStore` |
| `EventNew` | `EventNew`, `FBegin` |
| `EventNewComplete` | `FDef`, `EventNewComplete` |
| `EventNewExistingDead` | 消 |
| `EventNewFreshDead` | 消 |
| `EventNewPart` | `FDef` |
| `EventNicheOpen` | `FOpen`, `EventNicheOpen` |
| `EventNicheOpenEvent` | `FOpen` |
| `EventNumCore` | `EventNumCore`, `FSwap` |
| `EventOpen` | `FOpen` |
| `EventOpenBind` | `FOpen` |
| `EventOpenCacheShape` | `EventOpenCacheShape`, `FTagMore` |
| `EventOpenCached` | `FOpen`, `EventOpenCached`, `FOpenMore` |
| `EventOpenCommute` | `FOpen`, `FOpenMore` |
| `EventOpenJudge` | `FOpen` |
| `EventOpenNum` | `FOpen` |
| `EventOpenNums` | `FOpen` |
| `EventOpenParts` | `FOpen`, `FOpenMore` |
| `EventOpenReadFact` | `EventOpenReadFact`, `FOpen`, `FOpenMore` |
| `EventOpenReadOk` | `FOpen`, `FOpenMore` |
| `EventOpenReadReady` | `FOpen` |
| `EventOpenSchedule` | `FOpen` |
| `EventOpenScheduleActual` | `FOpen` |
| `EventOpenSerialReady` | `FOpen` |
| `EventOpenSingle` | `FOpen` |
| `EventOpenSingleLive` | `FOpen` |
| `EventOut` | `FControl` |
| `EventOutOff` | `FBegin`, `FBeginMore`, `EventOutOff` |
| `EventPastAim` | `FAim` |
| `EventPastAroundOther` | `EventPastAroundOther`, `FAllMore` |
| `EventPastAroundRest` | `EventPastAroundRest`, `FAllMore` |
| `EventPastBegin` | `FBegin` |
| `EventPastCall` | `FCall` |
| `EventPastChange` | `EventPastChange`, `FChange` |
| `EventPastCheck` | `FCheck` |
| `EventPastControl` | `EventPastControl`, `FControl` |
| `EventPastDef` | `FDefMore`, `FDef`, `FAllMore`, `EventPastDef` |
| `EventPastDefClosure` | `FDef` |
| `EventPastDefClosureEvent` | `FDef` |
| `EventPastDefEntry` | 消 |
| `EventPastDefExact` | 消 |
| `EventPastDefLend` | `EventPastDefLend`, `FChangeMore`, `FAllMore` |
| `EventPastDefLendSlice` | `EventPastDefLendSlice`, `FAllMore` |
| `EventPastDefLendSome` | `EventPastDefLendSome`, `FAllMore` |
| `EventPastDefMark` | `FDef` |
| `EventPastDefMeta` | 消 |
| `EventPastDefScalar` | 消 |
| `EventPastDefTakeMeta` | `EventPastDefTakeMeta`, `FDefMore` |
| `EventPastDefTakePlain` | `FDefMore` |
| `EventPastDrop` | `FDrop` |
| `EventPastEnds` | `FEnds` |
| `EventPastFillNested` | `EventPastFillNested`, `FFill` |
| `EventPastFillRoot` | `FFill` |
| `EventPastFillSwap` | `FFill`, `FSwap` |
| `EventPastHead` | `FControl` |
| `EventPastLook` | `EventPastLook`, `FLook` |
| `EventPastMask` | `EventPastMask`, `FDef` |
| `EventPastMaskedHand` | `FFill` |
| `EventPastNew` | `FDef` |
| `EventPastOpen` | `FOpen`, `FOpenMore` |
| `EventPastOpenCached` | `FOpenMore`, `EventPastOpenCached`, `FAllMore` |
| `EventPastOpenMany` | `FOpen` |
| `EventPastOpenManyEvent` | `FOpen` |
| `EventPastOut` | `FControl` |
| `EventPastPoint` | `FControl` |
| `EventPastPutLast` | `FPut`, `EventPastPutLast` |
| `EventPastPutLastAfter` | `FPut` |
| `EventPastPutLastEvent` | `FPut` |
| `EventPastPutLastFind` | `FPut` |
| `EventPastPutOrdinary` | `FPut` |
| `EventPastPutOrdinaryEvent` | `FPut` |
| `EventPastPutWhole` | `FPut` |
| `EventPastPutWholeEvent` | `FPut` |
| `EventPastRet` | `FRet` |
| `EventPastSetMarks` | `FDef` |
| `EventPastSize` | `FSize` |
| `EventPastSizeMore` | `FSize` |
| `EventPastSwapGhost` | `FSwap` |
| `EventPastSwapOther` | `FSwap`, `EventPastSwapOther`, `FSwapMore` |
| `EventPastSwapWhole` | `FSwap`, `FSwapMore` |
| `EventPastSwapWholeEvent` | `FSwap` |
| `EventPastTag` | `FTag`, `FTagMore`, `EventPastTag` |
| `EventPastWrites` | `EventPastWrites`, `FSwap` |
| `EventPendingNode` | `FDef` |
| `EventPendingPlace` | `FFill` |
| `EventPoint` | `FControl` |
| `EventPriorSound` | `FDefMore`, `EventPriorSound` |
| `EventPut` | `EventPut`, `FPut` |
| `EventPutAfterClean` | `FPut` |
| `EventPutArenaSuffix` | 消 |
| `EventPutCaptureRest` | `FPut` |
| `EventPutCapturedLive` | 消 |
| `EventPutCapturedLocal` | 消 |
| `EventPutCapturedSet` | 消 |
| `EventPutElemAfterClean` | 消 |
| `EventPutElemFind` | `FPutMore` |
| `EventPutElemJudge` | `EventPutElemJudge`, `FPutMore` |
| `EventPutElemLive` | 消 |
| `EventPutJudge` | `FPut`, `EventPutJudge` |
| `EventPutLast` | `FPut`, `FPutMore` |
| `EventPutLastLive` | `FPutMore`, `FPut` |
| `EventPutMoreNone` | `EventPutMoreNone`, `FPut` |
| `EventPutOrdinary` | `FPut` |
| `EventPutOrdinaryLive` | `FPut` |
| `EventPutPlace` | `FPut` |
| `EventPutRelations` | `FPut`, `EventPutRelations` |
| `EventPutSuffix` | 消 |
| `EventPutTyped` | `FPut` |
| `EventPutWholeAfter` | `FPut` |
| `EventPutWholeJudge` | `FPut` |
| `EventPutWholeLive` | `FPut` |
| `EventPutWholeLocal` | `FPut` |
| `EventPutWholeMore` | 消 |
| `EventPutWholeRest` | `FPut` |
| `EventRead` | `EventRead`, `FLook` |
| `EventRebind` | `FBegin`, `EventRebind` |
| `EventRestFallback` | `EventRestFallback`, `FAllMore` |
| `EventRestReady` | `EventRestReady`, `FAllMore` |
| `EventRet` | `FRet` |
| `EventReturn` | `FRet` |
| `EventScalarDefReady` | `FDef` |
| `EventScopeCall` | `FCall`, `FCallMore`, `EventScopeCall` |
| `EventSettled` | `EventSettled`, `FOpen`, `FDef` |
| `EventShapeIterator` | `EventShapeIterator`, `FAllMore` |
| `EventShapeMakeExtended` | `EventShapeMakeExtended`, `FDefMore` |
| `EventSize` | `FSize` |
| `EventSizeFull` | `FSize` |
| `EventSmall` | `FSmall`, `EventSmall`, `FSize` |
| `EventStoreStable` | `FPut` |
| `EventSwap` | `EventSwap`, `FSwap` |
| `EventSwapAfterRead` | `FSwap` |
| `EventSwapBind` | `FSwap` |
| `EventSwapGhost` | `FSwap` |
| `EventSwapGhostLive` | `FSwap` |
| `EventSwapHeld` | `FSwap` |
| `EventSwapJudge` | `FSwap` |
| `EventSwapMarks` | `FSwap`, `FSwapMore` |
| `EventSwapNested` | `FSwap` |
| `EventSwapOtherLive` | `FSwap` |
| `EventSwapRead` | 消 |
| `EventSwapRoot` | 消 |
| `EventSwapStages` | `FSwap` |
| `EventSwapTail` | `FSwap` |
| `EventSwapTailLink` | `FSwap` |
| `EventSwapTake` | `FSwap` |
| `EventSwapWas` | `EventSwapWas`, `FSwap` |
| `EventSwapWholeAfterRead` | 消 |
| `EventSwapWholeBind` | `FSwap` |
| `EventSwapWholeGhost` | `FSwap` |
| `EventSwapWholeLive` | `FSwap` |
| `EventSwapWholeReady` | `FSwap` |
| `EventSwapWholeSet` | `FSwap` |
| `EventSwapWholeTail` | `FSwap` |
| `EventSwapWrites` | `FSwap` |
| `EventTag` | `FTag` |
| `EventTurnCase` | `FEnds` |
| `EventTypeKeep` | `EventTypeKeep`, `FFill` |
| `EventUnmask` | `FFill` |
| `EventWho` | `FCall` |
| `EventWriteCarry` | `FSwap`, `FAllMore` |
| `EventZeroFit` | `FBegin`, `FBeginMore` |

## 外した名前

500個。`At` / `AtMore`(記録されない条件を含む前の境界)で書いた物、その上だけの補題、`…_core` に置き換わった1つ前の事象の定理。取り出す時は `git show 25aa5f5:verify/lean/proof/Ku/<ファイル>`。

- `EventAim`:aim_prefix, aim_prefix_at, event_aim, event_aim
- `EventAllocatePending`:OldRefBounds, oldRefBounds_of_mem, pending_alloc_at, pending_alloc_cov, pending_alloc_typ
- `EventAppendPlain`:append_plain_typ
- `EventArenaWrite`:Live.resetArena
- `EventArgs`:ArgEvidence, ArgEvidence.agree, ArgEvidence.frame, ArgEvidence.full, ArgEvidence.move, ArgEvidence.tab, ArgEvidence.typ, ArgsRules, args_cov, hand_payload
- `EventArgsLive`:args_live_more
- `EventAssignSites`:event_call_checked_core
- `EventBindAssoc`:got_bind_assoc
- `EventBranches`:selected_when_empty
- `EventCall`:who_direct
- `EventCallBody`:CallRule, CallRule, event_call, event_call
- `EventCallLive`:CallLiveRule, event_call_live
- `EventCarry`:CarryCleanRule, done_cov_from, plain_clean
- `EventChange`:change_any_bounds, change_machine
- `EventChangeMoreLive`:change_event_more_live
- `EventCheck`:check_reads, event_check, event_check
- `EventCore`:At.has, BaseCleanRule, BaseEdgeRule, EdgeFacts, Form.basePost, Form.basePre, Form.localPost, Form.localPre, Form.post, Form.pre, LocalCleanRule, SelectedAtRule.live, base_edge_of, done_cov, done_cov, edge_of, goes_first, local_edge_of, selected_any, selected_any_at
- `EventDeep`:deepLook_read, deepLook_read_at, event_look_deep, event_look_deep, tri_aheadAll_recorded, tri_ahead_recorded
- `EventDef`:def_literal_machine, def_literal_parts, def_machine
- `EventDefForm`:counts_int_fact, defAfter, defAfter_fact, def_assign_at, def_literal_after, event_def_literal, litFlagJ, litFlags, lit_flags_at, lit_flags_fact, literal_said
- `EventDefLend`:part_lend_one_live
- `EventDefLendSlice`:dead_part_lend_slice_rule, lend_slice_machine_safe, part_lend_slice_live
- `EventDefLiteralMore`:event_def_literal_more_live
- `EventDefNum`:part_num_live
- `EventDefNumEvent`:defPart_num_eval, defPrepare_num, def_num_machine, event_def_num_more_live, num_literal_actual
- `EventDefNumMore`:part_num_more_live
- `EventDefOrdinary`:event_def_aggregate_live
- `EventDefOrdinaryMore`:event_def_ordinary_more_none_live
- `EventDefParts`:PartRule, PartsRules, def_parts_live, part_fn_rule, part_literal_rule
- `EventDefPartsDead`:DeadPartRule, DeadPartsRules, dead_part_fn_rule, dead_part_lend_one_rule, dead_part_num_rule, dead_part_take_copy_rule, dead_part_take_move_rule, def_parts_dead
- `EventDefScalarMore`:assign_dead_scalar_more, gets_more_keep
- `EventDefSetLive`:AssignLiveRule, AssignLiveRule.dest, AssignLiveRule.existingAside, AssignLiveRule.mine, AssignLiveRule.newAside, AssignLiveRule.oldAside, assign_live, done_live, event_def_literal_live
- `EventDefTailGeneral`:defFlags_at_more, defTail_at_more_general
- `EventDefTake`:part_take_copy_live, part_take_move_live
- `EventDefTakePlain`:dead_part_take_plain_rule, part_take_plain_live
- `EventDefText`:dead_part_text_rule, text_part_live
- `EventDrop`:DropRule, event_drop, event_drop
- `EventEither`:event_either, event_either
- `EventEndFrame`:ends_at, ends_lies'_back, ends_typ, event_end
- `EventEndsMoreLive`:event_ends_more_live
- `EventFailCase`:event_fail, event_fail
- `EventFillCompleteNode`:fill_node_unmask
- `EventFillGeneral`:HandStateRule, event_fill_general_nested
- `EventFillNestedEvent`:FillNestedSide, FillNestedSide.apart, FillNestedSide.aside, FillNestedSide.free, FillNestedSide.freeV, FillNestedSide.more, FillNestedSide.nested, FillNestedSide.node, FillNestedSide.outSafe, FillNestedSide.rely, FillNestedSide.rootFull, event_fill_nested_live
- `EventFillNestedLive`:fill_nested_place_live, fill_nested_write_live
- `EventFillRootDead`:fill_root_live_dead
- `EventFillRootEventDead`:event_fill_node_live_dead, normal_done_live_any_dead
- `EventFillStep`:event_fill_plain, fillFact, fill_place_write
- `EventFlagEdges`:FlagTyped, PickNumber, at_nums, flagFact, flagPass, flag_fact_at, flag_pass_full, flag_typed_of, flags_have_full, flags_never_false, getD_promote, goes_when, haveFlags, mustFlags, must_lookup, neverFlags, pick_number_any, pick_number_eval, pick_zero_pass, promote, promote_all, promote_at, selected_when, selected_when_of_types, var_not_none, whenFact
- `EventGetMask`:set_existing_pending_cov
- `EventGrowAt`:new_part_grown_at
- `EventHand`:hand_move_cov, hand_move_prefix, hand_safe
- `EventHandPlain`:hand_plain_cov, hand_plain_exact, hand_plain_judge
- `EventHead`:event_head, event_head
- `EventInLocCore`:tri_inLoc_core, tri_inLoc_tells
- `EventJoin`:event_join, event_join, join_any_of_IH
- `EventLengthFrame`:LenFrame.typ, root_len_fit
- `EventLiveAssign`:Live.arena_back
- `EventLiveBegin`:event_begin_live
- `EventLiveChange`:count_write_fit
- `EventLiveControl`:event_join_live
- `EventLiveEnd`:event_end_live
- `EventLiveFill`:fill_root_live, handle_type, normal_done_live_any
- `EventLiveFillComplete`:event_fill_node_copy_live, event_fill_node_plain_live
- `EventLiveFillGeneral`:event_fill_node_live
- `EventLiveNew`:event_new_existing_live, event_new_fresh_live, pending_done_live_any
- `EventLiveState`:CapturedOutTypes, LiveBase.assignment_disjoint, LiveBase.node_disjoint
- `EventLiveTag`:TagLiveClean, event_tag_live, tag_select_live
- `EventMask`:BaseLiveMaskedAt, BaseMaskEdgeRule, BasePendingCleanRule, LiveMaskedAt, LocalMaskEdgeRule, MaskEdgeRule, MaskForm.basePost, MaskForm.basePre, MaskForm.localPost, MaskForm.localPre, MaskForm.post, MaskForm.pre, MaskedAt, PendingAt, PendingAt.at_, PendingAt.full, PendingAt.pending, PendingCleanRule, base_masked_edge_of, local_masked_edge_of, mask_at, mask_cov, mask_val, masked_edge_of, masked_has, unmask_at
- `EventMaskOtherSet`:AssignOtherRule, AssignOtherRule.dest, AssignOtherRule.existingAside, AssignOtherRule.mine, AssignOtherRule.newAside, AssignOtherRule.oldAside, assign_other_live, existing_set_other_live, fresh_set_other_live, mask_acted, mask_got1_other, mask_got2_other
- `EventMaskedHand`:masked_hand_copy_exact, masked_hand_meta_cov, masked_hand_plain_exact
- `EventMaskedHandDead`:masked_hand_live_dead
- `EventMaskedMove`:masked_hand_live, masked_hand_move
- `EventMore`:AtMore.has, AtMore.same
- `EventMoreControl`:Form.morePost, Form.morePre, MoreCleanRule.of_none, more_edge_of
- `EventMoreFrame`:More.new_scalar, More.scalar_list_distinct, More.scalar_root_distinct, More.write_scalar, scalar_ref_not_fit, scalar_tyAt_not_list
- `EventMoreStore`:more_of_put_last
- `EventNew`:event_begin_fresh, new_begin_cov, rebound_tells_not
- `EventNewComplete`:event_new_existing, event_new_fresh, pending_asked_bound, pending_boundary
- `EventNewExistingDead`:event_new_existing_live_dead
- `EventNewFreshDead`:event_new_fresh_live_dead, pending_done_live_any_dead
- `EventNewPart`:LocalPendingCleanRule, PendingAt.same, new_part_at, new_tail_pending, pending_done_any
- `EventNumCore`:tri_num_core_no_to
- `EventOpen`:open_known
- `EventOpenCached`:cached_root_object, cached_single_tag, cached_variant_preconditions, event_open_cached_variant_num_live, open_known_root_step, open_known_root_variant, open_start_ready_cached_root, tri_find_cached_root_step
- `EventOpenHead`:open_prefix_uncached
- `EventOpenNum`:open_named_num
- `EventOpenSingleLive`:event_open_single_num_live, open_start_more_live, open_start_ready_uncached
- `EventOut`:event_out, event_out
- `EventPastCall`:event_call_core
- `EventPastCheck`:event_check_core_no_to
- `EventPastControl`:Form.corePost, Form.corePre, core_edge_of
- `EventPastDef`:event_def_ordinary_core
- `EventPastDefEntry`:event_def_ordinary_entry_core
- `EventPastDefExact`:event_def_ordinary_exact_core
- `EventPastDefLiteral`:event_def_literal_core, lit_flags_core
- `EventPastDefMeta`:event_def_ordinary_metadata_core, event_def_ordinary_shape_core
- `EventPastDefScalar`:event_def_ordinary_scalar_core
- `EventPastLook`:event_look_deep_core_no_to, look_shallow_core_no_to
- `EventPastMask`:MaskForm.corePost, MaskForm.corePre, masked_core_edge_of
- `EventPastTag`:event_tag_core_bound, event_tag_core_no_to, tag_select_core_bound
- `EventPendingNode`:part_new_machine, pendingRef, pending_fill_exists, pending_firm, pending_not_said, pending_not_there, pending_not_val, pending_read
- `EventPoint`:event_point, event_point
- `EventPut`:put_write_cov
- `EventPutAfterClean`:put_last_after_clean
- `EventPutArenaSuffix`:ArenaResetRule, put_root_suffix_dead
- `EventPutCapturedLive`:PutCaptureSide, PutCaptureSide.aside, PutCaptureSide.dest, PutCaptureSide.literal, PutCaptureSide.mine, PutCaptureSide.numbers, PutCaptureSide.outSafe, PutCaptureSide.ready, PutCaptureSide.storeAside, PutCaptureSide.world, capture_kept, put_whole_capture_event_live
- `EventPutCapturedLocal`:captured_put_after_clean
- `EventPutCapturedSet`:existing_capture_set_more
- `EventPutElemAfterClean`:elem_put_after_clean
- `EventPutElemFind`:put_elem_find, put_zero_elem
- `EventPutElemLive`:PutElemSide, PutElemSide.apart, PutElemSide.aside, PutElemSide.elemTy, PutElemSide.idxTy, PutElemSide.node, PutElemSide.outSafe, PutElemSide.ready, PutElemSide.rely, PutElemSide.rootFull, PutElemSide.ty, put_elem_event_live
- `EventPutLast`:put_last_find
- `EventPutLastLive`:PutLastSide, PutLastSide.apart, PutLastSide.aside, PutLastSide.node, PutLastSide.outSafe, PutLastSide.rely, PutLastSide.rootFull, PutLastSide.ty, put_last_event_live
- `EventPutOrdinary`:ordinary_put_after_clean
- `EventPutOrdinaryLive`:PutOrdinarySide, PutOrdinarySide.apart, PutOrdinarySide.aside, PutOrdinarySide.nested, PutOrdinarySide.node, PutOrdinarySide.outSafe, PutOrdinarySide.rely, PutOrdinarySide.rootFull, PutOrdinarySide.ty, put_ordinary_event_live
- `EventPutSuffix`:put_last_suffix
- `EventPutWholeFacts`:says_at
- `EventPutWholeLive`:PutCarryCleanMore, put_whole_mine_event_live
- `EventPutWholeLocal`:whole_put_after_clean
- `EventPutWholeMore`:whole_put_after_clean_more
- `EventRead`:look_prefix, look_prefix_at, look_shallow, look_shallow
- `EventRebind`:event_begin
- `EventRet`:ret_none_machine
- `EventReturn`:RetCleanRule, RetHandRule.full, RetPostRule, event_ret, event_ret, ret_hand_at, ret_hand_prefix
- `EventSet`:SetDestination, SetDestination.apart, SetDestination.arena, SetDestination.mem, SetDestination.place, SetDestination.tab, SetDestination.typ, set_existing_cov
- `EventSetFresh`:SetRule, SetRule.aside, SetRule.dest, set_cov
- `EventSetType`:existing_set_pending_at, fresh_set_pending_at
- `EventSizeFull`:event_size, size_ready, size_write
- `EventSwap`:swap_old
- `EventSwapAfterRead`:swap_other_after_read
- `EventSwapBind`:swap_bind_old
- `EventSwapGather`:tri_swap_gather
- `EventSwapGhostLive`:swapGhost_typ_tab
- `EventSwapMarks`:SwapMarkRule, swap_mark_rule_plain
- `EventSwapNested`:swap_nested_write
- `EventSwapOtherLive`:SwapOtherSide, SwapOtherSide.apart, SwapOtherSide.aside, SwapOtherSide.assign, SwapOtherSide.mark, SwapOtherSide.noArena, SwapOtherSide.node, SwapOtherSide.oldReady, SwapOtherSide.oldTy, SwapOtherSide.oldWorld, SwapOtherSide.outSafe, SwapOtherSide.ready, SwapOtherSide.rely, swap_other_event_live
- `EventSwapRead`:swap_read_prefix
- `EventSwapRoot`:swap_root_write
- `EventSwapTail`:swapOtherTail_plain
- `EventSwapWas`:swapWas_other_said
- `EventSwapWholeAfterRead`:SwapWholeSide, SwapWholeSide.aside, SwapWholeSide.assign, SwapWholeSide.dest, SwapWholeSide.oldTy, SwapWholeSide.oldWorld, SwapWholeSide.rename, swap_whole_after_read
- `EventSwapWholeBind`:swap_bind_whole
- `EventSwapWholeGhost`:swap_whole_ghost
- `EventSwapWholeLive`:readP_var_eq, swap_whole_event_live
- `EventSwapWholeReady`:hand_scalar_ready, swap_whole_old_ready
- `EventSwapWholeSet`:SwapRenameRule, swapRename_plain, swap_whole_set
- `EventTag`:TagCleanRule, TagSelectedAtRule, TagSelectedRule, event_tag, event_tag, tag_prefix, tag_prefix_at, tag_read, tag_select, tag_select, typ_asked
- `EventTagEdges`:at_free, selected_tag, tag_edge_at, tag_free_at
- `EventTurnCase`:event_turn, event_turn
- `EventTypeKeep`:NodeOutDisjoint, fill_node_unmask_keeps, node_root_typ
- `EventUnmask`:unmask_filled
- `EventWho`:who_safe
