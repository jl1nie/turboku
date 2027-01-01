# arena の put（2027-01-02）

新規ファイルだけを追加。既存 Event*.lean、Site、FLocalContracts、Judge/Mean/Base は変更していない。

- b73388c: EventPastPutArenaSuffix の put_prep_arena、resetArena_read_target、put_arena_root_suffix_core。実際の root write を virtual reset → write と等置。対象自身は reset で消えないことを前提とし、reset 後の NoLiveArenaAt は補題から出す。H の ArenaCoreResetRule は中間の reset の Cov/More/Said に限る。
- c71fdb5: EventPastPutArenaAfter の arena_put_after_clean_root_core。実際の find、putPrepW（anew）、write/store の関係と St.place/read/loses/write を接続。実際の対象が root・非node である条件は名前付き。対象が非node なら Mem.node から arena がないことを導く。
- EventPastPutArenaEvent の put_arena_root_event_core：実際の手渡し・cleanup・root put・onE の全事象。側条件の量化は実際の hand、cleanup、Said、Fits、AtCore、Live に限る。新しい Site への接続は行っていない。

3ファイルとも Lean 4.37.1 の既存 out を使った個別ビルドで通り、#print axioms は標準3公理のみ。空の out 全体ビルドは既存 CallLink.lean で失敗（ci-handoff-20270102-ja.md）。

未網羅：bare .var y [] の arena の場合は Judge が gets → countsAs → anew の順なので、今回の non-bare root の準備 anew → write/store とは異なる。H と gets の接続が必要。arenaTy=true でも対象が実際には nested または node になる形は今回の定理の対象外。I/H の入口でこの根の分類を示す必要がある。elem .near も別分岐として残る。F 全体完了とは数えない。
