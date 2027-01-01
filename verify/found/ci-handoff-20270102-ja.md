# CI の途中結果（2027-01-02 02:56 JST）

## 空の out からの全ビルド

- 対象: `cabc455ea3ee684d627ce6db71e993002e95670b`
- [CI 53175607267](https://github.com/jl1nie/turboku/actions/runs/53175607267)
- Lean 4.37.1、空の out。27 モジュールのコンパイル後、28番目の既存 `Ku/CallLink.lean` で失敗。
- ログに確認できるエラーは 285:30 の rcases、291:35・294:33 の Loc.out の型、303:30 の型不一致等。全ビルド成功とはしない。
- 既存の証明やインターフェースを変更しないという指示に従い、この記録だけを残す。F 整理担当への確認事項。

## 3案まとめ版（差分比較）

[CI 53175155870](https://github.com/jl1nie/turboku/actions/runs/53175155870)

`rest`: 3,500例、選択371、旧受理139 / 新受理139、判定差0、受理 bad/lost 0、受理 ok 0回 0。残り5区分は実行中。regression は既に記録済み。

```
rest.txt.xz {"programs": 3500, "selected": 371, "held": 61, "bare": 314, "each": 0, "bare_sites": 314, "each_slots": 0, "old_accept": 139, "new_accept": 139, "old_accept_new_reject": 0, "old_reject_new_accept": 0, "old_bad_lost": 0, "new_bad_lost": 0, "accepted_zero_ok": 0, "old_accept_new_reject_bad12": 0, "old_accept_new_reject_bad96": 0, "old_accept_new_reject_no_bad96": 0}
```

## put の新規ファイル

`EventPastPutOrdinaryRootEvent.lean` の `put_ordinary_root_event_core` は既存 out の依存を利用した個別ビルドで通った（標準3公理のみ）。実際の hand/clean を経た Said/Fits/AtCore/Live から root/nested ordinary put を接続する。NoLiveArenaAt、型等の局所条件は残る。全体の Site・FLocalContracts には接続していない。既存ファイルを変更していない。
