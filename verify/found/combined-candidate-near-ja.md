# 3案まとめ版の near 差分比較

2027-01-02 04:30 JST。[CI near job 164665982366](https://github.com/jl1nie/turboku/actions/runs/53175155870/job/164665982366) 成功。

48,316例から7,583例を選択、旧・新とも受理3,289例。判定差0、受理 bad/lost 0、受理 ok 0回0。選択外は差分CIの再実行対象外。残りは c1a のみ。判定・機械・既存証明は変更していない。

```json
{
  "run": 53175155870,
  "rows": [
    {
      "job": 164665982366,
      "file": "c2_near.txt",
      "programs": 48316,
      "selected": 7583,
      "held": 411,
      "bare": 4422,
      "each": 3118,
      "bare_sites": 4749,
      "each_slots": 4267,
      "old_accept": 3289,
      "new_accept": 3289,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    }
  ]
}
```
