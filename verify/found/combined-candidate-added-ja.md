# 3案まとめ版の追加コーパス差分比較

2027-01-02 03:30 JST。[CI run 53175155870 / added job 164665982649](https://github.com/jl1nie/turboku/actions/runs/53175155870/job/164665982649) 成功。

| コーパス | 全例 | 選択 | 旧受理 | 新受理 | 判定差 | 受理 bad/lost (旧/新) |
|---|---:|---:|---:|---:|---:|---:|
| arena.txt.xz | 4903 | 183 | 33 | 33 | 0 | 0/0 |
| slice.txt.xz | 462 | 0 | 0 | 0 | 0 | 0/0 |
| shape.txt.xz | 3582 | 1271 | 0 | 0 | 0 | 0/0 |
| more.txt.xz | 3915 | 653 | 0 | 0 | 0 | 0/0 |
| twin.txt.xz | 800 | 71 | 71 | 71 | 0 | 0/0 |
| 合計 | 13662 | 2178 | 104 | 104 | 0 | 0/0 |

3案（holders running / bare / each）の対象を全例から選び、選択例は同一 dump を使って旧新比較。選択外はこの差分CIの実行対象ではない。受理 ok 0回は0。rest 3,500例・選択371/受理139は既報、regression成功も既報。残り4区分を引き続き待つ。判定、機械、既存の証明は変更しない。

## 生の集計

```json
{
  "run": 53175155870,
  "job": 164665982649,
  "rows": [
    {
      "file": "arena.txt.xz",
      "programs": 4903,
      "selected": 183,
      "held": 0,
      "bare": 183,
      "each": 0,
      "bare_sites": 183,
      "each_slots": 0,
      "old_accept": 33,
      "new_accept": 33,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    },
    {
      "file": "slice.txt.xz",
      "programs": 462,
      "selected": 0,
      "held": 0,
      "bare": 0,
      "each": 0,
      "bare_sites": 0,
      "each_slots": 0,
      "old_accept": 0,
      "new_accept": 0,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    },
    {
      "file": "shape.txt.xz",
      "programs": 3582,
      "selected": 1271,
      "held": 1079,
      "bare": 256,
      "each": 0,
      "bare_sites": 256,
      "each_slots": 0,
      "old_accept": 0,
      "new_accept": 0,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    },
    {
      "file": "more.txt.xz",
      "programs": 3915,
      "selected": 653,
      "held": 375,
      "bare": 307,
      "each": 0,
      "bare_sites": 307,
      "each_slots": 0,
      "old_accept": 0,
      "new_accept": 0,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    },
    {
      "file": "twin.txt.xz",
      "programs": 800,
      "selected": 71,
      "held": 0,
      "bare": 71,
      "each": 0,
      "bare_sites": 71,
      "each_slots": 0,
      "old_accept": 71,
      "new_accept": 71,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 0,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    }
  ],
  "total": {
    "programs": 13662,
    "selected": 2178,
    "held": 1454,
    "bare": 817,
    "each": 0,
    "bare_sites": 817,
    "each_slots": 0,
    "old_accept": 104,
    "new_accept": 104,
    "old_accept_new_reject": 0,
    "old_reject_new_accept": 0,
    "old_bad_lost": 0,
    "new_bad_lost": 0,
    "accepted_zero_ok": 0,
    "old_accept_new_reject_bad12": 0,
    "old_accept_new_reject_bad96": 0,
    "old_accept_new_reject_no_bad96": 0
  }
}
```
