# 3案まとめ版の c1b / wrap 差分比較

2027-01-02 04:00 JST。CI [c1b](https://github.com/jl1nie/turboku/actions/runs/53175155870/job/164665982552)、[wrap](https://github.com/jl1nie/turboku/actions/runs/53175155870/job/164665982601) とも成功。

| コーパス | 全例 | 選択 | 旧受理 | 新受理 | 旧拒否→新受理 | 旧受理→新拒否 | 受理 bad/lost (旧/新) | 受理 ok 0回 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| c1_new.txt.xz | 10785 | 4272 | 1488 | 1488 | 0 | 0 | 0/0 | 562 |
| c1_pp.txt.xz | 9438 | 1696 | 740 | 740 | 0 | 0 | 0/0 | 0 |
| c1_same.txt.xz | 9563 | 0 | 0 | 0 | 0 | 0 | 0/0 | 0 |
| c1_two.txt.xz | 6144 | 1344 | 580 | 580 | 0 | 0 | 0/0 | 0 |
| c2_unset.txt | 2094 | 0 | 0 | 0 | 0 | 0 | 0/0 | 0 |
| c2_wrap.txt | 37876 | 9808 | 3767 | 3797 | 30 | 0 | 0/0 | 450 |
| 合計 | 75900 | 17120 | 6575 | 6605 | 30 | 0 | 0/0 | 1012 |

wrapper 30例の受理への変化は既に調べた holders の包みの形と一致する。選択外は差分CIでの再実行対象外。残りは near / c1a。判定や機械・証明は変更しない。

## 生集計
```json
{
  "run": 53175155870,
  "rows": [
    {
      "job": 164665982552,
      "file": "c1_new.txt.xz",
      "programs": 10785,
      "selected": 4272,
      "held": 8,
      "bare": 4264,
      "each": 0,
      "bare_sites": 8440,
      "each_slots": 0,
      "old_accept": 1488,
      "new_accept": 1488,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 0,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 562,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    },
    {
      "job": 164665982552,
      "file": "c1_pp.txt.xz",
      "programs": 9438,
      "selected": 1696,
      "held": 66,
      "bare": 528,
      "each": 1108,
      "bare_sites": 542,
      "each_slots": 1384,
      "old_accept": 740,
      "new_accept": 740,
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
      "job": 164665982552,
      "file": "c1_same.txt.xz",
      "programs": 9563,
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
      "job": 164665982552,
      "file": "c1_two.txt.xz",
      "programs": 6144,
      "selected": 1344,
      "held": 0,
      "bare": 1344,
      "each": 0,
      "bare_sites": 2298,
      "each_slots": 0,
      "old_accept": 580,
      "new_accept": 580,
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
      "job": 164665982552,
      "file": "c2_unset.txt",
      "programs": 2094,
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
      "job": 164665982601,
      "file": "c2_wrap.txt",
      "programs": 37876,
      "selected": 9808,
      "held": 170,
      "bare": 9550,
      "each": 106,
      "bare_sites": 15491,
      "each_slots": 181,
      "old_accept": 3767,
      "new_accept": 3797,
      "old_accept_new_reject": 0,
      "old_reject_new_accept": 30,
      "old_bad_lost": 0,
      "new_bad_lost": 0,
      "accepted_zero_ok": 450,
      "old_accept_new_reject_bad12": 0,
      "old_accept_new_reject_bad96": 0,
      "old_accept_new_reject_no_bad96": 0
    }
  ],
  "total": {
    "programs": 75900,
    "selected": 17120,
    "held": 244,
    "bare": 15686,
    "each": 1214,
    "bare_sites": 26771,
    "each_slots": 1565,
    "old_accept": 6575,
    "new_accept": 6605,
    "old_accept_new_reject": 0,
    "old_reject_new_accept": 30,
    "old_bad_lost": 0,
    "new_bad_lost": 0,
    "accepted_zero_ok": 1012,
    "old_accept_new_reject_bad12": 0,
    "old_accept_new_reject_bad96": 0,
    "old_accept_new_reject_no_bad96": 0
  }
}
```
