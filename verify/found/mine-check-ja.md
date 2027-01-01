# mine の全例検査 (2027-01-01)

前回 79ebcfe の [dead 検査](dead-check-ja.md) に、実際のコンパイラ Trace の全出来事について以下を追加した。`Load.lean` の mine と同じく `v >= f.vars.len() || f.vars[v].level == n` が真であることを調べた。dead の到達可能性に依存せず、到達不能な出来事も対象とした。

- end / turn / fail の一覧
- begin / def / swap / call の代入先
- open の各代入先

put の既存場所への書込みや drop の値の掃除は変数スロットを新設・kill するものではないのでこの mine 検査の対象ではない。既存の dead 検査もそのまま走らせた。基準の判定・機械・コンパイラは変更せず、実験用コピーの exporter のみ変更した。再現は前回と同じ手順、更新された [dead-check.patch](dead-check.patch) を使う。

| 集合 | 例 | 列あり | 全出来事 | mine/dead 不一致 |
|---|---:|---:|---:|---:|
| c1_fm.txt.xz | 8,975 | 8,861 | 12,091,899 | 0 |
| c1_g0.txt.xz | 8,989 | 8,781 | 13,038,214 | 0 |
| c1_g1.txt.xz | 8,989 | 8,861 | 11,946,805 | 0 |
| c1_g2.txt.xz | 8,989 | 8,803 | 12,724,241 | 0 |
| c1_g3.txt.xz | 8,988 | 8,910 | 13,028,577 | 0 |
| c1_new.txt.xz | 10,785 | 10,774 | 15,472,450 | 0 |
| c1_pp.txt.xz | 9,438 | 9,114 | 12,685,285 | 0 |
| c1_same.txt.xz | 9,563 | 9,563 | 10,182,755 | 0 |
| c1_tab.txt.xz | 933 | 933 | 1,044,168 | 0 |
| c1_two.txt.xz | 6,144 | 6,144 | 9,012,166 | 0 |
| c1_ways.txt.xz | 2,479 | 2,439 | 4,337,678 | 0 |
| c2_near.txt | 48,316 | 45,179 | 63,581,488 | 0 |
| c2_unset.txt | 2,094 | 2,080 | 3,662,584 | 0 |
| c2_wrap.txt | 37,876 | 37,711 | 51,430,189 | 0 |
| 合計 | 172,558 | 168,153 | 234,238,499 | 0 |

全14集合、172,558例が通過し、不一致は0件。列を作らない4,405例は別に数えている。第1巡、第2巡の例数、関数列、出来事、到達数は前回の集計と一致した。これは実験範囲の結果であり、任意のコンパイラ出力の定理ではない。

## I の実行可能な検査

`Ku/EventMineCheck.lean` の `mineCheck` は実際の Base.Fun.evs に同じ条件を検査する。`mineCheck_event` と `mineCheck_dest` は受理から各出来事の `g.mine x = true` を出す。別の入口検査 `mineEntryCheck` は params が mine で caught が mine でないことを確認し、両検査から `mineCheck_machine` と `mineCheck_no_overlap` で Base.Fun.mine と捕捉変数の不交差を得る。入口検査は今回の Rust 側の出来事検査とは別の条件として記録する。

レビューで指摘された、捕捉名 x0 を end/turn/fail または def する合成列は `mineCheck` が false になることを Lean で確認した。これは合成列の判定が通り得る問題への I 側の検査であり、判定自体は変更しない。G の CallFrameRule はこれから帰納で導く。
