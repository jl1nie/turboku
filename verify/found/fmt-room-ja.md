# fmt.room と空のリストの .other（2027-01-01）

- 72883c4: `.other` は count = 0 のとき実際に得た元の番地の参照を返す。空リストそのものから要素を選ぶ `.some_` は stop のまま。near 4402 の停止例は新版の判定受理、ok 11 / stop 1 / changed 0 / bad 0 / lost 0。
- 9309c77: Mean.show_（3コピー）と Rust trace の TEK::Show に sema::shown が fmt.room に書く条件を反映。whole の後、look の前に未知の u8 を .elem .any に put する。Rust で global_ids を pub(crate) にした。
- 21de6cb: EventSmall.part_small と OwnerParts.part_light の count = 0 分岐を更新。Lean 4.37.1、標準3公理のみ。
- 回帰5本（fmt-room-probe.txt）: Rust の拒否/受理、Lean 判定、機械12 seed。

| 例 | Rust | Lean | ok | changed | bad/lost |
|---|---|---|---:|---:|---:|
| direct | 拒否 | 拒否 | 12 | 12 | 0 |
| direct_hex | 拒否 | 拒否 | 12 | 12 | 0 |
| safe | 受理 | 受理 | 12 | 0 | 0 |
| unsigned | 受理 | 受理 | 12 | 0 | 0 |
| indirect | 拒否 | 受理 | 12 | 12 | 0 |

indirect は calls の R8 が far の要素を除く既存の Rust拒否/Lean受理差。グローバルのスライスを渡して中で同じグローバルを書く形にもある。メモリ安全性の破壊ではなく、借用の先の値の変化の見逃し。今回の変更と区別し、後で見直す。self/borrow（Ku自己実装）は未変更。全比較を新版の dump/Mean/Base で0から再開した。旧停止記録・集計は保存し、旧判定と新past判定の比較は同じ新版の機械上で行う。Fの全体証明は未完。

2027-01-01 22:50訂正: 上記の R8/far という原因分類は誤り。深い look が引数の参照先の touch/looks/past を記録しないことが原因だった。341e4dc により global_alias と fmt_indirect を新判定でも拒否することを確認（24/24 changed、新判定拒否、bad/lost 0）。deep-look-ja.md を参照。
