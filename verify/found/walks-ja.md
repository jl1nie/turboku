# Kind.walks のモデル化（2027-01-01 20:13）

コンパイラが値を順に取り出す for q in a では、隠れた変数 q$p が Kind.walks / Ptr(t) になる。source の明示的な &a / &mut a の参照変数はすでに Lent(t, false/true) である。verify/lean、proof/Ku、verify/run/judge の Mean.eventsT で、asIs=false の時だけ Kind.walks の Ptr(t) を Lent(t,false) にする。Load の FunI.types は eventsT の返り値を使うため追加変換は不要。asIs=true の旧 compiler 形、Named の実ポインタ（os.execv 等）は変えない。

## 実測
- 値コピー、明示的 read、明示的 write の3つの回帰は旧新とも受理、12 seed 全て ok、bad/lost 0。
- 値コピーの Shape.ev: main #6 の def (with pointers) と str.number の hidden walker 由来の拒否が解消。同じ dump の残りのライブラリの実ポインタ由来の拒否は残る。
- 既存 c1_tab/ways/fm/pp の for を含む先頭各8例、32例を比較。判定差0、受理10例で bad/lost 0。拒否1例のみ changed 0→5（ok、stop、bad の差なし）。
- 実出力は walks/ に保存。現在進行中の全長化比較の runner は旧版のまま固定し、今回の変更と混ぜない。変更後の再構築と追加比較を別に行う。

これは隠れた walker の内部表現に限る。一般の .ptr の安全性を証明するものではない。
