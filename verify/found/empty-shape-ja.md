# 型の形を持つ空きスロット
2027-01-01、37d1e96 の次の段階。判定 Judge.lean は変更しない。
- Base の Make.empty に slot を足し、空の部品列の場合 slot.junk を使う。
- Mean.shape は Defs.deep を燃料にする。machineWhat は数値要素の形を渡し、その他は従来の目印を渡す。zero と globalSlots も型に従う。
- BaseRead の既存ダンプ形式は変えない。Load の機械側だけでグローバルの空きスロットを修正する。
- 回帰 empty-shape-regression.lean を Lean 4.37.1 で実行した。旧スロット（既定 .num）と新しいスロットを同じ機械で比較し、直接読む場合、配列をコピーして読む場合とも .shape → ok。
- この時点では証明全体の再構築・総当たり比較は未完了。特に旧 shape が ROOM=64 で切り詰めるのに対して Fits.arr は型の長さを要求するので、証明では切り詰められない条件を明示する必要がある。

## 追加検査と証明

- BaseRead の先頭の256バイト置き場を除外し、グローバルの型は i-1 で引く。struct/enum のフィールド数が違う時は元の値をそのまま返す。Load 3コピーと機械を直接作る補助ランナーも修正。
- `global-slots-offset.ku` を実際のコンパイラでダンプ（受理）。独立した a7ffae8 の機械では ok 0 / stop 10 / bad 0、修正版では ok 10 / stop 0 / bad 0。g の2つの空きスロットはともに tup [junk,junk]。回帰用の Lean ランナーも追加した。
- ShapeJunk の numerical_shape_fits は numbers と clipped=false から帰納法で Fits を証明。#print axioms は標準3つのみ。Shape.make と EmptyRoomRule は型付き slot と numbers の条件、および ROOM の条件を用いる。Part.make_keeps、EventDefMake、EventDefOrdinary を修正。storageRoomCheck は同じ clipped を使い、empty の数字要素と begin の集成初期値の配列・リストを検査する。
- Base 更新後、Event 107個、依存を含め149個の再コンパイルが通った（最後の globalSlots のずれ修正と clipped の begin 用拡張を含む完全な再構築は続行中）。新規 sorry/axiom なし。旧 Review.lean は既に変更前から .change の引数が足りない古い例であるため、証明集合には含めない。
- c2_near の停止例を単独で再試験し、新旧とも判定拒絶、empty-room 違反なし。全総当たりはこれから再開する。
- 比較は旧37d1e96 と新の独立した機械で、受理された各プログラムにつき12種×2500 steps。ok/stop/changed/lost/bad の集計文字列全体も比較する。旧2,318例は empty-only モード。
