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

## ROOM の名前付きI検査の停止

追加の storageRoomCheck で過去2,318件の再検査を開始。c1_tab の49例目、c1_new の1例目、c2_unset の1例目で止まった。標準ライブラリの os.named と os.rename は [128]u8、os.execv は [624]u8 の begin。さらに c2_unset の1例目でユーザー関数 dirty の x0 は [90]u8 の begin。実際の compiler は3例とも受理。Judge.solve は tab/new を拒絶、unset を受理。受理された unset の機械集計は旧37d1e96/修正版とも ok 12、stop 0、changed 0、lost 0、bad 0。これらは機械の空きリストの新しい不一致ではなく、Fits.arr と64に切った機械の長さの不一致を条件で見つけたもの。
過去例の再検査は fm 64例、tab 48例、合計112例を通った段階。他の3群は0、全過去例未完。c2_near の再開はしていない。ROOMの制約を全型の検査にするか、機械で全長を用意するか、または適用範囲を明示するかの決定を待つ。判定は変更しない。
具体例と型診断を同じディレクトリに保存した。

## 最新の再構築

1c60ab4 のソースから空の out を使って再コンパイル完了。Event 107個、依存および ShapeRun/MeanMachine を含む155個が全て通った。#print axioms は標準の3つの部分集合だけで、sorryAx は0件。ログ empty-shape-build-final.log。総当たりは前節の ROOM の不一致で停止中。
