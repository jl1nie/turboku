# 型の形を持つ空きスロット
2027-01-01、37d1e96 の次の段階。判定 Judge.lean は変更しない。
- Base の Make.empty に slot を足し、空の部品列の場合 slot.junk を使う。
- Mean.shape は Defs.deep を燃料にする。machineWhat は数値要素の形を渡し、その他は従来の目印を渡す。zero と globalSlots も型に従う。
- BaseRead の既存ダンプ形式は変えない。Load の機械側だけでグローバルの空きスロットを修正する。
- 回帰 empty-shape-regression.lean を Lean 4.37.1 で実行した。旧スロット（既定 .num）と新しいスロットを同じ機械で比較し、直接読む場合、配列をコピーして読む場合とも .shape → ok。
- この時点では証明全体の再構築・総当たり比較は未完了。特に旧 shape が ROOM=64 で切り詰めるのに対して Fits.arr は型の長さを要求するので、証明では切り詰められない条件を明示する必要がある。
