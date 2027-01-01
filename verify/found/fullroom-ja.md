# ROOM を廃止した機械（2027-01-01）

- Mean の全3コピーで ROOM と long による添字の any 化をなくした。shapeAt/zero/empty は型の全長。globalSlots は旧ダンプでも配列・リストの足りない所を補い、struct/enum の不一致は元のまま。
- Rust の dump.rs は verify/lean/dumper.patch が作る。ROOM を型の上限65535へ変更し、数値・bool のリテラルも G 行に保存する。BaseRead の int を符号付きで読むよう変更し、長いリストの読みは反復式で行う。3つの BaseRead と Load の機械実行では small を使わない。Base の step 自体は変えない。
- ShapeJunk.numerical_shape_fits は numbers のみで帰納証明。clipped/storageRoomCheck の仮定を取り除いた。Base更新に続く証明全再構築中。
- 実際のコンパイラで5つの .ku を受理し、ダンプから Judge.solve も全件受理。Lean 4.37.1 の機械(seed 10、steps 2500)では global60000、initial70、local90、struct20 は ok 10 / stop 0 / bad 0、list1000 は ok 8 / stop 2 / bad 0。global60000 は60000スロット（G行にも60000）、initial70 は70スロット、最終値 int 70 と確認。直接の #guard で長い初期値・形・空きスロット全長、短い旧ダンプの padding も確認。
- 前版 d9c9b00 の旧ダンプ・旧機械（seed 12）は5例とも受理、bad 0。比較データ・全総当たりは後続。旧版と新版の Rust エクスポータを独立して動かし、各入力の判定・実機集計を比較する。64超がある場合のみ ok/stop/changed の差を許し、bad/lost と判定の違いは停止する。
- 過去の empty-shape-room-inspect.lean は d9c9b00 に固定された診断用であり、storageRoomCheck を削除した新版では使わない。

155ファイル（Event 107個）の空の out からの再コンパイル完了。エラー・sorry 0、標準公理のみ。fullroom-proof-build.log に保存。5回帰で旧/新を同条件12種で比べた集計は一致（list1000 は ok 9 stop 3、その他 ok 12 stop 0、全 bad 0）。以前の2,318件には empty-only を実行し、c2_near index=270 から独立した旧新比較を再開した。

過去の2,318件の empty-room 再検査をすべて終了: tab 640、fm 576、new 512、unset 320、near 270。不一致0。c2_near の停止例を越え、最初の96件の比較では判定96件一致、受理32件の bad/lost 一致、長い型を含む16件で ok/stop の集計が変化。changed の差0。短い型だけの例はこの96件の受理分にはない。残りを実行中。
