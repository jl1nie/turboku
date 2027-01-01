# ROOM を廃止した機械（2027-01-01）

- Mean の全3コピーで ROOM と long による添字の any 化をなくした。shapeAt/zero/empty は型の全長。globalSlots は旧ダンプでも配列・リストの足りない所を補い、struct/enum の不一致は元のまま。
- Rust の dump.rs は verify/lean/dumper.patch が作る。ROOM を型の上限65535へ変更し、数値・bool のリテラルも G 行に保存する。BaseRead の int を符号付きで読むよう変更し、長いリストの読みは反復式で行う。3つの BaseRead と Load の機械実行では small を使わない。Base の step 自体は変えない。
- ShapeJunk.numerical_shape_fits は numbers のみで帰納証明。clipped/storageRoomCheck の仮定を取り除いた。Base更新に続く証明全再構築中。
- 実際のコンパイラで5つの .ku を受理し、ダンプから Judge.solve も全件受理。Lean 4.37.1 の機械(seed 10、steps 2500)では global60000、initial70、local90、struct20 は ok 10 / stop 0 / bad 0、list1000 は ok 8 / stop 2 / bad 0。global60000 は60000スロット（G行にも60000）、initial70 は70スロット、最終値 int 70 と確認。直接の #guard で長い初期値・形・空きスロット全長、短い旧ダンプの padding も確認。
- 前版 d9c9b00 の旧ダンプ・旧機械（seed 12）は5例とも受理、bad 0。比較データ・全総当たりは後続。旧版と新版の Rust エクスポータを独立して動かし、各入力の判定・実機集計を比較する。64超がある場合のみ ok/stop/changed の差を許し、bad/lost と判定の違いは停止する。
- 過去の empty-shape-room-inspect.lean は d9c9b00 に固定された診断用であり、storageRoomCheck を削除した新版では使わない。

155ファイル（Event 107個）の空の out からの再コンパイル完了。エラー・sorry 0、標準公理のみ。fullroom-proof-build.log に保存。5回帰で旧/新を同条件12種で比べた集計は一致（list1000 は ok 9 stop 3、その他 ok 12 stop 0、全 bad 0）。以前の2,318件には empty-only を実行し、c2_near index=270 から独立した旧新比較を再開した。

過去の2,318件の empty-room 再検査をすべて終了: tab 640、fm 576、new 512、unset 320、near 270。不一致0。c2_near の停止例を越え、最初の96件の比較では判定96件一致、受理32件の bad/lost 一致、長い型を含む16件で ok/stop の集計が変化。changed の差0。短い型だけの例はこの96件の受理分にはない。残りを実行中。

## 総当たりの停止（64以下の例）

c1_tab の0始まり391番（392例目）「表misaligned list direct slice list arg」。コンパイラ拒絶（l が変わった後 v が使用される）、旧・新 Judge は受理。64超の配列・リスト無し。旧 ok 3 / stop 9 / changed 0 / lost 0 / bad 0、新 ok 0 / stop 12 / changed 0 / lost 0 / bad 0。fixture fullroom-small-failure.ku。

新版の同じ機械・ダンプ・seed を small=false/true で個別比較。通常の旧版は偶数seed small=false、奇数seed small=true だった。奇数seed 3,5,7 だけ small=true で main の ret まで進み、false では t_ #56 の size で stop。他の9 seed は旧設定でも stop。原因は型の全長ではなく、Base.step の size が small=true の時に範囲外でも次へ進む枝だった。G行も同じ。fullroom-small-diagnose.lean と .log に記録。全長化後の実行では small=false が正しいので、この違いを許すか、旧版も64以下では small=false の基準に揃えた再比較をするか判断を待つ。

STOP までの累積 2,215 例（near 576: index270–845、tab 391、fm 512、new 480、unset 256）。判定は全件一致、受理875例の bad/lost は一致。許容した64超の ok/stop の差は74例。changed の差0。64以下だけで機械結果が一致した受理32例。失敗例はこの数に含めない。確認済区間と生ログは fullroom-checkpoint.json / fullroom-progress-*.log。全総当たりは停止して未完。

## 混合seedによる再比較

利用者の指示で Case.runs と cover の試験時だけ odd seed の small=true を復元。長い型があると全seedをsmall=trueにする旧条件は戻さない。size で小さい実験モードが元の長さ k のまま進むのは、any がちょうど k を返した走りに相当する場合があり、調べる走りを増やす道具。定理と Live は small=false の実機だけを扱う。c1_tab の392例目は、odd seed の復元で新旧とも ok 3 / stop 9 / changed 0 / lost 0 / bad 0 を確認した。判定は受理で同じ。
旧版・新版とも Judge の受理/拒絶を比較し、その両方の機械集計も比較するランナーを用意。分類は判定が受理された例で ok 0 回の件数、新旧で ok の増減（stop→ok/ok→stop）、bad/lost と短い型の差を含む。全falseで比較した範囲は再実行する。exact の .half a false（リスト）は将来 .len を試すが、今は変えない。

混合seedの新旧比較を拒絶例の機械実行も含めて再開。c2_near index274（275例目、for &・ブロックが終わる・前からある変数・return の手前・配列）で compiler/Judge とも拒絶、理由は x が gone になった後 w が使われる。旧機械 ok 6 / bad gone 6、新 ok 5 / bad gone 7、stop/changed/lost 0。長い型あり。bad 件数差なので指示通り停止。これは受理例の破壊ではない。fullroom-mixed-rejected.ku、fullroom-mixed-*.log、fullroom-mixed-checkpoint.json。機械実行の対象を判定受理のみとするか、拒絶例も bad の同一件数まで求めるか判断待ち。証明は別に継続する。

## 初期値が正確になった後の比較条件（16:53の指示）

275例目は G 行の one/two/a1/a2 を旧の junk に戻せば機械新版でも旧集計を再現する（利用者の再検査）。int は乱数を使わないため、後の引きが変わったもの。新しいダンプは修正しない。判定受理例で新旧どちらかに bad/lost が1回でもあれば停止、コンパイラ/判定の差と prior などの検査の不一致でも停止。拒絶例は bad の回数だけの差と、長さに関係なく ok/stop/changed の差を記録する。拒絶例の理由集合が違う時は同じ例を独立した旧新ダンプで96seedに再試験し、旧にある理由が新に1度も現れない時だけ停止。新版だけに新しい理由が現れる場合は記録。受理で ok 0 の件数、旧版の同件数、stop→ok/ok→stop、bad回数だけの違い、96seed再試験件数を別集計。受理/拒否双方の全比較を新条件で再開する。

## 16:53 ポリシーでの停止

c2_unset index457（458例目）「配列のあるenum / 数3 / 番号1 / 何も入れない / じか / 構造体の欄」。compiler と Judge とも受理、新旧とも ok 0、bad [empty] 12。診断では全seedの small false/true とも see #3 の v[0] の数読みで .empty。CODEX-ja.md の既知項目、lean/machine-gaps.txt の「スの続き」そのもの（enum Q の最初の変わり種 A([2]u8)、配列か構造体内の配列の要素が .none で始まる場合）。全長・初期値変更による回帰ではないが、16:53指示の「受理でbad/lostは必ず停止」により停止した。直していない。

停止前3,433例比較：判定3,433一致、受理1,349（bad/lost 0）、拒絶2,012、no_tree 72。機械比較3,361件、194例で分布が変化。ok増53/減119、changed差40、拒絶でbad回数のみ差11、理由差の96seed再検査8（旧の理由が新版から消えた例0）。受理で新版ok0は13、旧14。新版ok0はfmの範囲・呼出し1と200／3と4・中身sliceまたは[4]u8の12例とunsetの1例（停止例は別に数えた）。ログ、正確な再開範囲は fullroom-policy-*.log/checkpoint.json。fixture と診断も別に置く。

17:00の継続指示により記録済の index457 の次 index458 から再開。他群も直前の終了範囲から再開。2例通過後、c2_unset index460（461例目、同じ enum、スライスで読む、構造体の欄）が新旧とも判定受理、bad [empty] 12 で停止。これも既知の「スの続き」。他群192件、unset 2件、合計194件は判定・安全条件一致。fullroom-accepted-empty-slice.ku、fullroom-policy2-checkpoint.json とログ保存。既知例の扱いを改めて確認するまで停止。
