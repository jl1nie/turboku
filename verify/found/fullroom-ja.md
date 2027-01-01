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

## 初期値の深さ（17:20 指示）
7420004: Mean 3コピーの begin_ を zero c.D Defs.deep t に統一し、dumper.patch の6箇所を ZERO_DEPTH=60 に統一。実 compiler の回帰7本（停止2例を含む）全て、新で判定受理、12 seed ok 12/bad 0/lost 0。
比較は停止した c2_unset index457 から再開。受理のとき新 bad/lost >0、旧 lost >0 または旧の bad 理由に empty 以外がある場合は停止する。旧だけ empty、新 bad/lost 0 は accepted_old_empty_fixed に集計し、新では通常の条件を適用する。拒否の96seed条件は維持。
範囲の 0 ok 標本 (at / 1と200 / []u8) は全12 seedで実際に a=200、n=4 の sure=false の check で stop、残燃料2477。実行が不正なのではなく正しい範囲検査。

## 17:41 指示: 文字列配列の初期値
f8bec7e: con.hexes/fmt.hexes の [16]u8 を実バイトと0埋めの tup に出す。ゼロ深さ7例と新規 string-array の8例全て判定受理、ok 12、bad/lost/stop 0。実行可能な型条件も array begin 69/69、globals 33/33。旧ドライバの結果との混在を避けるため fullroom-zero2-checkpoint.json のバッチ境界で旧 dumper を終了し、新 dumper を別ビルドして同じ位置から比較を再開。比較停止事由ではなく版の切替。
比較で同じ名前の標本が30/32になった衝突は @通し番号 を各ラベル前に入れて解消、途中の未確定バッチは除外。

## 96 seed 停止（hexes 修正後）
c2_near index8111（8112例目、値のあるenum／zip／回が終わる／リスト／一部）。新旧のコンパイラは x が消えた所で h を使うと拒絶、Judge も同じ拒絶。12seed旧 gone1、新0。96seed旧 gone3、新0で指定条件により全比較を停止。hexes 修正前の新版も結果は新と同じ。新版で384seedにすると gone2、768seedでgone4、さらに G 行の a1,a2,one,two の値のみ旧のjunkにすると96seedでgone1。実値化に伴う乱数消費の違いが有力。比較条件の変更はまだせず、次の指示を待つ。再現源 fullroom-gone8111.ku、ログ fullroom-gone8111.log、exact checkpoint fullroom-hex-checkpoint.json。

### 18:08 比較再開

c2_near 8112例目（0始まり8111）は96 seedでは旧の gone が新に出なかったが、新版384 seedで gone 2回、768で4回を確認。G の数値初期化による乱数消費の違いと切り分けた。ユーザー確認の上、この1例は追加 seed で再現した例として記録し、次の8113例目（index 8112）から再開する。他の停止条件は変更しない。並行中の fm/new/wrap も直前の checkpoint から再開した。

### 18:34 比較停止（受理された例の .shape）

c2_near 13,287例目（index 13286）。コンパイラも判定も受理、新旧ともに bad [shape] 1 / 12、lost 0。旧 ok 1 / stop 10、新 ok 5 / stop 6。旧版にも存在するが停止条件に該当する。全並行比較は STOP、再開は指示待ち。再現入力 fullroom-shape13286.ku、結果 fullroom-shape13286.log、再開可能位置 fullroom-resume-checkpoint.json。

切り分け：seed 3 (small=true) で fun73 ev1 の2度目の参照解除が shape。空の list の .some_ が list 全体の参照を作り、要素として後で使われるのが直接原因。Base.Part.make の .some_ で count=0 の時 .stop にする案を記録した。まだ機械は変更していない。

18:37 ユーザー確認「記録して続けて」に従い、既知の .some_ 空リストによる shape 例（index 13286）を例外として記録したまま次の index 13287 から比較再開。機械の修正は保留し、他の停止条件は維持する。g0/g1/wrap も checkpoint から再開。

次の index 13287（乙）でも同じ条件で .shape 1/12（新旧 ok 2 / stop 9、lost 0）。新版の実行を追い、seed 3 の同じ fun73 ev1、同じ list [none,none] count=0 の参照であることを確認した。既知原因の再現として別に記録（fullroom-shape13287.ku/log、fullroom-resume2-checkpoint.json）。index 13288 から再開し、新しい原因なら停止。

index 16361（fn の値・クロージャ・rev）も受理かつ新旧とも shape 1/12。新版 seed 3 の fun73 ev1 を追跡し、参照先が list [none,none] count=0、旧来の空リスト選択 .some_ と同じ原因を確認。fullroom-shape16361.ku/log に記録して例外3件目に数える。resume3 の checkpoint を保存、index 16362 から再開。

### 1/1 19:11 比較の継続点
resume4 の追加比較 12,410例（受理5,277、拒否6,602、木なし531）。判定一致12,410、96 seed再比較187、旧の理由が新で出ない例0、受理でok=0例0、bad回数だけの差200。g0 の残り2,077例と g1 の残り3,613例を完了。near/wrap は続行、空いた枠で g2/g3 を先頭から開始。詳細は fullroom-resume4-checkpoint.json。既に記録済みの .some_ の機械側例外は別扱いのまま、新しい停止条件は発生していない。

### 1/1 19:31 比較の継続点
resume4 の追加32,410例、判定一致32,410、受理13,423、拒否17,701、木なし1,286、96 seed 見直し298、旧だけの理由が新で出ない例0、bad 回数だけの差277。受理で ok=0 は395例。このうち389例は wrap の「終わらないloop」113、「panicする関数を呼ぶ」105、「panic」102、「whileで終わらない」69。残りは near の「番号を変える」5例、g3 の「短いリストに替える」1例。終了しない形も含むため、ok=0 は単独では安全性の反例としない。g2/g3/near/wrap は継続中、STOP なし。

### 1/1 19:56 比較の継続点
resume4 追加51,667例、判定一致51,667、受理21,799、拒否28,139、木なし1,729。96 seed 見直し413、旧の理由が新に出なかった例0、bad 回数だけの差403、受理でok=0は593。g0/g1/g2/g3 の4組完了（g2 8,989、g3 8,988）。near/wrap 継続、空いた枠で pp/same を開始。新しい停止条件なし。残り two/ways は空いた枠で開始する。

### 1/1 20:06 比較の継続点
resume4 追加60,723例、判定一致60,723、受理25,615、拒否33,198、木なし1,910。96 seed 見直し443、旧の理由が新に出なかった例0、bad 回数だけの差551、受理でok=0は608。ok回数増加1,900例、減少6,228例（seed単位の厳密な遷移数ではない）。near/wrap/pp/same に加えて two/ways も開始した。新しい停止条件なし。各組の再開位置は fullroom-resume4-checkpoint.json。

### 1/1 20:22 比較停止と切り分け

resume4 追加71,603例、判定一致71,603（受理30,157、拒否39,324、木なし2,122）。96 seed 見直し460、旧の理由が新に出ない例0、bad 回数だけの差703、受理でok=0は637。各組の位置は fullroom-resume4-final-checkpoint.json。

c2_near index 34538（34,539例目）で停止。コンパイラは拒否、Lean判定は新旧とも受理。旧 ok 6/stop 6/bad 0、新 ok 7/stop 4/bad [shape] 1。seed 3 の main fun37 ev18 における貸出 .some_ が空の list [junk,junk] count=0 を要素でなくリスト全体の参照として返し、後の sh（fun33 ev1）の数読みが shape となる。実際の参照と値を追跡し、先の3件と同じ空リスト .some_ の原因と確認した。旧機械で12 seed中出なかった点は乱数経路の違い。新しい原因とは判定しない。fullroom-shape34538.ku/log に証拠を保存。既存の既知原因扱いはユーザーの継続指示によるが、今回は旧bad 0という違いがあることを明記し、機械の変更はしない。

### 20:34 環境復帰と比較の保存

resume5 追加4,992例（受理2,292、拒否2,600、木なし100）、判定一致4,992、96 seed見直し18、旧理由欠落0、bad回数差のみ8、受理ok=0は25。新たな停止条件なし。永続ログを fullroom-resume5-checkpoint.json に保存。計算環境が停止したため一時出力のランナーを、比較固定版のソースから復元中。この区間の結果は再実行しない。次の開始位置は near 35371 / wrap 30176 / pp 4608 / same 5920 / two 2560 / ways 2336。

### 20:56 比較の再開前 checkpoint

resume6 追加3,680例（受理1,517、拒否2,099、木なし64）、判定一致3,680、96 seed見直し8、旧理由欠落0、bad回数差のみ1、受理ok=0は18。ways は全2,479例完了。累積80,275例、96 seed見直し486、旧理由欠落0（停止既知例は別勘定）。比較の固定版ランナー復元時に旧 dump の E 行を除き F のイベント数を0にした保存 dump と SHA 一致、34538の結果も再現済み。

c2_near index 35964（35,965例目）で受理、新旧とも shape 1/12。旧 ok3/stop8、新 ok5/stop6。新版 seed 3 の fun79 ev7 (.some_ lend) は list [none,none] count=0 の物30に対しリスト全体の参照を返し、fun73 ev1 で構造体フィールドを読む時に shape。前に記録した4例と同じ原因を実際の状態で確認した（fullroom-shape35964.ku/log）。既知の機械側例外として記録し、機械は変更せず 35965 から続ける。その他の停止条件は維持。wrap 31072、pp 5184、same 6720、two 3232 から再開。

### 20:58 新停止条件

c1_pp index 5315（5,316例目）。コンパイラ・判定とも新旧で拒否（54行 x changes ... looked at）。12 seed 旧 ok2/stop8/bad empty2、新 ok2/stop10/bad0。96 seed 旧 ok13/stop75/bad empty8、新 ok14/stop82/bad0。旧の empty 理由が新に1度も出ないため、約束どおり比較を停止。例 fullroom-pp5315.ku、ログ fullroom-pp5315.log、進捗 fullroom-resume7-checkpoint.json。現在の段階では原因未確定。判定・機械は変更しない。Fの証明は並行して継続する。

### 21:04 停止例5315の原因を特定（比較は停止維持）

旧版 Load.runs はグローバル room:[600]u8 があるため small=true を全 seed に強制していた。新版は約束どおり偶数=false/奇数=true。固定した同じ旧/新 dump・同じ96 seedを両方の small 値で独立に実行した結果（fullroom-pp5315-modes.log）：

| 実行設定 | 旧 ok / stop / empty | 新 ok / stop / empty |
|---|---|---|
| 全 seed small=true | 13 / 75 / 8 | 14 / 73 / 9 |
| 偶数false・奇数true | 13 / 83 / 0 | 14 / 82 / 0 |

旧の empty seed は 0,6,20,36,44,50,56,76（すべて偶数）。新版を small=true で走らせれば 0,6,20,32,36,44,60,86,94 で empty。この例で新版が empty を見つけられないわけではない。seed 0: 新旧とも small=true では fun39 ev20 (take v.*) が短くなった list の .none を読み empty、false では手前の size (fun39 ev7, anyから読んだ長さ) で stop（fullroom-pp5315-flow.log）。同一条件比較で理由を再現確認。旧新の正規比較では実行する small 条件が異なるため観測しなくなった。比較ランナー・判定・機械は変更せず、再開の指示を待つ。

### 21:06 ユーザー確認後の再開・機械の修正

5315 は承認されたので同条件による再確認を記録して続行。今後の拒否例の理由欠落は通常96 seed後、新版を全 seed small=true の96、続いて768 seedで実行して求める。理由が全部見つかれば記録し、768でも欠落する時のみ停止。受理bad/lost、判定差、事前検査違反の停止条件はそのまま。

空リストの .some_ がリスト全体の参照になる機械の不一致を修正。Base の3コピーで .some_ n=0 は .stop、.other の周りの n=0 は .bad .outside。後者は全例でその分岐の発生0か確認する。比較は機械変更前の通常走を checkpoint で一時中断、5つの既知の shape 回帰（13286/13287/16361/34538/35964）の96 seed と証明全再構築を進める。受理例は最後に新版だけで再検証する。判定は変更なし。

5315 は同じ small の照合を組み込んだ比較スクリプトで再現・通過（pp5315matched）。ユーザー指示の96→768を実装した fullroom-check.py と fullroom-match-small.lean を保存。変更前の追加289例を checkpoint に保存（累計81,655例、判定差0）。停止は意図的な機械更新のため。次の比較開始位置：near 36285 / wrap 31392 / pp 5380 / same 7008 / two 3488。

### 空リスト修正の5回帰（96 seed）

| near index | 判定 | ok | stop | bad/lost |
|---|---|---:|---:|---:|
| 13286 | 受理 | 32 | 64 | 0/0 |
| 13287 | 受理 | 32 | 64 | 0/0 |
| 16361 | 受理 | 73 | 23 | 0/0 |
| 34538 | 受理 | 63 | 33 | 0/0 |
| 35964 | 受理 | 40 | 56 | 0/0 |

修正版の exact runner（Lean 4.37.1 native）で、既知5例の機械側 shape は全て消えた。ユーザー指示通り新しい比較へ進む。証明依存の再構築と .other n=0 全例検査は続行。

### 21:20 .other の実例で比較停止

near index36532（36533例目）、コンパイラ・判定とも新旧拒否。通常96 seedの旧 empty63、新 outside59。新all-small 768 seedでも outside466、empty0。計測用 Base（修正版と同じ意味、.other n=0 にだけ dbg_trace を入れたもの）で、通常96 seedのoutside59回が全て OTHER_ZERO_LEND 59回と一致する。したがって旧のempty理由が消えたのは新しい .other のゼロ分岐が先に異常を捕捉したためと考えられる。受理例の挙動ではないが、全例0という想定はこの拒否例によって否定された。比較は停止条件に従い一旦停止、ユーザーへ連絡済み。受理例での到達が0かの検査は続ける。例 fullroom-other36532.ku/log、checkpoint fullroom-resume9-checkpoint.json。

.other の実行分岐検査は official Base と同じ意味のローカルコピー（.other の n=0 の .bad .outside の直前だけ dbg_trace "OTHER_ZERO_LEND"）で行う。単独の人工状態で marker と outside を確認した。other-zero-audit.py は marker が出た batch のみ1例ずつ再実行し、受理/拒否別に数える。拒否は記録、受理の marker または bad/lost は停止。36532 の12 seed 回帰で拒否6回、受理0を確認。これは正式な比較ではなく、F で前提にできる「受理された時の count>0」の実測点検である。全例の結果待ち。

### 21:21 ユーザー指示：past による判定の修正と総当たりのやり直し

Judge 全3コピーに Sum.past、join、passed、stales/act/stays/toldIn/ret、calls の anew 直前の検査・伝搬を追加。非proofコピーでは既存の stays/toldIn のインライン相当位置に挿入した。3コピーとも Lean 4.37.1 でコンパイル済み。Base の .some_/.other 修正も含む最新の Mean（Kind.walks → lent）と同一の最新 dump を共通入力にして、past 前後の判定と新版機械を比較する。旧機械比較は終了、全コーパスを0からやり直す。past-full-check.py は新判定受理の bad/lost で停止、旧受理→新拒否を別集計し、通常12 seedで bad が出なければ96 seedまで延長しても出ない例を断りすぎ候補とする（12と96の数を分ける）。新判定の14回帰 past-regressions/probe.txt はすべて現在のコンパイラが受理した。Lean判定の旧新回帰は現在実行中。

### past 回帰の結果

14例すべてコンパイラは受理。旧判定もすべて受理。新判定は、field 読み・書き・返す・別関数へ渡す・Hを値/参照で渡す・クロージャ・ループ2周・部分再束縛の9例をすべて拒否。8例は機械で gone 12/12、ループは gone 2/12。文字列・局所変数・グローバル・作り直す前だけ読む・H全体を入れ直して読むの5例は新旧判定とも受理し、機械も全て ok12/12、bad/lost0。旧新ログを保存。全コーパス再検証を0から開始（最新 Mean/修正 Base、同じ dump、past の有無だけ異なる Judge）。旧比較の停止例は記録維持、新しい停止条件に従う。

21:32ユーザー指定の追加6例を回帰化（引数2つ、捕捉された引数を別の関数で呼ぶクロージャ、関数値、再帰、所有型のdrop、Option内）。修正版ソース7例はコンパイラ全受理。旧判定は6/6受理、新判定6/6拒否、各機械結果 gone12/12。同時に参考の H.r 入れ直し・呼出し後に読む形は旧新とも判定拒否だが機械 ok12/12 であり、past導入前からの過剰拒否として別欄に記録。入力 past-regressions-extra.txt、旧新の結果 past-regression-extra-{old,new}.log。通常の総当たりの断りすぎ候補（旧受理→新拒否）には混ぜない。
