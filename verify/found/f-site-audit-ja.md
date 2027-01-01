# 事象 Site の前提監査（2027-01-02）
 
## 修正済み
- def/mark: makes, built, AtCore, Live に限定。closure は固定された closureVal。
- put: mine/capture/last/ordinary の side は実 hand、実掃除、Said/Fits、AtCore/Live に限定。
- swap: other の gather/codes/side は手渡し、readP、実 read と　Said/Fits。whole の ghostRule/side は手渡し、readP、実 objs[o]、旧新 Said/Fits。
- call: 実引数fold、whoE、rest.callの実戻り、AtCore/Live/Called。ScalarReady は依然 G の局所契約。
- end/turn/fail: EndRules の世界と状態を実掃除の戻りと AtCore/Live に限定。EndLocal は固定の名前リストと環境についての G/H/I の契約。
- ret: clean を実 retHand、post を実 cleanup と Grown に限定。
- open: single numeric/copy の assign と multiple numeric の再帰 assign に、実 find/Part.make の後の AtCore/Live を追加。
- 全 Site の dead は B.M.toForm に固定。自動暗黙 M の普遍量化を排除。
 
## 他のSiteの点検
- join/either/head/out/point: 実イベント行と Fact、固定 dead、選ばれた辺、CoreClean/Guard/Selected（内部に AtCore/Live）。
- begin: 固定初期値・固定旧状態・実 newEnv/newSt、d から x を除く、Aside。任意の s/v を要求しない。
- fresh/existing new: 実際の pendingSt、pendingVal、existing の asideSet は実 Base.set に限定。MaskCoreCleanRule に実 pending と Live。
- fill: nested side は実 hand と AtCore/Live、pending noArena/Aside は実 hand、実参照、実 write に限定。
- check/size: CheckNumbers、SizeRules はその st の数の知識と具体的な var/lookup。任意の後状態ではない。
- change: arena/Aside は実 num.eval/place/read/write に限定。
- tag: TagSelectedCoreRule の実 tag/branch、空gone、EmptyVarsRule は掃除空列の契約。
- look/aim: DeepRule は実 readP の値だけを対象。CoreCleanRule に AtCore/Live。aim の old=true,.to は未網羅。
- open: OpenCopyMetaReady は実 cached find/read。数値 serial の各段は実 Part.make と AtCore/Live。
 
外の量化に内部の入力契約がある場合はそれを維持した（CoreCleanRule/GuardRule/SelectedRule、MaskEdge など）。この監査は存在する全 Site の外側の量化を点検したもので、個別契約が受理から必ず導けるという証明ではない。次は実行可能な I のチェックからの導出と G/H の契約を縮める。EventFInductionAll の再コンパイル成功、sorryなし、標準3公理のみ。
