# axes.py: the design of the patterns, as data. It makes no program. `python3 axes.py` looks whether
#  1 every case of Syntax.lean, Base.lean and Library.lean stands in an axis or is left out for a reason,
#  2 every leak of found-ja.md can be written as a point,
#  3 how many pairs and triples there are, and how many points it takes to have them all.
import re,sys,os,itertools,random
D=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# axis: {value: the constructors that it comes from}
AX={
'元':{ # Root, Item, Param
 '変数':'SK.var Root.var','値の引数':'Param Lend.no','&引数の先':'Lend.read TK.lent','&mut引数の先':'Lend.write','[]mut引数の先':'TK.slice','クロージャの外の変数':'EK.closure Make.clo',
 'グローバル':'Item.global Root.glob','ノード':'EK.new TK.ref Part.new Do.fill','固定の文字列':'EK.str Part.text','名前の無い値':'EK.call Do.drop','名前の先':'EK.ref SK.each','関数がくれる参照':'EK.call Do.call'},
'歩み':{ # Step
 '全体':'','欄':'EK.field Step.part','欄の欄':'EK.field','配列の要素':'EK.index Step.elem','リストの要素':'EK.index','enumの中':'Step.in_','参照の先':'EK.deref Step.to','一部':'EK.slice View.cut'},
'中身':{ # TK, Ty
 '整数':'TK.name EK.int','bool':'EK.bool','数だけのenum':'Shp','番号だけのenum':'Item.enum','値のあるenum':'EK.variant Make.alt','Option参照':'TK.gen Make.bare','読む参照':'TK.lent','書ける参照':'TK.lent TK.slice',
 '配列':'TK.arr Make.tup','数のリスト':'TK.list Make.empty','ほかのリスト':'TK.list','構造体':'Item.struct','持ち主':'Item.struct Make.own','印':'Make.mark Library.arena','Shared':'TK.ref','関数':'TK.fn Part.fn'},
'見方':{ # Part.lend, View, patterns, loops, chains
 '見ない(元を後で使う)':'', '&':'EK.addr Part.lend View.one','&mut':'EK.addrMut','[a..b]':'EK.slice View.all View.rest','&mut [a..b]':'EK.slice','ref':'EK.ref Do.open_','ref mut':'EK.ref','for 値':'SK.each','for &':'SK.each','for &mut':'SK.each',
 '鎖 rev':'SK.chain name.rev View.some_ View.other','鎖 enumerate':'SK.chain name.enumerate','鎖 zip':'SK.chain name.zip','鎖 map':'SK.chain name.map','鎖 filter':'SK.chain name.filter','鎖 step_by':'SK.chain name.step_by','鎖 follow':'SK.chain name.follow','next':'Item.struct','クロージャが使う':'EK.closure','Sharedの写し':'EK.name',
 '途中の住所':'EK.index Do.aim','範囲の知識':'EK.bin NumE Idx','番地':'EK.as','値の写し':'EK.name Part.take'},
'しまう所':{ # Do.def_, put, swap, begin_
 'しまわない':'','新しい変数':'SK.var Do.def_ Make.same','前からある変数':'SK.assign Do.put','値の無い変数':'SK.var Do.begin_','ループの前の変数':'SK.assign','欄':'Make.tup','配列の要素':'SK.assign','リスト':'Do.change','enumの中':'Make.alt Make.wrap',
 '外の変数':'EK.closure','&mut引数の先':'Lend.write','クロージャの引数の先':'EK.closure','グローバル':'Root.glob','ノードの欄':'Do.fill'},
'出る道':{
 'なし':'Pick.any Pick.when','return':'SK.return_ Do.ret','fromの結果':'Func.from_','fromに無い物を返す':'Func.from_','&mut引数':'Lend.write','先の関数へ':'EK.call Do.call','クロージャ':'EK.closure','fnの値':'EK.callP Who.val','&fnの引数':'TK.fn','ifやmatchの値':'EK.stmt','break値':'SK.break_ Do.out','?':'EK.try_','let else':'SK.letElse',
 'replaceの値':'Do.swap','分解':'SK.take Pat.both','片付ける関数':'Item.struct','クロージャの本体の値':'EK.closure','if letで受ける':'SK.if_ EK.let_','matchで受ける':'SK.match_','while letで受ける':'SK.while_ EK.let_','ライブラリ':'Library.str.until EK.print name.format'},
'間の事':{
 '何もしない':'','丸ごと書く':'SK.assign Do.put','一部を書く':'SK.assign','足す代入':'SK.assign','別の形にする':'Do.tag','数が減る':'Do.change name.pop name.clear','数が増える':'Do.change name.push','短いリストに替える':'Do.put','replace':'Do.swap name.replace','読む':'Do.look','写す':'Part.take','自分を見る値を入れる':'Do.put','&で貸す':'Do.call','&mutで貸す':'Do.call',
 'クロージャを作る':'EK.closure','ブロックが終わる':'SK.block Do.end_','回が終わる':'Do.turn','渡す':'Part.take','片付く':'Ev.gone','印が終わる':'Prim.back Library.arena.back','印を替える':'Do.put','印が移る':'Do.def_','アリーナを作り直す':'Library.arena.new','番号を変える':'SK.assign'},
'だれが':{
 'その場':'','直の関数':'EK.call Who.fn','先の関数':'EK.call','再帰':'EK.call','渡したクロージャ':'EK.closure','もらったクロージャ':'TK.fn','クロージャの中':'EK.closure','表の関数':'EK.callP','片付ける関数':'Item.struct','nextの関数':'Item.struct','ライブラリ':'Library.mem.copy Library.os.read Prim.outside'},
'いつ':{
 '次の文':'SK.expr','番号の中':'EK.index','後ろの引数':'EK.call','渡した先の中':'Do.call','代入の右':'SK.assign','構造体の値の後ろ':'EK.variant','条件の中':'EK.let_','&&の右':'BinOp.lAnd BinOp.lOr Do.either','二項の右':'EK.bin','printの中':'EK.print'},
'道の形':{
 'まっすぐ':'SK.block','ifの片側':'SK.if_ Do.join','matchの枝':'SK.match_ Pick.tag','whileの次の回':'SK.while_ Do.head','loopとbreak':'SK.loop','continue':'SK.continue_','forの中':'SK.for_','return の手前':'SK.return_ Do.fail'},
'使い方':{
 '読む':'Do.look','番号にする':'EK.index Idx Do.check','長さを見る':'EK.field name.len Do.size','形を見る':'SK.match_ Do.tag','書く':'SK.assign','関数へ':'EK.call','返す':'SK.return_','片付けが使う':'Ev.gone','貸し直す':'EK.addr','回す':'SK.each','比べる':'BinOp.eq','fold':'name.fold','any':'name.any','all':'name.all','find':'name.find','position':'name.position','sum':'name.sum','count':'name.count'},
'数':{'普通':'EK.int Part.num','0':'','1':'','いっぱい':'','いっぱいの1つ外':'','空':'','型の端':'NumE','上限の1つ外':''},
'アリーナ':{'1つ':'Library.arena','印が別のアリーナ':'Library.arena.mark','欄の先が別のアリーナ':'Library.arena.mark'},
'替える名前':{'同じ':'','別の参照ごし':'Do.put Lend.write','ノードの中の参照ごし':'Do.put TK.lent'},
'体':{'鎖のクロージャ':'EK.closure','main':'Func.root','関数':'Item.func','クロージャ':'EK.closure','片付ける関数':'Item.struct'},
}
# cases that no axis needs, and why
OUT={'EK.unsafe_':'書いた人の責任','SK.unsafe_':'書いた人の責任','EK.sizeOf':'数だけ','EK.range':'数だけ','EK.un':'数だけ','EK.mut':'写しの変数と同じ','EK.list':'グローバルの初めの値','TK.ptr':'先は unsafe だけ','Item.const':'数だけ',
 'Pat.name':'名前','Pat.mut':'写しの変数と同じ','BinOp':'&& と || と == のほかは数だけ','UnOp':'数だけ','Do.join':'道の形','Do.point':'印','Item':'','name.min':'数だけ','name.max':'数だけ','name.abs':'数だけ','name.panic':'止まるだけ','name.assert':'止まるだけ','name.print':'読むだけ','Prim.no':'','Prim.room':'ノード','Step.elem':''}
# leaks of found-ja.md: what is not named does not matter
def P(**k): return k
L={
'L1':dict(元='グローバル',見方='ref',しまう所='グローバル',間の事='別の形にする'),'L2':dict(元='グローバル',出る道='なし',間の事='丸ごと書く',だれが='直の関数'),'L3':dict(元='グローバル',間の事='丸ごと書く',だれが='直の関数',使い方='関数へ'),
'L4':dict(歩み='欄',中身='値のあるenum',間の事='丸ごと書く'),'L5、L6':dict(元='グローバル',見方='ref',だれが='渡したクロージャ',間の事='別の形にする'),'L7':dict(元='クロージャの外の変数',見方='ref',だれが='クロージャの中',間の事='別の形にする'),
'L8':dict(元='グローバル',出る道='fnの値',間の事='丸ごと書く'),'L13、L14':dict(見方='ref',だれが='渡したクロージャ',体='クロージャ'),'L15、L16':dict(元='グローバル',しまう所='欄',間の事='&mutで貸す'),'L17':dict(元='グローバル',出る道='return',中身='値のあるenum'),
'B2':dict(中身='bool',見方='ref',使い方='番号にする'),'M20':dict(元='名前の先',見方='ref',体='クロージャ'),'P1':dict(中身='書ける参照',見方='&',出る道='fromの結果',間の事='一部を書く'),'P2':dict(中身='書ける参照',見方='&',だれが='直の関数',間の事='一部を書く'),
'P3':dict(しまう所='クロージャの引数の先',間の事='ブロックが終わる'),'P4':dict(元='&引数の先',見方='for &',間の事='一部を書く'),'P5':dict(元='名前の先',見方='&',出る道='fromの結果',間の事='丸ごと書く'),'P6':dict(見方='鎖 map',間の事='丸ごと書く'),
'P7':dict(見方='鎖 enumerate',中身='値のあるenum',間の事='別の形にする'),'P8':dict(元='グローバル',だれが='表の関数',間の事='丸ごと書く'),'P9':dict(元='ノード',中身='ほかのリスト',見方='[a..b]',間の事='短いリストに替える'),
'P10':dict(歩み='リストの要素',見方='途中の住所',いつ='番号の中',間の事='短いリストに替える'),'P11':dict(歩み='リストの要素',見方='&',いつ='後ろの引数',間の事='短いリストに替える'),'P12':dict(見方='途中の住所',出る道='replaceの値',いつ='番号の中'),
'P13':dict(元='クロージャの外の変数',見方='[a..b]',体='クロージャ',間の事='短いリストに替える'),'P14':dict(元='クロージャの外の変数',見方='&',体='クロージャ',間の事='一部を書く'),'P15':dict(中身='持ち主',間の事='片付く',だれが='片付ける関数'),
'P16':dict(元='グローバル',見方='ref',しまう所='&mut引数の先',出る道='&mut引数',間の事='別の形にする'),'P17':dict(元='グローバル',しまう所='外の変数',出る道='クロージャ',間の事='一部を書く'),'P18':dict(しまう所='&mut引数の先',出る道='先の関数へ'),
'P19':dict(出る道='return',間の事='片付く',だれが='片付ける関数'),'P20':dict(しまう所='グローバル',間の事='別の形にする'),'P21':dict(元='ノード',見方='ref',間の事='別の形にする',だれが='直の関数'),
'L10、M13':dict(中身='持ち主',しまう所='欄',間の事='ブロックが終わる',使い方='片付けが使う'),'L11、L19、L20':dict(中身='持ち主',使い方='片付けが使う',間の事='別の形にする'),'V6':dict(見方='for 値',出る道='return',中身='読む参照'),
'V1b':dict(歩み='参照の先',しまう所='前からある変数',間の事='ブロックが終わる'),'V66':dict(しまう所='グローバル',出る道='クロージャ',体='main'),'V17、V58、V59、V85':dict(しまう所='前からある変数',道の形='loopとbreak',間の事='ブロックが終わる'),
'V12':dict(元='名前の無い値',見方='[a..b]'),'M18、M19、M21〜M23':dict(しまう所='外の変数',出る道='クロージャ',間の事='ブロックが終わる'),'Q1':dict(見方='番地',出る道='ライブラリ',しまう所='グローバル'),'Q2':dict(見方='番地',出る道='return',使い方='書く'),
'Q3':dict(見方='番地',道の形='forの中'),'Q4':dict(しまう所='値の無い変数',道の形='loopとbreak',出る道='return'),'Q5':dict(出る道='break値',体='クロージャ'),'Q6':dict(元='&引数の先',しまう所='グローバル'),'Q7':dict(しまう所='値の無い変数',見方='番地'),
'R1〜R3':dict(元='ノード',しまう所='ノードの欄',間の事='印が終わる'),'R4':dict(中身='印',元='&mut引数の先'),'R5':dict(中身='印',間の事='印を替える',だれが='直の関数'),'R6':dict(元='ノード',見方='[a..b]',間の事='印が終わる'),'R23':dict(出る道='replaceの値',間の事='印が終わる'),
'R25':dict(中身='印',間の事='アリーナを作り直す'),'S1':dict(しまう所='ループの前の変数',間の事='印を替える',道の形='whileの次の回'),'S2':dict(間の事='印が終わる',だれが='表の関数'),'S3':dict(元='ノード',出る道='return',間の事='印が終わる',中身='読む参照'),
'S4':dict(間の事='印が終わる',だれが='渡したクロージャ'),'S5':dict(間の事='印が終わる',だれが='直の関数',使い方='関数へ'),'S6':dict(間の事='印が移る',出る道='return'),'S7':dict(見方='ref',だれが='渡したクロージャ',体='関数'),'S8':dict(間の事='印が移る'),
'S9':dict(元='値の引数',中身='印',出る道='return'),'S10':dict(間の事='印を替える',見方='&mut'),'S11':dict(中身='Shared',しまう所='&mut引数の先',間の事='印が終わる'),'S12':dict(しまう所='ノードの欄',間の事='印が終わる'),'S13':dict(中身='印',しまう所='enumの中'),
'S14':dict(中身='印',間の事='印が終わる',数='上限の1つ外'),
'O1':dict(中身='持ち主',道の形='matchの枝',間の事='片付く'),'O2':dict(中身='持ち主',間の事='渡す',いつ='代入の右',出る道='replaceの値'),'O3':dict(元='グローバル',中身='持ち主'),'O4':dict(中身='持ち主',道の形='loopとbreak',間の事='渡す'),
'O5':dict(中身='持ち主',出る道='?',いつ='後ろの引数'),'O6':dict(中身='持ち主',いつ='&&の右'),'O7':dict(中身='持ち主',見方='ref',出る道='分解'),'O8':dict(中身='持ち主',いつ='後ろの引数',道の形='loopとbreak'),'O9':dict(しまう所='値の無い変数',いつ='&&の右'),
'O10':dict(中身='Option参照',いつ='条件の中',間の事='片付く'),'O11':dict(中身='持ち主',いつ='&&の右',間の事='渡す'),
'C1、C2':dict(見方='範囲の知識',使い方='番号にする',数='0'),'C3':dict(見方='範囲の知識',使い方='長さを見る',数='空'),'C4、C5、C6':dict(見方='範囲の知識',数='型の端'),'C7、C8、C25、G1〜G13':dict(見方='範囲の知識',いつ='二項の右',間の事='番号を変える'),'C24、E3〜E6':dict(見方='範囲の知識',数='型の端'),
'S15':dict(アリーナ='欄の先が別のアリーナ',出る道='while letで受ける',間の事='印が終わる',中身='Shared'),'5':dict(アリーナ='欄の先が別のアリーナ',出る道='if letで受ける',間の事='印が終わる',中身='Shared'),'1':dict(見方='鎖 map',体='鎖のクロージャ',出る道='クロージャの本体の値',間の事='印が終わる'),'2':dict(見方='鎖 map',体='鎖のクロージャ',出る道='クロージャの本体の値',間の事='ブロックが終わる'),
'Q8':dict(見方='鎖 map',体='鎖のクロージャ',出る道='クロージャの本体の値',間の事='ブロックが終わる'),
'3':dict(見方='鎖 map',体='鎖のクロージャ',出る道='クロージャの本体の値',中身='持ち主'),'4':dict(見方='鎖 enumerate',体='鎖のクロージャ',出る道='クロージャの本体の値',中身='構造体'),
}
# pairs that cannot be: (axis, values, axis, values, why); the values of the second are those that may be with the first
CHAIN=['鎖 rev','鎖 enumerate','鎖 zip','鎖 map','鎖 filter','鎖 step_by','鎖 follow']
ONLY=[
('元',['固定の文字列','名前の無い値'],'間の事',['何もしない','丸ごと書く','一部を書く','足す代入','別の形にする','数が減る','数が増える','短いリストに替える','replace','読む','&で貸す','&mutで貸す','クロージャを作る','ブロックが終わる','回が終わる','渡す','片付く','写す','印が終わる','印を替える','印が移る','アリーナを作り直す','番号を変える'],'自分を見る所が無い'),
('間の事',['自分を見る値を入れる'],'見方',['見ない(元を後で使う)','&','&mut','[a..b]','&mut [a..b]','ref','ref mut','for 値','for &','for &mut','鎖 rev','鎖 enumerate','鎖 zip','鎖 map','鎖 filter','鎖 step_by','鎖 follow','next','クロージャが使う','Sharedの写し','途中の住所','番地','値の写し'],'数の知識には、入れる物が無い'),
('見方',['見ない(元を後で使う)'],'しまう所',['しまわない'],'しまう物が無い'),('見方',['見ない(元を後で使う)'],'出る道',['なし'],'出る物が無い'),('見方',['見ない(元を後で使う)'],'歩み',['全体','欄','欄の欄','配列の要素','リストの要素','参照の先'],'1つの物'),
('間の事',['自分を見る値を入れる'],'中身',['値のあるenum','Option参照','読む参照','構造体','ほかのリスト'],'参照を持つ物だけ'),('だれが',['もらったクロージャ'],'元',['グローバル','関数がくれる参照','ノード'],'もらった方から同じ物は、グローバルと、印の間のノードだけ'),
('替える名前',['別の参照ごし'],'元',['変数','値の引数','&mut引数の先','[]mut引数の先','クロージャの外の変数','グローバル'],'もう1つの参照を作れる物'),('替える名前',['ノードの中の参照ごし'],'元',['グローバル'],'ノードから見えるのは、グローバルだけ'),('替える名前',['別の参照ごし','ノードの中の参照ごし'],'間の事',['丸ごと書く','一部を書く','足す代入','別の形にする','数が減る','数が増える','短いリストに替える','replace','読む','写す','自分を見る値を入れる','&で貸す','&mutで貸す','クロージャを作る','片付く'],'替えるか読む時だけ'),
('アリーナ',['印が別のアリーナ','欄の先が別のアリーナ'],'間の事',['何もしない','印が終わる','印を替える','印が移る','アリーナを作り直す'],'印に関わる時だけ'),('アリーナ',['印が別のアリーナ','欄の先が別のアリーナ'],'中身',['Shared','印'],'ノードだけ'),
('元',['固定の文字列'],'中身',['整数'],'文字だけ'),('元',['固定の文字列'],'見方',['[a..b]','for 値','鎖 rev','鎖 enumerate','鎖 zip','鎖 filter','鎖 step_by','鎖 map','途中の住所'],'書けない'),
('元',['グローバル','ノード'],'中身',['整数','bool','数だけのenum','番号だけのenum','値のあるenum','Option参照','読む参照','書ける参照','配列','数のリスト','ほかのリスト','構造体','持ち主','Shared','関数'],'印だけは置けない。ほかのリストは、断るのを確かめるために残す'),
('見方',['ref','ref mut'],'歩み',['enumの中'],'形の中だけ'),('歩み',['enumの中'],'見方',['ref','ref mut','値の写し'],'形の中は名前だけ'),
('見方',['範囲の知識'],'中身',['整数','配列','数のリスト'],'数だけ'),('見方',['範囲の知識'],'しまう所',['しまわない'],'物ではない'),('見方',['途中の住所'],'しまう所',['しまわない'],'名前が無い'),
('見方',['途中の住所'],'いつ',['番号の中','後ろの引数','渡した先の中','代入の右','構造体の値の後ろ','二項の右','printの中'],'次の文には残らない'),('見方',['範囲の知識'],'出る道',['なし','&fnの引数','先の関数へ'],'物ではない'),
('間の事',['数が減る','数が増える','短いリストに替える'],'中身',['数のリスト','ほかのリスト','配列','構造体','値のあるenum','読む参照','整数'],'リストか、その要素'),('間の事',['別の形にする'],'中身',['数だけのenum','番号だけのenum','値のあるenum','Option参照','bool','整数','配列','読む参照','構造体','書ける参照','持ち主'],'enumか、その中か、それを見る物'),
('間の事',['印が終わる','印を替える','印が移る','アリーナを作り直す'],'元',['変数','値の引数','&mut引数の先','ノード','クロージャの外の変数'],'ノードと印だけ'),('間の事',['番号を変える'],'見方',['範囲の知識'],'範囲だけ'),
('しまう所',['&mut引数の先'],'出る道',['&mut引数','先の関数へ','fnの値','&fnの引数','replaceの値','片付ける関数','?'],'引数の先は道と一緒'),('出る道',['&mut引数'],'しまう所',['&mut引数の先'],'同じ'),
('しまう所',['外の変数'],'出る道',['クロージャ','&fnの引数','replaceの値'],'クロージャだけ'),('しまう所',['クロージャの引数の先'],'出る道',['クロージャ','&fnの引数'],'クロージャだけ'),
('しまう所',['しまわない'],'出る道',['if letで受ける','matchで受ける','while letで受ける','なし','&fnの引数','先の関数へ','return','ifやmatchの値','break値','?','ライブラリ'],'置かない道だけ'),
('出る道',['クロージャの本体の値'],'体',['クロージャ','鎖のクロージャ'],'本体があるのはクロージャだけ'),('使い方',['fold','any','all','find','position','sum','count'],'見方',['for 値','鎖 rev','鎖 enumerate','鎖 zip','鎖 map','鎖 filter','鎖 step_by','鎖 follow','next','[a..b]','&','値の写し'],'鎖の終わり'),
('体',['片付ける関数'],'だれが',['その場','直の関数','ライブラリ'],'小さい体'),('中身',['印'],'元',['変数','値の引数','&mut引数の先','クロージャの外の変数','名前の無い値'],'ほかには置けない'),
('中身',['整数','bool','番号だけのenum'],'見方',['見ない(元を後で使う)','&','&mut','ref','ref mut','クロージャが使う','範囲の知識','番地','値の写し','[a..b]','&mut [a..b]','for 値','for &','for &mut','途中の住所','next']+CHAIN,'中に何も無い'),
('中身',['関数'],'見方',['見ない(元を後で使う)','&','&mut','ref','ref mut','クロージャが使う','番地','値の写し','[a..b]','&mut [a..b]','for 値','途中の住所'],'中に何も無い'),
('間の事',['番号を変える'],'しまう所',['しまわない'],'番号は物ではない'),('間の事',['番号を変える'],'出る道',['なし','&fnの引数','先の関数へ'],'番号は物ではない'),
('出る道',['&fnの引数'],'だれが',['直の関数','先の関数','渡したクロージャ','クロージャの中','表の関数'],'渡すクロージャがいる'),
]
def ok(pt):
    for a,va,b,vb,_ in ONLY:
        if pt.get(a) in va and b in pt and pt[b] not in vb: return False
    return True
def whole(pt,r=None):
    # a point that has these values, or None: every way is tried
    dom={a:[v for v in AX[a] if ok({**pt,a:v})] for a in AX if a not in pt}
    def go(pt,dom):
        if not dom: return pt
        a=min(dom,key=lambda a:len(dom[a])); l=dom[a][:]
        if r: r.shuffle(l)
        for v in l:
            d={b:[w for w in dom[b] if ok({a:v,b:w})] for b in dom if b!=a}
            if all(d.values()) and (x:=go({**pt,a:v},d)): return x
        return None
    return go(pt,dom) if all(dom.values()) else None
TRIPLE=[('元','見方','間の事'),('中身','見方','間の事'),('しまう所','出る道','間の事'),('出る道','だれが','間の事'),('いつ','だれが','間の事'),('見方','道の形','間の事'),('体','出る道','間の事'),('アリーナ','出る道','間の事'),('替える名前','見方','間の事'),('替える名前','だれが','間の事'),('使い方','見方','間の事'),('いつ','見方','間の事')]
def main():
    bad=0
    # 1
    used=set(' '.join(v for a in AX.values() for v in a.values()).split())
    cases=[]
    for f in ['Syntax.lean','Base.lean']:
        cur=None
        for l in open(os.path.join(D,f)):
            m=re.match(r'\s*inductive (\w+)',l)
            if m: cur=m[1]
            elif re.match(r'(def|structure|end|theorem|instance|mutual)',l): cur=None if not l.startswith('end') else cur
            if cur in('TK','EK','SK','Item','Pat','Step','Root','Part','View','Make','Who','Do','Pick','Prim','Lend'):
                for c in re.findall(r'(?:^|\s)\| (\w+)',l): cases.append(cur+'.'+c)
    # names that the language knows, but its syntax does not: only the source has them
    names='push pop clear len replace min max abs panic assert print format'.split()
    src=os.environ.get('SRC')
    if src:
        c=open(src+'/src/chain.rs').read()
        for k in('STEPS','ENDS'): names+=re.findall(r'"(\w+)"',re.search(k+r': \[&str; \d+\] = \[(.*?)\]',c)[1])
    cases+=['name.'+n for n in names]
    miss=[c for c in dict.fromkeys(cases) if c not in used and c not in OUT]
    print('cases',len(dict.fromkeys(cases)),'without an axis:',miss)
    # 2
    ids=[]
    for f in [os.path.join(D,'../../verify/notes/found-all-ja.md'),os.path.join(D,'found-ja.md')]:
        if os.path.exists(f):
            for l in open(f):
                m=re.match(r'\| ([A-Z]?\d[^|]*?) \|',l)
                if l.count('|')<7 and 'found-all' in f: continue
                if m and not m[1].startswith('K') and '断りすぎ。' not in l: ids.append(m[1])
    print('leaks written as points',len(L),'| in the files, but not written:',[i for i in ids if i not in L])
    for i,p in L.items():
        for a,v in (p or {}).items():
            if v not in AX[a]: print('?',i,a,v); bad=1
        if p and not ok(p): print('cannot be by ONLY:',i,p); bad=1
    # 3
    A=list(AX); pairs=[(a,x,b,y) for a,b in itertools.combinations(A,2) for x in AX[a] for y in AX[b]]
    good=[p for p in pairs if ok({p[0]:p[1],p[2]:p[3]})]
    tr=[(a,x,b,y,c,z) for a,b,c in TRIPLE for x in AX[a] for y in AX[b] for z in AX[c]]
    gt=[t for t in tr if ok({t[0]:t[1],t[2]:t[3],t[4]:t[5]})]
    print('values',{a:len(v) for a,v in AX.items()}); print('pairs',len(pairs),'can be',len(good)); print('triples',len(tr),'can be',len(gt))
    dead=[t for t in gt if not whole({t[0]:t[1],t[2]:t[3],t[4]:t[5]})]
    print('triples that no point has:',len(dead),dead[:5])
    # greedy: how many points have them all
    if len(sys.argv)>1:
        r=random.Random(1); todo={frozenset([(p[0],p[1]),(p[2],p[3])]) for p in good}|{frozenset([(t[0],t[1]),(t[2],t[3]),(t[4],t[5])]) for t in gt}
        order=list(todo); r.shuffle(order); n=0; dead=0
        by={}
        for t in todo:
            for e in t: by.setdefault(e,set()).add(t)
        for t in order:
            if t not in todo: continue
            best=None
            for _ in range(4):
                pt=dict(t); rest=[a for a in A if a not in pt]; r.shuffle(rest)
                for a in rest:
                    c=[v for v in AX[a] if ok({**pt,a:v})]
                    if not c: pt=None; break
                    it=set(pt.items())
                    pt[a]=max(r.sample(c,min(len(c),6)),key=lambda v:sum(1 for u in by.get((a,v),()) if u in todo and (u-{(a,v)})<=it))
                if pt is None: continue
                s=set(pt.items()); g=[u for k in combos(A) if (u:=frozenset((a,pt[a]) for a in k)) in todo]
                if best is None or len(g)>len(best): best=g
            if best is None: dead+=1; todo.discard(t); continue
            n+=1; todo-=set(best)
        print('points that have all:',n,'cannot be made whole:',dead)
    return bad
def combos(A): return list(itertools.combinations(A,2))+TRIPLE
if __name__=='__main__': sys.exit(main())
