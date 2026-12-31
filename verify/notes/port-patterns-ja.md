# Rust版の判断をku版へ写す: 対応表

2026-12-31。Rust版は枝 `rebuild` の 5d5a765。写し始めてはいない。
見本は `port-patterns/`(7ファイル)。`rebuild` のRust版で訳し、4通りの設定で同じ出力になった。
**実測**と書いた数は測った物、**見積もり**と書いた数は計算だけの物。

## 0. 結論

1. 規則の部分(`own` `origin` `lend` `life` `marks` `views`)は、ほぼ1対1で写せる。使われている形は13種類で、kuの書き方を1つずつ決めた(1章)。
2. 1対1にならないのは12個。10個はRust版の小さい直しで消える(2章)。残る大きい物は `trace` で、入力の木の形が両方の版で違う。
3. **いまの段の分け方のままでは入らない。** `ku-borrow` に全部置くと約44KBになる(見積もり)。木を書く前半を小さい段(約15.5KB、仮に `ku-tree`)に出せば入る。`ku-lower` が約10KB軽くなるので、読み込む量はほぼ同じ(3章)。段を1つ増やすかどうかは、作者に決めてもらう必要がある。
4. 離れないためのテストは2つとも、6809の段を1バイトも増やさずに作れる(5章)。

## 1. 形ごとのkuの書き方

| | Rustの形(使う所) | kuでの書き方(1つだけ) | 見本 |
|---|---|---|---|
| 1 | 値を持つ `enum` と `match`(`Do` `Part` `Of` `Step` など) | 同じ名前の `enum`。何度も指す物は `new unsafe room.take` のノード。`match` に `_` を書かない。足りないとkuでも誤りになる | trace.ku `Do` |
| 2 | `matches!`、`==`(derive) | 全部の場合を書いた小さい関数。`Option<u8>` も `==` では比べられない | place.ku `is_to` `same_root` |
| 3 | 番号で引く `Vec`(`evs`) | `Shared` の固定長の表と個数。あふれたら `too much for one function; split it` | trace.ku `row` |
| 4 | 前から足して前から読む `Vec` | つないだノード。`for x in l.follow(\|x\| x.next)` | trace.ku `Part` |
| 5 | 作ったら変えない `Vec`(`Place.way`)と `clone` | アリーナの中のスライス。`clone` はスライスを写すだけ | place.ku `then` |
| 6 | `HashSet<V>`、`Vec<bool>`、`BTreeSet<usize>` | ビットの並びのノード `bits.Set`(128個まで)。`insert` と `extend` は、増えたかを返す | bits.ku |
| 7 | `HashMap<V, BTreeSet<(..)>>`(`State`) | 順に並べた1本のリスト。同じ物は1つ。`retain` は残す物で作り直す(ほかの状態が同じノードを指すため) | origin.ku `State` |
| 8 | `HashMap<Loan, usize>`(同じ物に同じ番号) | 固定長の表を前から探す。40個まで。あふれたら `too many views at once; split it` | origin.ku `loan` |
| 9 | `HashMap<usize, Vec<Act>>` | 全部を1本のリストに、来た順で。引く時は番号で `filter` | owner.ku `act` |
| 10 | `iter().filter().map().any()` など | 同じ名前のチェーン(`filter` `map` `any` `all` `find` `position` `count`)。`collect` は、新しい入れ物に足すループ。`flat_map` は2重のループ | origin.ku `copied` |
| 11 | `sort_by_key`、`rposition`、`zip` | 並べずに「前の物の次に大きい物」を探すループ。後ろからは `(0..n).rev()` | owner.ku `youngest`、place.ku `last_to` |
| 12 | `&mut self` の構造体、`RefCell` | ファイルの変数。1度に1つだけ動く。再帰する関数は先頭で `mem.deep()` | trace.ku `cur` |
| 13 | `Res<()>` と `?`、`format!` | 誤りは `spot.bad(..)` で次の関数へ飛ぶ(戻らない)。文は `con.write` の並び。言い方の違いは22章で認めている | いまの `self/` |

`std::mem::take` は「写してから `None` を入れる」、`let Some(x) = .. else`、`if let .. && ..`、`while let` は同じ書き方がある。

**写す時に引っかかる所(見本を書いて見つけた物)**
- 関数の中の配列の数は0で始まらない。`vec![0; n]` は0を入れるループまで書く。書き忘れても誤りにならない。
- `own` はkuの語なので、ファイル名にできない。`owner.ku` にする。
- 同じ関数が返した `[]mut` を2つ同時に使うと誤り。だから6はスライスでなくノードにした。
- グローバルのリスト `[..N]T` には整数しか入らない。8は配列と個数で書く。
- 値を持つ `enum` の並びは、`for x in s` では写せない。番号で回す。

## 2. 1対1にならない形

**Rust版を直す案(作り直しの担当に頼む物)。** 受け付けるプログラムと機械語は変わらない見込み。R6だけは、1つの関数で言う誤りの数が減る。

| | いま | 直し |
|---|---|---|
| R1 | `ways` がクロージャの箱(`Box<dyn FnOnce>`)の並びを受け取る。`turn` もクロージャ | `ways` `way` `way_ends` `meet` と、`turn_begins` `turn_ends` に分ける(見本 trace.ku) |
| R2 | `trace` が、式の途中でクロージャの中身をもう一度 `trace` する(`Uses` の「変えるか」を知るため) | 全部の本体を `trace` した後で、`Uses` に書き込む。kuではクロージャが後ろに来るので、この順しかできない |
| R3 | `Step::Field(番号)` が段ごとに並ぶ | 続く欄を1つの `Part(先頭, 終わり)`(バイト)にする。kuの木は欄を番地の差にまとめてしまうため。`overlap` は「範囲が離れているか」になる |
| R4 | 出来事ごとに状態と「後で使う変数」を全部持つ(`has` `live` `after`) | 道が合う所だけに持ち、間は前から計算し直す。「ここで最後に使う」を出来事に書いておく。kuでは全部は持てない |
| R5 | 名前の書き方で種類を見分ける(`.` で始まる、`$p` で終わる、`.m`) | `LVar` に種類の欄を作る |
| R6 | `own` が誤りでも `views` を続け、両方を言う | `own` が誤りなら、そこで次の関数へ。`plan` が途中なので、続けても当てにならない |
| R7 | `n += 1` が `Change` | `n = n + 1` と同じ `Look` と `Put` にする。数なので意味は同じ |
| R8 | `sort_by_key(begun)` | 始まった順の並びを持ち、後ろから見る |
| R9 | `types` の答えを、その場で型から計算する | そのままでよい。ku版は `ku-tree` で同じ関数を計算し、`ku-borrow` には答えを渡す |
| R10 | `moves.rs` に、前の仕事(点と名前を置く)と後の仕事(片付けを書く)がある | `prepare.rs` と `fill.rs` に分ける。写す先の段が違う |

**kuで別の形になる物**

| | 理由 | kuでの形 |
|---|---|---|
| K1 `trace` の `val` `place` `does` | ku-parseは `match`、`for`、分解、`replace` を、もう小さい文に直している | ku-parseが5つの印を残す: `OPEN`(名前を付ける、分解か)、`EACH`、`SWAP`、`TAG`、`CHANGE`(リストの長さ)。`trace.ku` は印から同じ出来事を出す。**出す列は同じ**なので、5章の2で確かめられる |
| K2 `whole`(コピーの警告) | ku版は警告を出さない(22章) | 写さない |

## 3. 写す単位と段

| Rust | ku | 段 | Rustの行 | コード(見積もり) |
|---|---|---|---|---|
| (木を書く。いまの put.ku、trees.ku、image.ku) | 同じ | ku-tree | | 9.5KB |
| `prepare`(moves.rsの前半) | prepare.ku | ku-tree | 約300 | 3KB |
| `types`(全部の関数) | types.ku。`ku-borrow` の types.ku は答えを読むだけ | ku-tree | 109 | 1.1KB |
| `trace`(`ev` `val` `place` `led` `call` `names` `does` ほか) | trace.ku | ku-borrow | 687 | 7.2KB |
| `own`(`join` `conv` `leaves` `ends` `give` `hand` `event` `again` ほか) | owner.ku | ku-borrow | 424 | 4.5KB |
| `origin`(`take` `lend` `behind` `part` `store` `def` `after` `call` ほか) | origin.ku | ku-borrow | 384 | 4KB |
| `lend`(`overlap` `accesses` `uses` `also` `strays` `hit`) | lend.ku | ku-borrow | 215 | 2.3KB |
| `life`(`stay` `stays` `ends` `gives`) | life.ku | ku-borrow | 127 | 1.3KB |
| `marks`(`got` `within` `filled` `makes` `went` `back` `passed` ほか) | marks.ku | ku-borrow | 225 | 2.4KB |
| `views`(`check` `event` `together` `does` `called` `twice` ほか) | views.ku | ku-borrow | 320 | 3.4KB |
| `calls::Flows` に書く側(`late` `over` `past` `gives` `does` `calls`) | facts.ku → calls.ku | ku-borrow | 197の一部 | 1KB |
| `calls`(`reach` `globals` `check`) | calls.ku(いまの looks.ku) | ku-list | 197の残り | 2KB |
| `fill`(moves.rsの後半) | fill.ku | ku-lower | 約220 | 2.5KB |

見積もりは、いまの組の実測(Rust 1行がkuの機械語で約10.5バイト)から。関数の名前は両方で同じにする。

**受け渡す物**

| 間 | 物 |
|---|---|
| ku-parse → ku-tree | いまと同じメモリの写し。K1の印が増える |
| ku-tree → ku-borrow | いまの木のファイル。点(`Point`)、K1の印、型ごとの答え(見る型か、持ち主か、片付ける関数の並び、など。初めて出た時に1回) |
| ku-borrow → ku-lower | 木は同じファイル。別の小さいファイルに、関数ごとの `Act` の並び |
| ku-borrow → ku-list | いまと同じ。ku-listは、要る時だけ動く |

**段の分け方**(空きは、いまの実測からの差し引き。±15%は動く)

| 案 | ku-borrow | ku-lower | 使えるか |
|---|---|---|---|
| いま(実測) | 36.4KB、空き7,096 | 39.3KB、空き4,329 | |
| 全部を ku-borrow に | 約44KB | 約29KB | 入らない |
| `trace` を両方に置き、`own` は ku-lower | 約36KB | 約44KB、空きは0に近い | 線を割る。`own` の結果が `views` より後になる問題も残る |
| **木を書く前半を ku-tree に** | **約33KB、空き約5,500** | **約29KB、空き約14,000** | **入る** |

- ku-treeの分、起動は1回増える。読み込むプログラムの量は約2KB増えるだけ(-O0の合計192KBのうち)。時間は写した後に測る。
- プログラムの数を増やさないなら、前半を `ku-cache`(8.1KB)に入れて2役にできる。起動が1回増えるのは同じで、読む量が約6KB増える。

**いちばん大きい関数の表**(出来事の数は、コンパイラ自身の4,910個の関数で実測)

| 物 | 最大 | 中央値 |
|---|---|---|
| 出来事 | 501(`gen.call`)。255を超えるのは65個の関数だけ | 25 |
| 変数と途中の値 | 227 | |
| 同時に後で使われる変数 | 10 | |
| 貸しの番号 | 32 | |
| 1か所の状態の数 | 44。道が合う所全部でも350 | |

`gen.call` で、出来事の列が約9.8KB(見積もり)。状態は小さい。空きを決めるのは出来事の列なので、`Ev` は1つ10バイト前後に収め、すぐ次に進むだけの道は書かない。

## 4. 新しい書き方に要る変更と、起こす順

| 段 | 変更 |
|---|---|
| ku-lex(form.ku) | ファイル先頭の `unsafe` をやめる。`unsafe { }`(文と値)、`unsafe extern safe fn`、`new unsafe f`、`from unsafe f` |
| ku-decl | `&T` `&mut T` をどこの型にも。グローバルとノードのリストは整数だけ。`unsafe fn` を使えるのは、宣言では `new` と `from` の後ろだけ |
| ku-parse | 参照の名前は番地(`p.*` と書く)。欄と添字だけは自動で先を見る。`unsafe { }` の深さと、要らない `unsafe { }` の誤り。文字列はいつも `[]u8`。参照どうしの `==` は誤り。持ち主のある部分に名前がない時の誤り2種類(`all_named`、`none_left`)。K1の印。`replace` に `&mut` の値 |
| ku-tree | 型だけで決まる誤りは、ここへ移せる(ku-parseの空きは4,130で、線まで34しかない) |

ku-parseは、参照の特別扱いが消える分と増える分があり、差は見積もれていない。増えたら、上のように ku-tree へ移して線を守る。

**起こす順。** `rebuild` の `self/` はもう新しい書き方なので、古いku版では訳せない。最初の組はRust版の `ku kit` で作り、その組で自分を2代作って一致を見る(いまの手順と同じ)。

1. Rust版にR1からR10を入れ、頭を固定する
2. 5章のテスト2つを先に置く
3. ku-lex、ku-decl、ku-parseを新しい書き方に。誤りの判定は古いまま、通る例の出力をRust版と比べる
4. ku-treeを分ける。木のファイルが1バイトも変わらないことを見る
5. `trace.ku`。出来事の列をRust版と比べる
6. `owner.ku` と `fill.ku`。片付けの並びを比べ、ku-lowerの古い `moves.ku` `check.ku` を消す
7. `origin` `lend` `life` `marks` `views` `calls`。古い `walk.ku` `judge.ku` を消す
8. 空き、時間、2代の一致、壊れたプログラムの総当たり

3から7の間は、段が大きすぎて自分を作れない時がある。その間はRust版で作った組で確かめる。

## 5. 写した後に離れないための仕掛け

### 5.1 関数の突き合わせ(`tests/same.rs`)

ソースの文字だけを読むので、段には何も足さない。落ちるのは次の3つ。

1. `src/safe/X.rs` にある関数の名前が、ku版の同じ名前のファイルにない。または、その逆
2. 同じ名前の `enum` の、場合の名前か並びが違う
3. 同じ名前の関数で、触れている `enum` の場合の集まりが違う。数だけでなく名前で比べるので、入れ替わりにも気づく

許す違いは `tests/same.txt` に1行ずつ、「ファイル、関数、理由」で書く。理由のない行と、もう要らなくなった行も落とす。
初めの一覧の見込み: `trace` の木を読む関数(K1)、1章の6から9の入れ物の関数(`bits` など)、`own` と `owner` の名前。

試作は `port-patterns/same.py`。いまのRust版と見本に掛けて、名前の違いと、見本でわざと省いた `Of::Held` を見つけることを確かめた。

### 5.2 途中の値の比較(`tests/events.rs`)

比べる所は3つ: 出来事の列(`trace`)、片付けと印(`own` の結果)、出来事ごとの貸し(`origin`)。

- 書き出しは、テスト専用のプログラム `self/show` に置く。`ku-borrow` の `trace.ku` などを `[deps]` でそのまま使い、`main` だけが違う。`ku kit` には入れない。同じ名前の `main.ku` があっても自分の物が使われることは確かめた
- Rust版は、同じ形で書き出す関数をテストだけから呼ぶ
- 形は1行に1つ。`番号 行 種類 値 >行き先`。変数は関数の中で初めて出た順に番号を振り直すので、番号の付け方の違いは出ない。場所は `v3.2-4.*` のように、バイトの範囲と `*`、要素は `@`
- 入力: 規則の例、`examples/`、`self/` の全部の関数、ランダムなプログラム。普段は変えた所に関わる分だけ、全部はリリースの時

判定が同じでも列が違えば落ちる。最初に違った1行を、両方並べて出す。

## 6. 決めてもらうこと

- **小さい段 `ku-tree` を1つ増やしてよいか。** 前に増やした1つは ku-decl で使ったので、もう1つになる。増やさない場合は、前半を `ku-cache` に入れる。どちらも起動は1回増える
- 作り直しの担当に、R1からR10を頼んでよいか
