# 印を戻す関数の表（固めた判定で）

判定: 印を戻した後、グローバルや変数に残った物は、入れ直す前に使う所で断る。前からあるノードの欄に残りうる時は、印を戻す所で断る。
「mem.ku の2行」は、`mem.take` と `mem.keep` が端を自分で動かす代わりに `arena.take(&mut pool, k)`、`arena.keep(&mut pool, k)` を呼ぶ形。これで、判定が2つの端を区別できる。大きさと速さは測っていない。

## 1. そのまま通る（mem.ku の2行の後）: 4つ
| 関数 | 前の理由 |
|---|---|
| lower `string` | 返すノードは上の端、印は下の端。端の区別がつくと通る |
| lower `check.function` | 2行の前から通る（後で使う時に断る形にしたため） |
| borrow `walk.rest` | 端の区別 |
| gen2 `gen.only_x` | 端の区別 |

## 2. グローバルを入れ直せば通る: 3つ
| 関数 | 入れ直す物 |
|---|---|
| lower `check.turns` | fails failed |
| lower `check.arms`、`check.maybe` | exits back starts calls fails failed |

## 3. 書き換えが要る: 1つ
| 関数 | 書き換え |
|---|---|
| parse `stmt.cases` | 印を消す（marks-self-ja.md の3行減）。印を残すなら `unsafe` |

## 4. `unsafe` が要る（前からあるノードへ残らない事を、書く人が約束する）: 16
| 関数 | 判定が分からない理由 | 本当に残るか（marks-self-ja.md） |
|---|---|---|
| gen2 `gen.best`、`gen.turns` | 前からある命令の `next` に入れる | 残る。すぐ後で切る |
| gen2 `main`、gen `main`、list `syms.names`、pack `code.names`、opt `main`、opt `write` | `fun.function` が、`unsafe` で作った表 `life` から取り出したノードに入れる。取り出したノードが新しい事は分からない。opt と gen と gen2 は、ほかに、木や命令の列を書き換える自分の所もある | 残らない |
| lower `again`、`record`、`bounds.look`、`bounds.loop_`、`bounds.stmt`、`bounds.visit` | 状態の表の要素に入れる（bounds.loop_ と bounds.turns_with の2か所） | 残らない |
| decl `heads.types_of`、`value.elements` | ノードの型を `unsafe` で読み替えた後は、新しいかどうかが分からない | 残らない |

`unsafe` の約束に「戻した後、その時のノードへつながる物を、入れ直す前に使わない」も入れれば、4の関数のグローバルの入れ直しは要らない。

## 範囲のチェック
コンパイラが省いて、判定が省けないと言う所は8つ: tku `options.load` 2、`paths.join` 3、`side.learn` 2、`main` 1。断るのではなく、コンパイラがそこのチェックを残せばよい。逆に、判定だけが省ける所は約400。
