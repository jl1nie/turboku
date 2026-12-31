# 作り直しで閉じる漏れ(継ぎ足しでは直さない)

コードは 9e74964。どれも両方の版。例を最初のテストに入れる。

1. 値のないまま宣言した変数に、ループの中で初めて持ち主のある値を入れると、見ている先を忘れる。
   `var y: O  loop { y = O(l[..])  break }  return y`。`loop { break 値 }` も同じ。
   原因: ループの前で宣言した変数を「ループの中で作った物」と数えている。例: turboku-lean/own/move/
2. クロージャの中の `return loop { break O(l[..]) }`。
   原因: Rust版の借用の検査が、クロージャの return を見ていない。試した直し: own/move/trial-rust.patch
3. 値のない印の変数をループの前で宣言し、中で `m = mark()` とすると、その回の `Shared` を次の回で使える。
   `var m: Mark  while c() { at(x)  m = mark()  x = cons(x) }`。原因は未調査。例: own/marks/hole-13-mark-of-turn.txt
4. ku版だけ: チェーンの map で作った借りの間に元を変えられる。`for a in (0..2).map(|i| &g) { g = 7 ... }`

1と3は、「値のない変数はどこの物か」を1つの規則にすれば一緒に閉じる見込み。
壊れないが規則と違う: `let k = &mut a` の間に a を読むのを、両方の版が通す。

規則: turboku-lean/small/README-ja.md(借用の5本)、own/lean/Move.lean(受け渡し)。
まだの比較: Move.lean の総当たり、印の残り約7,600個、coverage の約1万600個をku版で。

# 休みに入った時の枝の状態(12月31日 17時)
- all-in-one の頭は 2b3b0b7。上の4(チェーンの map)と、ku版の for とチェーンのポインタの漏れは、ここで閉じた。1から3は残っている
- 空き: ku-parse 4,090(線を6割る)、ku-borrow 7,063、ku-lower 4,329
- 落ちる物: random_flights の種14と101(ku-lower のメモリ)、古い書き方が残るテスト。書き直しの済んだ分は枝 tests-main-args
- 印を付ける所: ku版は1か所。Rust版は for とチェーンのそれぞれの所に残る

5. グローバルかノードの中の、数以外のリスト。`let s = n.l[..]  n.l = fresh()  s[2]` で、`s` がごみのスライスや番地を読む。
   原因: リストを丸ごと写すと、入っていない所のごみまで写る。閉じ方: 数以外のリストをグローバルとノードに置けなくする。
   例と証明: turboku-lean/small/node-examples.txt、Node.lean
   【直し】置けるのは整数だけ。bool もだめ(ごみの bool で範囲チェックが省かれ、配列の外に書ける)。例: turboku-language-review/spec-text/drafts/README-ja.md の最後

6. 値のない変数の番地を取ると、値が入ったことになる。`var e: S  let a = (&e) as usize  e.s[0]` で、`e.s` がごみのスライスを読む。`unsafe` なしで通る。
   v0.2.0(`let a = &e`)にも、main 4db6920 にもある。Rust版で走らせて確かめた。ku版はまだ見ていない。
   原因: moves.rs の TEK::Addr が、番地を取った変数を「値がある」と数える。LANGUAGE.md 5章の3つの例外には、これは入っていない。
   Own.lean では「見る」のにも値が要るので、モデルの通りにすれば断られる。
   作り直しの3段目の `own` では断る。手で直すのは3本(race.ku、bench/abi の2本。先に値を入れる)。
   例: turboku-lean/own/hole-14-address-before-value.txt

7. 片付ける関数が中を変えるのを、その中を見ているビューが知らない。`s = p.v[..]  p = O(&mut a)  s[0]` で、前の `p` の片付けが `s` の先を書き換える。
   v0.2.0、main 4db6920、2b3b0b7 のRust版で走らせて確かめた。ku版はまだ見ていない。いまのライブラリの持ち主の型(File、Child、Mark)では起きない。
   自作の `own struct` が片付けでメモリを返す時は、消えた物を読める。
   見つけ方: 6段目の総当たり(tools/all/owners.py、約15万本)。`rebuild` では閉じた。例: turboku-lean/own/hole-15-drop-of-old.txt
