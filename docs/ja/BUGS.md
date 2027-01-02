# コンパイラで見つかったバグ

[English](../../BUGS.md)

PR #38 以降に、kuの2つのコンパイラと標準ライブラリで見つかったバグの一覧。全部で153件ある。96件は直しが `main` に入った。残りの57件は `main` ではまだ直っていない。そのうち52件は枝 `all-in-one` で、1件は枝 `eight-rules` で直してあり、4件はどこでもまだ直していない。コンパイラの確かめ方は [TESTING.md](TESTING.md) にある。

2026年12月31日15時30分（日本時間）の状態で、`main` は `03c291e`、`all-in-one` は `a35f40a`。状態は、PR、コミット、バグを探した時の記録から書いた。この一覧のために、例を全部動かし直してはいない。

## 読み方

1行が、1つの原因に当たる。枝の上だけで一時的に起きて、`main` に入らなかった間違いは載せていない。

**版**は、どちらのコンパイラのバグか。`Rust` は `src/`、`ku` は `self/` のコンパイラを指す。ku版だけが74件、Rust版だけが34件、両方が45件。

**v0.2.0** は、その版で起きると確かめたものが「起きる」（26件）、試して起きなかったものが「起きない」。空欄は、試していないか、記録がない。

**見つけ方**は、最初に見つけた方法。

| | 何をしたか | 件数 |
|---|---|---|
| 手 | 規則やソースを読み、破るプログラムを手で書いた | 30 |
| 作業 | 別のものを書いたり直したりしていて、気づいた | 34 |
| 並べて | いくつかの機能の組み合わせを並べて動かした。多くは両方の版で比べた | 54 |
| 乱数 | でたらめに作ったプログラムを動かした | 21 |
| 検査 | 範囲チェック、`ref` の検査、限界のテストに当たった | 5 |
| Lean | 規則をLeanで書くか証明する時に、足りないものがあった | 3 |
| 総当たり | 小さいプログラムを全部作り、Leanの規則の答えと比べた | 5 |
| 記録なし | | 1 |

## まだ直していないもの

| 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|
| 両方 | 1つの関数で9個目からの印（28章）を、数えないまま通す | 並べて |  |
| ku | 使われない関数とグローバルの誤りを、`-c` を付けないと言わない | 作業 |  |
| 両方 | 2つのグローバルが同じ配列を見ていると、片方から書いた時に、もう片方で見ている中身が変わる（メモリは壊れない） | 並べて |  |
| ku | 1つのファイルの65,535行より後ろの誤りで、行番号が0から数え直しになる | 作業 |  |
| Rust | 引数から作った参照を `{ Some(&x[0]) }` のように Option に入れる関数が、呼ぶ側に埋め込まれると、コンパイラが落ちる。間違ったコードになった例は見つかっていない | 乱数 |  |

1つ目は、いま直している。どちらの版も、9個目の印を断るようにする。2つ目は、[CONFORMANCE.md](CONFORMANCE.md) にもある分かっている違いで、いつも言うようにする予定。最後の1つは2027年1月2日に見つけ、枝 `eight-rules` で直した。

### 調べ中

バグかどうかは、まだ分かっていない。値を貸したり見たりする約8,000のプログラムのうち69が、`all-in-one` で片方の版だけに通る。メモリが壊れると分かったものは、いまのところない。

### 残す違い

バグではないので、数に入れていない。何行にもわたる式の誤りで、ku版は同じ式の別の行を指すことがある。誤りが2つあるプログラムで、どちらを先に言うかが違うことがある。後から型の決まる整数を、ku版は1つの関数で8個まで覚え、超えるとそう言って止まる。印の検査が見つけないものは、[LANGUAGE.md](LANGUAGE.md) の28章にある。

## 枝 `all-in-one` だけで直したもの

`main` では、まだ起きる。一部は、枝で新しくなった規則で直した。文の入ったブロックを式の途中に書けなくしたので、そう書いたプログラムは断られる。

### メモリが壊れる

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | 両方 | `c && { s = b[..]; true }` の後で、`c` が偽でも `s` に値があると見なす。値の無いスライスを通して書ける | 並べて |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | Rust | `&&` の後ろで値の一部を取り出すと、そこを通らなくても残りを片付ける | 並べて |  |
| [`04f8f19`](https://github.com/jl1nie/turboku/commit/04f8f19) | ku | `(0, x)` のように型の決まっていない整数があると、別の型の片付け方で片付ける | 総当たり | 起きる |
| [`04f8f19`](https://github.com/jl1nie/turboku/commit/04f8f19) | ku | 型の決まっていない整数の後ろの部分を先に使うと、違う番地を読み書きする。`let w = (1, 7)` の `w.1` が2030になる | 総当たり | 起きる |

### 片付けの間違い（二重、忘れ、片付けた後に使う）

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`17906cc`](https://github.com/jl1nie/turboku/commit/17906cc) | 両方 | `None` で始めた変数をループの中で渡し、`break` で抜けると、二重に片付く | 乱数 |  |
| [`7951cfc`](https://github.com/jl1nie/turboku/commit/7951cfc) | ku | 1つの式で渡した値を、`?` をはさんだ後の部分がもう一度渡せる。二重に片付く | 乱数 |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | `&` で名前を付けた中身を使っている間に、元の値を分けられる。片付けた後に使う | 並べて |  |
| [`59f8e04`](https://github.com/jl1nie/turboku/commit/59f8e04) | ku | 所有する型のグローバルを、初めの値なしで作れる。作っていない値を片付ける | 並べて |  |
| [`47190e3`](https://github.com/jl1nie/turboku/commit/47190e3) | 両方 | `None` で始めた変数に、貸した先やクロージャが入れた値が片付かない | 並べて |  |
| [`17906cc`](https://github.com/jl1nie/turboku/commit/17906cc) | Rust | クロージャの中のループを調べ直すと、その前の文の片付けを忘れる | 乱数 |  |
| [`5878d90`](https://github.com/jl1nie/turboku/commit/5878d90) | ku | `&mut` の名前を通して `replace` で入れた値が片付かない | 乱数 |  |
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | Rust | 引数の途中のブロックを `break` で抜けると、先の引数が片付かない | 並べて |  |
| [`22877d6`](https://github.com/jl1nie/turboku/commit/22877d6) | 両方 | `c && { return; true }` で抜けると、外の変数が片付かない | 並べて |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | ku | `f(&x, { x = None; 1 })` で、`f` が `x` に入れた値が片付かない | 並べて |  |

### コンパイラが止まる、読み違える

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`59f8e04`](https://github.com/jl1nie/turboku/commit/59f8e04) | ku | 後から型の決まった変数を分けると、`ku-borrow` が止まる | 並べて |  |
| [`cbda408`](https://github.com/jl1nie/turboku/commit/cbda408) | ku | `use` していないファイルの型を書くと、`ku-parse` が表の外を読む | 乱数 |  |
| [`cbda408`](https://github.com/jl1nie/turboku/commit/cbda408) | ku | エラーの後に、前の変数の一覧が残る | 乱数 |  |
| [`3d286b9`](https://github.com/jl1nie/turboku/commit/3d286b9) | ku | とても大きい関数の誤りで、理由の代わりに「out of memory」とだけ言う（PR 81から） | 乱数 |  |

### 断るべきものを通す、答えが違う

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | `let q: u8 = ~5 / 5` の答えが、50でなく255になる | 並べて |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | `u8(3) * 300` の300が入らないことを見逃す | 乱数 |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | ku | `v[min(9, 8)]` のような、必ず外れる添字を、動かすまで断らない | 乱数 |  |
| [`129a39f`](https://github.com/jl1nie/turboku/commit/129a39f) | Rust | `v[~5]` や `v[u8(3) + 5]` を、動かすまで断らない | 乱数 |  |
| [`ba90dee`](https://github.com/jl1nie/turboku/commit/ba90dee) | ku | 配列や `Option` を `u16(x)` で数にできる | 並べて |  |
| [`ba90dee`](https://github.com/jl1nie/turboku/commit/ba90dee) | ku | `bool(8)` を通す | 並べて |  |
| [`dbf2536`](https://github.com/jl1nie/turboku/commit/dbf2536) | ku | 値の無い `let a: [2]u8` を通す | 乱数 |  |
| [`dbf2536`](https://github.com/jl1nie/turboku/commit/dbf2536) | Rust | `bool` や `enum` の定数の初めの値に、数を書ける | 並べて |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | 両方 | 定数と同じ名前の変数や引数を、Rust版は通し、ku版は別の値として読むことがある | 並べて |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | 両方 | 定数と同じ名前のバリアントの読み方が、2つの版で違う | 並べて |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | クロージャが変える変数を、同じ呼び出しの別の引数で使える | 乱数 |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | `print` の書式など、小さい誤りをいくつか通す（まとめて1件） | 並べて |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | Rust | `match` の1つの枝に `_ \| _` と書ける | 並べて |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | 値の無い変数を分けられる | 総当たり |  |

### 正しいものを断る

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`dab5191`](https://github.com/jl1nie/turboku/commit/dab5191) | Rust | `let p: *u8 = &x` と型を書くと、`p.*` を断る | 並べて |  |
| [`24d218a`](https://github.com/jl1nie/turboku/commit/24d218a) | 両方 | 構造体を貸して変えると、その中の読むだけのスライスの元まで変わったと見なして断る | 乱数 |  |
| [`4095d0e`](https://github.com/jl1nie/turboku/commit/4095d0e) | 両方 | 空の値を返す関数を2回使うと、同じ物を2度使ったと見なして断る（PR 79から） | 並べて |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | `for t in k` の `t` をしまった後で使うと断る | 並べて |  |
| [`200b6d5`](https://github.com/jl1nie/turboku/commit/200b6d5) | ku | `for p in &s` の中で `s[i].b[0]` を読むと断る | 作業 | 起きる |
| [`fbddce5`](https://github.com/jl1nie/turboku/commit/fbddce5) | ku | クロージャとグローバルのスライスを、一緒に渡すと断る | 並べて |  |
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | ku | `return` の後の、動かない所を断る | 並べて |  |
| [`a6f48f2`](https://github.com/jl1nie/turboku/commit/a6f48f2) | ku | ループの中に `return` や `?` があると、外の変数の中身に付けた名前を、ループの後ろで使えない | 記録なし |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | ku | グローバルの初めの値に、`T([1, 2], 5)` と書くと断る | 作業 |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | Rust | チェーンの中で、クロージャの中のクロージャを断る | 並べて |  |
| [`cf18a38`](https://github.com/jl1nie/turboku/commit/cf18a38) | 両方 | 同じ所に書いた `return` を断る | 並べて |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | `{ }` の後に演算子が続く形を断る | 並べて |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | Rust | 関数の結果の欄を直に使う `f().a` を断る | 作業 |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | 値を持つバリアントを、`match` で括弧なしに書くと断る | 総当たり |  |
| [`cc8fca4`](https://github.com/jl1nie/turboku/commit/cc8fca4) | ku | クロージャの中から外のスライスに書く形の一部で、判定がRust版と違う（261通りのうち33） | 並べて |  |
| [`a70d091`](https://github.com/jl1nie/turboku/commit/a70d091) | ku | `match mk() { B(..) \| A(..) => .. }` で、グローバルが変わると言って断る | 並べて |  |
| [`b01b824`](https://github.com/jl1nie/turboku/commit/b01b824) | ku | `let y = (1, x).0` の後で、`x` を貸すと断る | 並べて |  |
| [`b317afc`](https://github.com/jl1nie/turboku/commit/b317afc) | ku | 番地から作ったスライスを返す関数を、`-c` の時だけ断る | 総当たり |  |

### そのほか

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [`1419a42`](https://github.com/jl1nie/turboku/commit/1419a42) | Rust | `use` を書き忘れた時のエラー文から、理由が分からない | 作業 |  |
| [`fbc1f79`](https://github.com/jl1nie/turboku/commit/fbc1f79) | 両方 | `os.read` と `os.write` に長さ0の場所を渡すと、範囲の外の番地を取る（害は無かった） | 検査 |  |

## `main` に入ったもの

| 直した所 | 版 | 何が起きるか | 見つけ方 | v0.2.0 |
|---|---|---|---|---|
| [#38](https://github.com/jl1nie/turboku/pull/38) | ku | 渡したクロージャがグローバルを変えるのに、見ているスライスを使える | 作業 |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | クロージャが3重になると、ku-parse が配列の外を読む | 検査 |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | `&table[1]` で、ku-borrow が配列の前に書く | 検査 |  |
| [#41](https://github.com/jl1nie/turboku/pull/41) | ku | 失敗した `assert` の文が消える | 作業 |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | ku | 深い入れ子で、段のスタックがその段のメモリに入り込む | 作業 |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | ku | 大きい関数の後に宣言が多いと、木が宣言に重なる | 検査 |  |
| [#45](https://github.com/jl1nie/turboku/pull/45) | Rust | 受け取った関数を呼ぶクロージャが、自分の変数の場所を失う | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | `g[f()]` を断る。`g[f()..]` は、呼んだ後の値を使う | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | 両方 | 添字の計算で変わるローカルのスライスで、番地と長さが別々のものになる | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | `for p in &a[1..]` や `a[1..][0] = 1` を断る | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | 生ポインタの先を、`unsafe` なしで読み書きできる | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | Rust | 定数の中の `sizeof` が小さく出る | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | `[]mut` を `[]` としてしまうのを断る | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | 両方 | `for p in &s` を通して、先に消える配列のスライスをしまえる | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | 両方 | `let p = &a` の後の `p[n]` に、範囲チェックが無い | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | Rust | `g[h()] = 4` を、見ている間の書き換えと数えない | 作業 |  |
| [#46](https://github.com/jl1nie/turboku/pull/46) | ku | お互いを使い合う定数を通す | 作業 |  |
| [#47](https://github.com/jl1nie/turboku/pull/47) | 両方 | 初期値の無い配列のスライスや `enum` がごみを持ち、どこにでも書ける | 手 | 起きる |
| [#47](https://github.com/jl1nie/turboku/pull/47) | ku | その配列の、タプルの中のリストの長さがごみになる | 作業 |  |
| [#47](https://github.com/jl1nie/turboku/pull/47) | ku | リストの配列をクロージャで使うと断る | 作業 |  |
| [#49](https://github.com/jl1nie/turboku/pull/49) | ku | ku-gen2 が、返したメモリをもう一度読む | 検査 |  |
| [#52](https://github.com/jl1nie/turboku/pull/52) | 両方 | 64KBを超える型の大きさが16ビットで回り、別の変数に書く | 手 | 起きる |
| [#52](https://github.com/jl1nie/turboku/pull/52) | ku | `&a[0] + 3000` の先に、`unsafe` なしで書ける | 手 | 起きる |
| [#52](https://github.com/jl1nie/turboku/pull/52) | 両方 | 1つの要素へのポインタに、`p[3000]` と書ける | 作業 | 起きる |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | `for s in n` の `s` が、どこから来たかを忘れる | 手 |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | `let p = &x` を通してしまったスライスを忘れる | 手 |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | Rust | `main` のクロージャが、受け取ったスライスを残せる | 手 |  |
| [#54](https://github.com/jl1nie/turboku/pull/54) | 両方 | `break` と `continue` が、ブロックの終わりと数えられない | 手 | 起きる |
| [#54](https://github.com/jl1nie/turboku/pull/54) | ku | 場所の無い値を切る `f()[..]` を通す | 手 | 起きる |
| [#54](https://github.com/jl1nie/turboku/pull/54) | 両方 | ポインタを通して読む時、そこにしまったものを見ない | 乱数 |  |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | 約60KBを超えるソースで、宣言の位置が16ビットで回る | 作業 | 起きる |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | 引数256個を、0個と数える | 並べて | 起きる |
| [#55](https://github.com/jl1nie/turboku/pull/55) | ku | 257番目のバリアントが、1番目と同じ番号になる | 並べて | 起きる |
| [#56](https://github.com/jl1nie/turboku/pull/56) | 両方 | `s[i / z]` で `z` が0の時、チェックが無い | 手 | 起きる |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | `s[i % s.len]` で `s` が空の時、チェックが無い | 手 | 起きる |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | `x != 32767` の後で、チェックが無い | 手 |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | 差どうしの和が16ビットを超えると、チェックが無い | 手 |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | ku | `t[x / (32767 - y)]` に、チェックが無い | Lean |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | Rust | 比べる式の途中で変わる変数を、変わる前の値で考える | 手 |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | 両方 | 足し算の途中で変わる時も同じ | 手 |  |
| [#56](https://github.com/jl1nie/turboku/pull/56) | Rust | 32ビットの要素の `g[i] += 1` に、チェックが無い | 乱数 | 起きる |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | `drop` の関数がすることを、検査が数えない | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | 表の中にだけ出る関数がすることを、検査が数えない | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | 中身に名前を付けた `enum` を、別の道から変えられる | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | クロージャが、受け取ったスライスを外の変数に残せる | 手 | 起きる |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | クロージャが、動いている間にもう一度呼ばれて変数を変える | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | 引数の先に、その引数自身の配列のスライスをしまえる | 作業 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | `for p in &arr` で回りながら、名前の付いた `enum` を変えられる | 作業 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | ku | クロージャが、捕まえたローカル配列のスライスを返せる | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | ku | ポインタを写した `let q = p` の先を、`unsafe` なしで読める | 作業 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | 正しい書き戻しを断る | 手 |  |
| [#59](https://github.com/jl1nie/turboku/pull/59) | 両方 | 0と1以外になった `bool` を、チェックなしの添字に使う | 手 |  |
| [#61](https://github.com/jl1nie/turboku/pull/61) | 両方 | 番地を渡せるライブラリの関数を、ふつうのファイルから呼べる | 手 | 起きる |
| [#61](https://github.com/jl1nie/turboku/pull/61) | 両方 | `mem.move` が、配列の外に書ける | 手 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `print("{g:5}")` の幅が、`g` の初めの値になる | 乱数 | 起きる |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | 所有型の引数と範囲チェックのある関数で、ku-lower が止まる | 乱数 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | `[]mut` の `.rev()`、`.zip()`、`.step_by()` を断る | 乱数 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | `None` か `Some` を渡す `if` で、コンパイラが止まる | 乱数 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | 切り出しの終わりの式が始まりの変数を変えると、変わった後の値になる | 手 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `for` の範囲で、同じことが起きる | 手 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | `(k..n).rev()` の下の端が、ループの中で変わる | 手 |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | 両方 | `(0..65535).step_by(200)` が、1回も回らない | 手 | 起きる |
| [#62](https://github.com/jl1nie/turboku/pull/62) | 両方 | `zip` のかっこの中で `s` を変えると、変わった後の `s` を使う。ku版は外も読む | 並べて |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | 両方 | `t[{ i = 5; 2 }] += i` が、変わった後の `i` を足す | 並べて | 起きる |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `replace` で、同じことが起きる | 並べて |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | 両方 | `(f()..g()).rev()` が、`f` と `g` を2度呼ぶ | 並べて |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | ku | `(-128..127).step_by(100)` が、ずっと長く回り続ける | 並べて |  |
| [#62](https://github.com/jl1nie/turboku/pull/62) | Rust | 必ず外れる定数の添字 `s[65535]` を、動かすまで断らない | 乱数 | 起きる |
| [#63](https://github.com/jl1nie/turboku/pull/63) | ku | `(250..256).rev()` と `-128..128` を断る | 手 | 起きる |
| [#63](https://github.com/jl1nie/turboku/pull/63) | Rust | 自分で書いた `min` などが、ほかのファイルでも使われる | 作業 |  |
| [#63](https://github.com/jl1nie/turboku/pull/63) | Rust | 1回も回らないチェーンの合計の型が違い、中身も調べない | 作業 |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | `Option<[]mut u8>` に `Some(x[..])` を入れるのを断る | 作業 |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | 型の引数の中で、読むだけのスライスが、書けるスライスになる | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | `&s` で貸すと、同じことが起きる | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | `fold` の値で、同じことが起きる | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | 両方 | グローバルの初めの値で、同じことが起きる | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | スライスのリストを回って、中身を書き換えるのを断る | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | Rust | 同じものを `.rev()` や `.step_by()` で回すと断る | 並べて |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | 宣言の後ろの余計な語を読み飛ばす | 作業 | 起きる |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | 1行に並べた宣言が消える | 作業 |  |
| [#69](https://github.com/jl1nie/turboku/pull/69) | ku | グローバルの `Two("abc", 1)` を断る | 並べて |  |
| [#74](https://github.com/jl1nie/turboku/pull/74) | ku | `match` に同じバリアントを2度書くと、抜けた値を別の型として読む | 並べて | 起きる |
| [#74](https://github.com/jl1nie/turboku/pull/74) | ku | `_` を `Some(p)` の前に書くと、`None` が `Some` の枝に入る | 手 |  |
| [#79](https://github.com/jl1nie/turboku/pull/79) | 両方 | `[]mut` を中に持つ値を、読むために貸すか写すと、「見るだけ」と数え直される。写しから書けるので、どの番地にも書ける | Lean | 起きる |
| [#79](https://github.com/jl1nie/turboku/pull/79) | 両方 | 読むだけの写し `let k: []u8 = s` が、元の `s` を見ていると数えられない | 並べて |  |
| [#79](https://github.com/jl1nie/turboku/pull/79) | Rust | 構造体の引数で、1つの欄を見ている間に別の欄へ書くと断る | 作業 |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | 両方 | `A(f, _) \| B(f, _, _)` で所有する値に名前を付けると、残りを別のバリアントの型で片付ける。どの番地にも書ける | 並べて | 起きない |
| [#81](https://github.com/jl1nie/turboku/pull/81) | ku | クロージャが、外の関数の配列のスライスを引数の先にしまえる。配列が消えた後も残る | 並べて |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | ku | 所有する値の配列を `x[..]` で切れる。クロージャと合わせると、片付けた後の値を使える | 作業 |  |
| [#81](https://github.com/jl1nie/turboku/pull/81) | 両方 | 型引数を通すと、リストに所有する値を入れられる。ku版は二重に片付け、Rust版はコンパイラが止まる | 並べて |  |
| [#82](https://github.com/jl1nie/turboku/pull/82) | 両方 | 読むために貸した先が、中の `[]mut` に書いても、変わったと数えない。どの番地にも書ける | Lean | 起きる |
| [#82](https://github.com/jl1nie/turboku/pull/82) | Rust | `\|` で並べた残りを、メモリの場所でなく順番と型で比べる。PR 81の後も、別の場所を片付けていた | 並べて |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | Rust | `replace(x, ..)` や `s.v = ..` の新しい値の中で、その `x` や `s` を渡せる。メモリの外に書ける | 並べて |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | 両方 | `see(&x, { eat(x); 1 })` で、貸した値を後の引数が渡せる。片付けた後に使う | 並べて |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | 両方 | `two(x, { x = mk(); 1 })` で、渡した変数に後の引数が値を入れ直せる。二重に片付く | 並べて |  |
| [#84](https://github.com/jl1nie/turboku/pull/84) | Rust | ブロックの中で捨てた値が片付かない | 並べて |  |
