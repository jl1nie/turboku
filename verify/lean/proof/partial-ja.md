# `partial` の書き直し（2027-01-01 朝、途中で止めた所）

**物**: `partial/judge.patch`（proof/Ku/Judge.lean 21:39 の版への差分。当てた物が `partial/Judge.lean`）。`Ku/CallLink.lean`（523行、`sorry` なし。**差分を当てた Judge でだけ通る**）。`partial/CallLink-next.lean` は書きかけ（通らない）。

## 書き直し
- `funsAt` と `deep`: 共通の `onward`（新しい物が出なくなるまで進む）。限りは `places`（場所の数）。届いたら `err`（断る）。
- `follow`: 限りは関数の数+1。届いたら断る。中を `closureOf`、`meanwhile`、`givenBy` に分けた。
- `seenAs`: `ahead`（参照1つ先）、`aheadBy`、`aheadAll` に分けた。
- **比べた結果**: funsAt、deep、follow の限り付きの形は、17,012本で判定も言葉も違い0（限りに届いた物も0）。seenAs の新しい形は、4,543本まで違い0で止めた。`follow` を3つに分けた最後の形は、**まだ比べていない**（組み立ては通る）。残りは再開の後。道具は `partial/tools/pair.sh`。

## 見つけた穴（判定だけ。今のコンパイラは別の理由で断る）
`seenAs` の `d ≥ 3` は、4回先までしか見ていなかった。参照を8つ以上つないだ先に書くと、判定は通し、機械は `gone` で壊れる。例は `partial/eight-deep.txt` の `ref 8`、`ref 9`、`ref 12`。`aheadAll` は終わりまで見るので、直るはず（**まだ動かして確かめていない**）。

## 証明した文（CallLink.lean、公理は標準の3つだけ。後ろの4つは `#print axioms` をまだ掛けていない）
- `tri_seenAs`: 呼ばれた側の場所 `l` が指す物は、全部 `seenAs` の答えのどれかが指す。
- `tri_deep`: 渡した物から変数をたどって着く所は、全部値がある。
- `tri_funsAt`: たどって着く関数は、全部答えの中にある（前提 `TabFuns`: 表の関数の欄が正しい）。
- `Calling.handed`、`tri_call_place`: 機械が引数を入れた所（`enter`）と、上の文がつながる。
- `begins_outs`: 呼ばれた関数の始まりで `Cov.outs` が成り立つ。`outsAt` が `Call.outs` の中身の案。
- 残り: `tri_follow`。文の形は CallLink-next.lean の `Comes`、`Reported`、`Knows`、`Closures`。`tri_closureOf` に誤り2か所（639行と669行）。

## 定義の担当へ
1. **`Cov.stale` は、関数の始まりでは言えない。** 呼ぶ側は、渡した先の古いノードを、呼ばれた側が見た場所（`touch`）についてだけ調べる。「この関数が見る場所なら」という条件が要る。
2. **`Cov.outs` は、クロージャの引数の先では言えない。** 他人のクロージャを呼ぶと、その先が変わる（判定は `calls` に入れて、渡した側に任せている）。`.clo` の引数を外す必要がある。
3. `Tab` と `Cov.outs` は参照だけを言い、関数（`codesOf`）を言っていない。`TabFuns` がその分。
4. `turns` と `owned` も `partial` で、出来事の中で使う。これも要る。

## 「配列の外」を「止まった」と数える所
- `Load.lean` 53〜56行: 長さが `ROOM`（`Mean.lean` 15行、64）を超える配列が1つでもあると `small`。`BaseRead.lean` 103行: 奇数の種は、いつも `small`。`Base.lean` 587行: `small` なら `check` の失敗を「止まった」にする。
- 理由はある: 機械は長い配列を64個に切って持つので、切った先を「壊れた」と言えない。
- 直した形: `ROOM` を600にし、奇数の種も厳しくした（超える物だけ `small`）。4つの種で11,595本まで動かして止めた。**判定が通した2,520本で、`outside` は0**。残りは未確認。総当たりの組は動かしていない。`junk-in-names.txt` の例はこの形で出る。道具は `partial/tools/strict.sh`。
