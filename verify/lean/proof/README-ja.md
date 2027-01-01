# 証明の作業の置き場所

- `Ku/` を手元の空のフォルダー `lean/` へ写し、`../lean/lean-4.37.1-small.tar.xz`（turboku-lean/lean/ にある物）をその中で開く。`mkdir -p out/Ku`。
- 確かめ方: `bash chk.sh Fits Finds`（1つずつ、先の物から。名前は Ku/ の中のファイル）。初めは順に全部: Num, Syntax, Types, Typed, Base, Mean, Library, Theorems, Judge, NumRight, Cover, Logic, Fits, Ways, Finds, Moves, NumLink, Keep, Shape, Runs, Part, Steps, Kept, Writes, After, Acts, Fitted, Gets, Stores, Put, Gone, Lend, Owner から OwnerTable。足りないと言われた物を先に。
- 共通の定義（Base, Judge, Cover, Logic, Fits, Ways, Finds, Moves）は、スレッド「所有とdrop…」だけが変える。変えたら知らせる。
- 渡す部分は、1つの部分に1つのファイル。`sorry` を消し、`#print axioms` に `sorryAx` が出ない事を確かめてから置く。

| ファイル | 中身 | 書く人 |
|---|---|---|
| NumLink.lean | 数の式と判定のつなぎ。**終わり**（くわしくは num-link-ja.md。前提を2つ足した） | 作り直しの担当 |
| CallLink.lean | 呼び出しの場所のつなぎ。`partial/judge.patch` を当てた Judge で通る。残りは `follow`（partial-ja.md） | 作り直しの担当 |
