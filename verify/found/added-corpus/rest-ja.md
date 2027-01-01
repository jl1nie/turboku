# 残りの形（ユーザー提供、2027-01-02）

rest.txt 3,500例、UTF-8/###区切り/名前重複なしを確認。既存13,662＋172,558に追加し189,720。ユーザー独立検査（5c7bbf0、機械4通り）：受理bad/lost 0。compiler受理・機械bad・Judge拒否 297例の多くはLANGUAGE.md「What gets past the checks」の既知の印の限界、残りunsafe arena再開始。新しいコンパイラ誤りとして数えない。

owned-begin.patchとowned-examples.txt 17例はユーザー提供の初期化修正・回帰。現行の5c7bbf0総当たりの実行コミットは変更しない。Meanの3コピーを直した後は該当型を含む例だけ新旧で再判定と実行を比較する。
