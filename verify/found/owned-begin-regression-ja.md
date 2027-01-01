# 所有型の初期化修正 回帰17例

GitHub Actions run 53160980881、12 seed。旧Mean=5c7bbf0、新Mean=bdbe94b、Judgeは同一。

- 13例受理（配列無し対照を含む）、各ok12、bad/lost 0。
- 4例拒否（A option array はcompilerも拒否、B twice、B no value、B ref gone）。
- 旧受理3→新受理13、旧拒否→新受理11、旧受理→新拒否1（B no value: 旧機械ok12、新機械ok1/bad empty11）。B twiceは旧新ともbad empty12、B ref goneは拒否を保持。ユーザーの独立結果と受理/拒否一致。

旧総当たりの残りが終わってから、所有型かつ配列を含む型がある例だけ新旧Meanで再比較する。回帰の17例は全例を実行した。
