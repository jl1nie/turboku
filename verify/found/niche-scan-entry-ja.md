# bare 比較：入口条件の訂正（2027-01-02）

固定標本800本の最初の比較（Actions 53169548502）は c1_fm @1087 で停止した。新旧とも「受理」、機械 gone 12/12 と表示されたが、コンパイラは拒否し、main/t_ の完全な事象列がない。従来の fullroom-old-all.lean と owned-begin-audit.lean はこの場合 NO_TREE と扱う。実際に owned-begin-audit.lean の既存入口で NO_TREE を確認した。また所有型と配列の変更対象にも該当しなかった。

niche-match-scan.lean だけでこの入口条件が抜けていた。上記の既存条件を追加して、同じ dump で programs=0, missing=1, targets=0, machineRuns=0 を確認。bare の候補自体や Judge/Mean/Base は変更していない。旧/新ともに受理された完全な木で bad/lost があれば停止する。比較は同じ固定標本を最初からやり直す。

注意：過去の Shape/走査変数/代入の標本検査の分母は load 成功数で、完全な木の分母とは異なる可能性がある。最終報告で入口条件を統一した値を別に示す。
