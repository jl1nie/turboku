# 深い look の修正（2027-01-01）

判定 341e4dc: ユーザー提案の onwards、deep が返した非varの touch/looks、必要な場合の aheadAll を追加。3コピーの look は同じ形。verify/lean と verify/run/judge は以前の partial deep の写しで places/aheadAll が無かったため、proof/Ku と同じ bounded helper を追加した。3コピーを Lean4.37.1 でコンパイル確認。Base/Mean/Rust はこの変更では変更なし。

独立回帰12本、各24 seed。旧はpastとfmtの修正後、新は深いlook修正も加えた。direct/struct/copyは旧受理・新拒否、いずれも機械gone24/24。scalar_controlは新旧拒否。before/literal/fmt_safe/fmt_unsignedは両受理、ok24、bad/lost/changed 0。global_alias/fmt_indirect はRust拒否・旧Lean受理・新Lean拒否、changed24。以前の R8/far という分類を訂正。ユーザーが独立検証した8拒否・7受理、320標本で変化無しも報告済み（この12本と区別）。

ユーザー独立分類: Rust拒否25,473本中、理由別と無作為4,037本を検査、Lean受理319本。48 seed で bad/lost/changed 0、3本はok0。341e4dc相当でも319は受理のまま。標本であり全体証明ではない。

旧比較の中断点とログは保存。新比較は旧=深いlook直前（past+fmt修正済み）、新=341e4dc、同じ機械とコンパイラdumpで0から開始。新受理のbad/lostで停止。旧受理→新拒否は機械bad有無で分類、12→96seed見直し。別記録の全受理を保証するものではない。
