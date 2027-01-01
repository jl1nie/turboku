# 判定の3つの直しのまとめ版（2027-01-02）

1. **アリーナを中に持つ値**（`Judge.arenaTy`）: 構造体の欄、入れ子、Option の中にアリーナがある型も、丸ごと書けばアリーナが始め直る。今までの意味は `isArena` という名前で残した。
2. **動いているクロージャ自身の物**（`W.running`、`reachedStep`、`reached`、`holders`）: 呼び出し中に他人が持つ物をたどる時、いま動いているクロージャが自分で持つ物は「他人の物」に数えない。
3. **裸の値と each**（`CheckedLoad.lean` の `loadChecked`）: `loadEachCandidate` の型と `normalizeBareEvents` を、この順に使う。`Load.lean` は輪になるので変えていない。最後の定理は `loadChecked` について述べる。

1と2は Judge の3つの写しに入れた。3は proof/Ku だけで、`verify/lean` と `verify/run/judge` の読み込みは前のまま。

## 確かめた事
- 新しい Judge で、証明のファイルは、空の out から451本全部通る（F の入口の条件の直しを取り込んだ版）。holders を使う4ファイルは新しい形に直し、EventHeldRunning.lean は EventReached.lean に入ったので消した。`arenaTy` を使う証明は、そのまま通った。Review.lean は `.change` の形が古かったので直した。
- arena-inside-examples.txt の22例: 受理して gone の9例は全部拒否。使うだけ、別の欄だけを書く、関係ない構造体の例は受理のまま。2例は木が無い。
- holders-running-examples.txt: good wrap other だけが拒否から受理に変わり、機械は 12/12 で壊れない。壊れる例は全部拒否のまま。
- 標本1,670本（c1 の12ファイルと added-corpus の全ファイルから。木がある物は1,656本、受理は681本、12 seed）: 受理した物の bad と lost は 0。受理から拒否は 0、拒否から受理は 1（もらったクロージャを2段で呼ぶ例。2の直しの狙いどおりで、機械は 12/12）。

- CallLink.lean は消した。`Call.outs` が番号だけだった頃の形のままで、どのファイルも import していなかった。要る補題は今の形（`Ref`）で GPlaces.lean に書き直した。

## 確かめていない事
- 全部のコーパスでの3つ一緒の比較。holders、each、bare の3つは CI 53175155870 が古い Judge で比べていて、アリーナの直しは入っていない。全部かけ直すのは最後。
- combined-candidate-ci.sh などは古い Judge の sha256 を確かめるので、この版ではそのままでは動かない。
- 機械 `Base.write` は、way が空の時だけアリーナのノードを消す。`h.a = …` と `g.h = …` では消さない。判定は断るが、機械は甘い（別に調べる）。
