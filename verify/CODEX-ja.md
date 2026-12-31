# 総当たりの続きを引き受ける人へ

## 目的
Leanで書いた借用の判定が、メモリの壊れるプログラムを1本も通さない事を、機械で作った大量の例で確かめる。

- **判定**（`Judge`）は、プログラムを通すか断るかを決める規則。言語の定義になる。
- **機械**（`Base`）は、同じプログラムを1歩ずつ動かし、消えた物を読むなど、メモリが壊れた時に `bad` と言うモデル。
- **総当たり**は、例を両方にかけて「判定が通すのに、機械が壊れる」物を探す。0が2回続けば終わり。証明とは別の作業で、証明の代わりではない。

## 用意
要る物: Lean 4.37.1、Rust（cargo）、Cコンパイラ（`cc`）、git、python3、patch、xz。Leanの追加の部品（Mathlib など）は要らない。

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- --default-toolchain leanprover/lean4:v4.37.1
bash verify/run/setup.sh
```

`setup.sh` は、`verify/.work/` に2つを作る。
1. コンパイラの写しに `verify/lean/dumper.patch` を当て、判定に渡す物を書き出す道具（`dump`）と、エミュレーターで動かす道具（`emu`）を作る。元のソースは変えない。
2. `verify/run/judge/` のLeanのソースから、判定と機械（`nat/judge`）を作る。

最後に `ready:` と出れば動く。1組で確かめる:

```
mkdir -p verify/.work/one
xz -dkc verify/run/c1_tab.txt.xz > verify/.work/one/tab.txt
bash verify/run/count.sh verify/.work/one/tab.txt
```

次の行が出れば正しい（4コアで約25秒）。

```
{'programs': 933, 'refused': 621, 'refused, breaks': 465, 'refused, value': 25, 'taken': 170, 'fine': 170, 'no tree': 142}
```

## 仕事
`count.sh` は2,500本ずつに分け、済んだ所を飛ばす。止めても、同じ命令で続きから始まる。4コアで、約9,000本に5分ほどだった。1回の分け方で、ディスクに約2GB、メモリに数GBを使う。足りなければ `PART=1000`、コアの数は `JOBS=8` のように変える。

### 1. 1回目の残り
済んだのは57,306本で、判定が通してメモリが壊れる物は0（`lean/count1-ja.md`、1本ごとの結果は `run/count1-results/`）。残りは次の2つ。

```
cd verify/.work && mkdir -p first && for g in g1 g2 g3; do xz -dkc ../run/c1_$g.txt.xz > first/$g.txt; done
bash ../run/count.sh first/g1.txt first/g2.txt first/g3.txt          # 26,966本。まだ数えていない
for g in fm pp g0; do xz -dkc ../run/c1_$g.txt.xz > first/$g.txt; done
bash ../run/count.sh first/fm.txt first/pp.txt first/g0.txt          # 27,402本。下の「長い配列」の直しで、かけ直す
```

### 2. 2回目
新しい値と軸を足した例。1回目が0の時だけ始める。

```
bash verify/run/make2.sh
bash verify/run/count.sh verify/.work/two/c2_unset.txt verify/.work/two/c2_wrap.txt verify/.work/two/c2_near.txt
```

| ファイル | 本数 | 新しい所 |
|---|---|---|
| `c2_unset` | 2,094 | 値を入れていない配列の要素（組47） |
| `c2_wrap` | 37,876 | 1回目の例の `main` を、ループ、クロージャ、2回呼ぶ関数、片付けなど8通りで包む |
| `c2_near` | 48,316 | 3つ組の、残りの軸を混ぜた物（種7） |

自分で軸を足すなら、`lean/patterns-ja.md`（設計）を読み、`lean/patterns/gen/more.py` に組48として書く。前に見落とした物は、どれも「その値が軸に無かった」か「4つ以上の軸が一緒の時だけ出る」物だった。

### 3. 終わり
2回とも0なら終わり。1つでも見つかれば、判定が直った後で、1回目の最初から数え直す。

### 4. モデルを使わない確かめ（できれば）
```
python3 verify/run/pair.py FILE.j FILE
```
「後で見る（甲）」と「前に見る（乙）」を両方エミュレーターで動かし、出る文字が違う組を `.work/tmp/pr.*.bad` に書く。判定と機械が同じように間違っていても分かる。`print` が中で値を書き換える件（P23）は、これだけで見つかった。元がノードの物、番号を変える物、元を後で使う物は、違って正しい。

## 数え方
`count.sh` の最後に出る行の読み方。

| 言葉 | 意味 | 扱い |
|---|---|---|
| **`LEAK`** | **判定が通すのに、メモリが壊れるか、片付けを忘れる** | **本命。0を目指す数はこれだけ** |
| `value only` | 判定が通し、見ている値だけが替わる | 別に数える。知っている物は下 |
| `never to its end` | 判定が通すが、機械が1度も最後まで行かない | 0の数に入れない。種類ごとに本数を書く。`panic`、終わらない `loop`、範囲の外で正しく止まる例が多い |
| `no tree` | 型の検査で止まり、木が無い | 例の書き方が悪い。数に入れない |
| `not run` | 道具が途中で落ちた | かけ直す |
| `refused, breaks` | 断って正しい | |
| `refused` のうち機械が壊れない物 | 断りすぎかもしれない | 数えなくてよい |

`LEAK` の行の `compiler too` は、2757de0 のコンパイラも通す物。コンパイラには知っている漏れがあるので、判定の側だけを見る。

**知っている物（新しい発見に数えない）**
- `c2_unset` の `LEAK [empty]` と `LEAK [shape]`: 要素が enum の時、機械の始まりの値が本物とずれている（`lean/machine-gaps.txt` のス）。5本に1本を試した見積もりで、約150本。
- `LEAK [outside]` で、名前がパターン（`let P(c, d) = ps[0]`）で付き、元が値を入れていない数の時: 機械が、聞くたびに違う数にする（`lean/proof/junk-in-names.txt`）。
- `LEAK [outside]` で、64個より長い配列を番号で直に読む時: 機械は64個までしか持たないので、壊れたように見える。番号が本当の長さの中なら、壊れていない。
- `value only`: ライブラリの部屋を見る形（`lean/judge-diff.txt` の通しすぎ13）。グローバルやノードにしまった見方（P20、P21）。

**長い配列の直し:** 前の道具は、64個より長い配列が1つでもあると、範囲の外の読みを「壊れた」でなく「止まった」に数えていた（`Load.lean` の `small`。ほとんどの例は `var room: [400]u8` を持つ）。`run/judge/Load.lean` では、`small` を切ってある。`BaseRead.lean` の `runs` は、奇数の種だけ `small` のままにしてある。長さの分からないスライスの先へ進むのは、`small` の時だけなので、全部切ると、多くの例が途中で止まり、何も確かめられなくなる（1組で試して確かめた）。偶数の種が「壊れた」を見つけ、奇数の種が先まで進む。

## 見つけた時
1. 壊れる理由が残る所まで、例を小さくする（目安は15行）。`printf '### 名前\n…' > a.txt` と `count.sh a.txt` で、1つずつ確かめられる。
2. 上の「知っている物」と `lean/judge-diff.txt`、`lean/review-ja.md` に無い事を見る。
3. `verify/found/` に、1つ1ファイルで置く。中身: 例、判定の答え、機械の答え、2757de0 の答え、どの組から出たか、似た形で断る例。
4. **判定やモデルは直さない。** 直すのは定義の担当。

結果の数は `verify/found/count-ja.md` に、版（この枝のコミット）、組、本数、上の表の数で書く。

## しない事
- `verify/lean/`（判定、機械、定理、証明）と `verify/run/judge/` を変えない。例を作る道具 `verify/lean/patterns/gen/` に組を足すのはよい。
- `src/`、`lib/`、`self/` を変えない。リポジトリの全テストを流さない。
- `main`、`rebuild`、`verify-lean` へ push しない。push は `verify-codex` という枝へ。
- 「kuが安全だと証明した」と書かない。総当たりが0でも、見つからなかったと言えるだけ。モデルが省く物は `lean/patterns-ja.md` の節7にある。
