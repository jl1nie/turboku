# 自作コンパイラと印: mem.ku の2行と、`unsafe` が要る関数（2027-01-01）

`marks-self-ja.md` の続き。**数はこちらが新しい。** 測ったのは tku、gen2、lower を作る時（-O1 と -O2）。当てた物は手元の写しだけで、`rebuild` は変えていない。

## 1. `mem.take` と `mem.keep`
| 書き方 | 段ごとの空きの増減 | 時間（元 61億5,440万サイクル） |
|---|---|---|
| 頼まれた2行（`arena.take(&mut pool, k)`、`arena.keep(&mut pool, k)`） | lex -81、decl と parse -79、borrow と lower -86、opt と gen2 -117、gen -122 | +1.8% |
| 同じで、自分の「足りない」の文を捨てる | -57 から -107 | +0.6% |
| **`mem` に自分の印を持たせる**（`own struct Mark { was: usize } drop back from unsafe take` と `Kept`） | **lex 0、decl と parse +49、borrow +82、lower +104、opt +79、gen +72、gen2 +96** | **-0.3%** |

**すすめるのは3つ目**（+20行、-17行。`marks-self/ownm.patch`）。`arena.back` と `arena.stay` を呼ぶ value.ku、stmt.ku、gen.ku は、名前だけ替わる。
判定で、頼まれた2行と同じ結果になる（walk.rest と、文字を読む `string` が通る）。ただし、判定に1つ直しが要る: 印がアリーナへのポインタも別の印も持たない時は、アリーナは1つだけ、と読む。`Base.lean` の機械は、もうそうしている。直しは `marks-self/judge/two-changes.patch` の `onlyArena`（19時28分の `Judge.lean` への差分。もう1つの `free` は、今の `Judge.lean` に別の形で入っている）。

## 2. `unsafe` が要る16の関数
**6つは、数行で消える。** 空きは減らない。`marks-self/six.patch`（上の3つ目に重ねる）。

| 関数 | 書き換え |
|---|---|
| list の syms.names | 前の章の3つ目と `marks = None` |
| pack の code.names | 変数の節を、変数と一緒に作る。`fun.function` でいつも `marks = None`（+9行、-8行） |
| lower の bounds.look、loop_、stmt、visit | 調べた事に、変数をノードでなく番号で持つ。番号からノードへは、`unsafe` の1行の関数1つ（+47行、-44行） |

残る10: gen2 の gen.best、gen.turns、main、gen の main、opt の main と write、lower の again と record、decl の heads.types_of と value.elements。`unsafe` と1行の理由を付ける。
おまけ: stmt.cases、check.turns、check.arms、check.maybe は、印を取ると通る（+2行、-6行）。gen.only_x は、gen.best が `unsafe` になれば通る。

全部当てた時（+75行、-72行）: 空き decl と parse +80、borrow +82、lower +114、opt +65、gen +53、gen2 +111。時間 -0.4%。出来るプログラムは tku +1と+7、gen2 -62と-46、lower -4と-9、parse と decl +4 バイト。
`compiles_itself` は 2b3b0b7 で動かした（2757de0 は自作コンパイラがまだ新しい書き方でないので動かない）。**当てた物は通る。** 当てない元は、`limits` が7段で落ちる（要るのは8より上。当てると9）。
