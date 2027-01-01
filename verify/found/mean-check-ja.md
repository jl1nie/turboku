# Mean の Settled・take mv・prior・EmptyRoom の検査（中断報告）

2027-01-01、レビューで指定された4条件を統合するため `Ku/EventSettledCheck.lean` と実験用 `MeanScan.lean` を作った。コンパイラの生の E 行ではなく、現在の `Ku.Load.load ... 1` が `Mean.eventsT` から作り Judge.solve が利用する列を対象とする。外部関数・arena primitive は Judge.solve が本体を検査しないので対象外（`.no` かつ本体のある関数だけ）。判定、機械、Cover、verify/run は変更していない。

## 最初に停止した実際の列

例: `表bool-says slice glob` (`c1_tab` の例)、[入力](mean-settled-glob.ku)。`t_` は `.no`、Mean の出来事番号37（0始まり）:

```
def x17 .same [take (glob 9) [] false]
```

- x17 の型は bool、global 9 の型も bool（`rootTy`で確認）。
- 元のソースは `x = gb_`。`var gb_: bool` の全体を読む。
- コンパイラ: `! 40: 'y' may have no value yet`。Judge.solve: refused。これはコンパイラ・判定の受理済みプログラムが壊れる反例ではない。しかし、指定の「数/bool の .same は .num またはローカル変数全体の take に限る」という条件は、実際に生成された Mean 列について偽になる。
- 通常関数についての `settled-def` 不一致が出たので、その場で停止した。全集合の検査は未完。Live の Settled / World の変更はまだ行っていない。

案: (a) global 全体の take を許し、G/H/I で数・bool の global slot に `.junk` が入らない条件を初期値と書込みから維持する（`Typ.full` だけでは `.junk` を排除しない）、または (b) Mean 側で global の数/bool の読みを `.num` に変換する。どちらにするか確認してから進める。

## 検査の準備と再現

1. 通常の dumper.patch を別コピーのコンパイラへ当てる。実験用の [mean-check-minimal.patch](mean-check-minimal.patch) を追加すると、`Load` の mode 1 に必要な typed tree、F の識別子・params・prim は保持し、不要な生の E 行を出さない。
2. 64例のサンプルにおいて、元の完全な dump と軽量 dump の Mean の出来事・型・mine・params・caught・prim・global facts の fingerprint は全件一致した（`MeanScan.lean` の fingerprint モード）。
3. [mean-check-run.lean](mean-check-run.lean) は現在の `flow` をそのまま使う検査用コピー（収束後の実際の W で prior を再検査）。静的条件は `EventSettledCheck`、prior は `EventPriorCheck`。`lean --run mean-check-run.lean <dump>`、または C に訳してネイティブ実行。まず [最初のサンプル診断](mean-check-sample.log) を実施し、上記不一致で停止した。全172,558例の完走とは言わない。

初回試行で `arena.back` / `arena.forget` (`Prim.back`) の内部 open で placeType=none だった2件は、Judge.solve が primitive の本体を検査しないため対象外と確認した。これを除外して再実行したところ、上の実際の `.no` の不一致が出た。今回の停止理由は後者である。

prior の前回の raw 構造候補による実験は新しい Mean 全体検査に置き換えた。旧実験は途中までに不一致0件だったが、全件確認済みとは数えない。
