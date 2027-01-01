# Mean の追加検査（第2回、中断報告）

- `Mean.lean` の bool の global 全体読みを `lone` に変換。verify/lean、proof/Ku、verify/run/judge の3コピーを byte 単位で同一にした。
- `Loaded.runs` が持っていた .empty と .begin_ の list 初期値変換を `Mean.machineWhat` に一元化。Load の3コピーともこの関数を使う。既存の変換結果は変えない。
- `EventSettledCheck` は take の型が付かない時に除外し、別の `untypedTakes` で数える。empty-room は `Mean.machineWhat` の結果に対して検査する。prior は収束後の Judge の W で実行。
- Lean 4.37.1 で新旧の独立した native runner を構築。旧版は proof/Ku の 3cb3e7a の Mean の bool 条件、同値な機械列の変換。現行版と同じ入力で old/new の `Judge.solve` の受理・拒絶を比較。以前の global bool 例は通過した。

## 新しい停止理由

`c2_near.txt` の0始まり270番（271例目）「甲 見方=for & 間の事=&mutで貸す いつ=二項の右 使い方=返す 中身=配列 歩み=リストの要素 しまう所=ノードの欄」。[入力](mean-empty-array.ku)。関数 `mkc` と `mkd` の Mean 出来事2:

```
def x0 .empty 2 []
```

`x0 : [..2][3]u8` (Ty.list 2 (Ty.arr 3 Ty.u8))。機械の `Mean.machineWhat` も `def x0 .empty 2 []` となる。要素 `[3]u8` について `D.numbers Defs.deep u = true`、`isNum u = false`。従って、機械が `Base.built .empty` で `.junk` の配列を用意する側に進み、現在の EmptyRoomRule の「ps が空なら isNum u」が不成立。これは Judge の ps の空・非空相違ではなく、数値の集合（配列・構造体）と単一数の区別。元のコンパイラは `! 52: a node would keep a view of 'x', which is gone after the return` で拒絶、Judge も拒絶。安全な受理済みプログラムの破壊とは断定しない。

考えられる方針は、数値配列・数値構造体の空きスロットを、その型の形を持った junk の集合で初期化するか、非単一数には `.none` を用いる規則と型付きメモリ条件を整合させること。現時点でいずれも変更せず停止した。

停止までに独立した5プロセスの比較で通った例数: tab 640、fm 576、new 512、unset 320、near 270、合計2,318例。これらは受理・拒絶の判定結果が同じで、追加検査に不一致なし。次の near 例が上の不一致。全172,558例完走ではない。型が付かない take は各プロセスで別集計した。中断時の最終累積値を出力していなかったため、確実にログに残った各最初の64例（合計320例）の件数は tab=11、fm=0、new=16、unset=64、near=101、合計192。全体件数ではない。次回は停止時も累積件数を出す。

## 残る課題

- Settled は数/bool のローカル変数だけに限定する。World 固定と Live の維持、.empty と begin .list の新しい機械列に対応した証明は今回の停止により未完。未検証の proof 変更はこの commit に入れない。
- 安全な `for q in s` でも隠れた `q$p` が `.ptr` 型になり Shape.ev で拒絶され定理の範囲外になる。今後 Mean と Load で、コンパイラ生成の `Kind.walks` のループ変数だけを `.lent` として扱えるかを調べる。今は修正しない。
- 型が付かない take を除外するのは Shape がその列を拒絶するため。原則は判定の列を検査し、empty-room だけ機械列に対して行う。

再現用: [現行 runner](mean-check-v2-run.lean)、[旧版 runner](mean-check-v2-old.lean)、[比較ドライバ](mean-check-v2.py)、[ビルド](mean-check-v2-build.py)、[停止例の型診断](mean-check-v2-inspect.lean)。`mean-check-minimal.patch` は前回と同じ。現行 runner は `Ku` に proof/Ku を用意して実行し、旧版は同じコピーで bool の条件を 3cb3e7a に戻す。`Mean.machineWhat` をそのまま置いても旧判定の結果に影響しない。停止時には STOP を置く。
