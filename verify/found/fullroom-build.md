# 全長化比較の再開
基準は d9c9b00542e66d71b54fb2ef1ec944c2ba0051c7。新版コードは 1c6dfd534453503d01fa42161625d2fb0ac1ce91（ドライバの最新は verify-codex-proof の fullroom-check.py）。Lean 4.37.1 / Rust 1.95.0。旧・新の dump の入力も独立させる。新しい G 行の数値リテラルが旧機械の入力に混ざらないようにする。
1. 旧、新を別フォルダへ取得し、verify/lean/proof/Ku をそれぞれ old-scan/Ku と new-scan/Ku にコピー。旧の main は verify/found/empty-shape-old.lean、新の main は fullroom-scan.lean。out/Ku と nat を作成後、LEAN_PATH=out で mean-check-v2-build.py Scan.lean をそれぞれ実行。old-scan/nat/runner と new-scan/nat/runner ができる。
2. 旧、新それぞれのコンパイラソース（verify を除く）を別フォルダにコピー。sed '/^diff .*own_check/,$d' verify/lean/dumper.patch | patch -p1、続いて verify/found/mean-check-minimal.patch を patch -p1、verify/lean/patterns/gen/dump.rs を tests/ にコピー。rs6809 の依存を取得した 74b1c25b8801e1f64dc2ce7b9bbe6fa8d69d376f のローカルパスへ置換して cargo test --release --test dump --no-run。旧/newで異なるバイナリを使用。
3. 新コンパイラ checkout を SCAN_ROOT/ku に置く。SCAN_ROOT、NEW_RUNNER、OLD_RUNNER、OLD_DUMPER を絶対パスで指定して fullroom-check.py runid corpus を実行。START は0始まりの再開行、LIMIT は今回の行数。BATCH=32。全グループで STOP sentinel を共有し、判定、不許可の機械結果、prior 等に不一致が出たら停止。旧の2,318件の empty-only 再検査は完了した。
4. c1 は verify/run/c1_*.txt.xz（11ファイル）、c2 は verify/run/make2.sh で生成する verify/.work/two/c2_{unset,wrap,near}.txt。確認済の範囲は fullroom-checkpoint.json とログに保存。重複しない区間だけ再開する。near の比較は270から開始したため、0–269も最後までの比較に含めるなら別途実行する。
5. bad と lost は集計（bad は理由集合と件数）比較。ok/stop/changed は、旧 Load の判定と同じく、読み込んだ全関数/グローバルの型に64より長い配列・リストがある場合だけ差を許容。ロードされるライブラリ型も含む。旧版のnear.logの machine_equal は実行比較した件数であり、完全一致は machine_equal - machine_changed_long。新ドライバでは machine_checked と machine_equal が別になる。

最新版は fullroom-old-all.lean を旧 main にする（拒絶例も実行し、引数2にseed数を渡せる）。fullroom-check.py は16:53指示で判定受理の bad/lost を許さず、拒絶例の理由差のみ96seedで確認する。旧ポリシーの checkpoint は保存された参考値で、新ポリシーの比較には流用しない。
