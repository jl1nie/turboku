# bare の正規化に使う cached open の部品

2027-01-02: EventNicheOpen.lean の5定理を Lean 4.37.1 で検証。全て標準3公理のみ。sorry なし。

- open_single_copy_machine: 機械の単一 .open_ の展開。
- cached_append_find: cache に保存した元の場所から、追加の道だけをたどる。
- cached_append_singleton_variant: AtCore の singleton asked と機械の cache を結ぶ。
- take_copy_gather_names_eq: 非所有型の部分 take のメタデータ取得を既存の gather と結ぶ。
- open_named_copy_core: 非数の copy を open の names 側に移す部品。

これらは正規化案のための部品で、単独で新しい事象全体を証明したものではない。単一 copy を実際の open の局所保存へ接続する定理は未完。Mean の採用も標本比較が終わるまで保留。
