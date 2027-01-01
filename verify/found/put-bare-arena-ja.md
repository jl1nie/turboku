# bare variable arena put の残り

EventPutBareArenaOrder.lean に mine 変数への put の判定順が gets → countsAs → anew → says であることを、実際の wholePutRest/wholePutTail に対して証明した。個別ビルド成功、sorryAxなし。

既存 existing_set_core は BaseExistingSlot.arena の NoArenaAt（既存の arena 物が一つも無い）を要求し、Wr.lasts に使う。arena の再初期化には一般に成立しない。仮想 reset を先に行って NoLiveArenaAt にすることはできるが、判定側は gets が先で、reset 直後に元の Fact がそのまま成り立つとは限らない。よって NoArenaAt を新しい Site に要求したり、元の Fact の保存を仮定して済みに数えない。H の anew と gets の合成（又は殺さない仮想更新、その後の実際の kill と等置）が必要。既存ファイル・Site を変更せずにここまで記録する。
