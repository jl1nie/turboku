# 印とグローバルの案の比べ: 9本のプログラムで、断られるグローバル変数と関数

名前は、判定が「直す」と言う物。断られない所は出ない。

## いまの案（印を戻す時に断る）
```
== 19552-10: fun.vars fun.params fun.span fun.marks known.there gen.f gen.target gen.begin gen.loops gen.tables peep.above peep.below peep.placed peep.begin place.body place.best_u place.best_y place.fixed place.out place.c 
   node/other:  gen.best (node), gen.only_x (node), gen.turns (node), gen.turns its node went with a mark ('t'5), gen.turns its node went with a mark (5, in gen.turn), main (node),
== 19552-14: next.texts fun.vars fun.params fun.span fun.marks looks.looks looks.facts looks.places looks.seen 
   node/other:  syms.names (node),
== 19552-15: say.where next.texts lines.file lines.name sy.shape fr.all fr.newest fr.result check.at check.live check.exits check.back check.starts check.calls check.fails check.failed check.called moves.here moves.funs moves.last_point moves.turns moves.variant moves.queue moves.pointer moves.flags reach.first reach.newest bounds.facts bounds.leave bounds.again bounds.only table 
   node/other:  again (node), bounds.join_to (node), bounds.look (node), bounds.loop_ (node), bounds.stmt (node), bounds.test (node), bounds.visit (node), record (node), string a value on its way leads to a node that went with a mark,
== 19552-16: fun.vars fun.params fun.span fun.marks simp.old inline.out inline.res inline.res2 loops.list loops.top loops.found loops.base loops.pointer loops.index loops.kept 
   node/other:  main (node), write (node),
== 19552-17: fun.vars fun.params fun.span fun.marks 
   node/other:  code.names (node),
== 19552-18: next.texts lex.title 
   node/other:  stmt.cases (node), stmt.cases a mark goes, and what 'binds'3 leads to may lead to a node of its time, stmt.cases its node went with a mark ('v'13),
== 19552-6: sy.table facts.list event.known event.turns walk.owns walk.owners walk.told walk.open walk.it walk.place_of walk.lent_in walk.links 
   node/other:  walk.rest (node),
== 19552-8: next.texts lex.title fr.fun 
   node/other:  heads.types_of (node), value.elements (node),
== 19552-9: fun.vars fun.params fun.span fun.marks out.leave out.on_break out.on_continue out.jumps out.last_jump out.addresses out.last_address out.starts out.last_start out.ahead gen.held gen.written 
   node/other:  main (node),
```

## 3つ目の案（後で使う時に断る。古いノードの欄は、印を戻す時に断る）
```
== 19552-10: fun.marks known.there gen.f gen.target gen.loops gen.tables peep.begin place.best_u place.best_y place.c 
   node/other:  gen.best (node), gen.only_x (node), gen.turns (node), gen.turns its node went with a mark ('t'5), gen.turns its node went with a mark (5, in gen.turn), main (node),
== 19552-14: fun.marks 
   node/other:  syms.names (node),
== 19552-15: say.where lines.file sy.shape check.exits check.back check.starts check.calls check.fails check.failed moves.here moves.variant moves.queue reach.first reach.newest bounds.leave bounds.again 
   node/other:  again (node), bounds.join_to (node), bounds.look (node), bounds.loop_ (node), bounds.stmt (node), bounds.test (node), bounds.visit (node), record (node), string a value on its way leads to a node that went with a mark,
== 19552-16: fun.marks simp.old inline.out inline.res inline.res2 loops.top loops.base loops.index loops.kept 
   node/other:  main (node), write (node),
== 19552-17: fun.marks 
   node/other:  code.names (node),
== 19552-18: lex.title 
   node/other:  stmt.cases (node), stmt.cases its node went with a mark ('v'13), stmt.cases what 'binds'3 leads to may lead to a node that went with a mark,
== 19552-6: sy.table facts.list event.known event.turns walk.owners walk.told walk.open walk.it walk.place_of walk.lent_in walk.links 
   node/other:  walk.rest (node),
== 19552-8: lex.title fr.fun 
   node/other:  heads.types_of (node), value.elements (node),
== 19552-9: fun.marks out.on_break out.on_continue out.jumps out.last_jump out.addresses out.last_address out.starts out.last_start gen.written 
   node/other:  main (node),
```
