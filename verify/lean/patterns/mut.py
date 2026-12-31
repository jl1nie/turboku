# mut.py: puts a switch at each place where the compiler decides something, in the counting copy only
import re
T={}
def r(f,a,b,n=None,what=None,c=1):
    p='src/'+f; s=open(p).read(); assert s.count(a)>=1,(f,a); assert c==0 or s.count(a)==c,(f,a,s.count(a))
    open(p,'w').write(s.replace(a,b))
    if n: T[n]=what
O='crate::cnt::off'
L='safe/lend.rs'; V='safe/views.rs'; F='safe/life.rs'; G='safe/origin.rs'; C='safe/calls.rs'; M='safe/marks.rs'; W='safe/own.rs'
r(L,"overlap(p, a) => {",f"overlap(p, a) && !{O}(if a.stray {{ 4 }} else if !a.change {{ 2 }} else if *c == May::Change {{ 3 }} else {{ 1 }}) => {{")
T.update({1:'見ている間に変える',2:'書くために貸している間に読む',3:'書くために貸している間に変える',4:'確かでない書き込みで、enumの中の名前'})
r(L,"if let Root::Global(g) = a.spot.root {\n                        let text",f"if let Root::Global(g) = a.spot.root && !{O}(5) {{\n                        let text",5,'関数がくれた物が、グローバルを見ているかもしれない')
r(V,"&& let Some(h) = s.get(t)\n            {\n                self.hit",f"&& let Some(h) = s.get(t) && !{O}(6)\n            {{\n                self.hit",6,'入れる値が、入れる場所を見ている')
r(V,"&& i != j && let Some(h) = s.get(w) {",f"&& i != j && let Some(h) = s.get(w) && !{O}(7) {{",7,'クロージャの中で、変える物と見る物')
r(V,"&& who.contains(&c) {",f"&& who.contains(&c) && !{O}(8) {{",8,'同じ関数が、書ける参照を2度くれる')
r(V,"if matches!(of, Of::Given(_)) || matches!(of, Of::Place(Spot { root: Root::Global(_), .. })) {",f"if (matches!(of, Of::Given(_)) || matches!(of, Of::Place(Spot {{ root: Root::Global(_), .. }}))) && !{O}(if name {{ 9 }} else {{ 10 }}) {{",9,'呼び出しがグローバルを変える間に、後で使う参照')
T[10]='呼び出しに渡す参照と、その関数が変えるグローバル'
r(V,"Root::Global(_) => w.does(self.id, &Of::Place(a.spot.clone()), a.change, a.deep),",f"Root::Global(_) => if !{O}(if a.change {{ 11 }} else {{ 12 }}) {{ w.does(self.id, &Of::Place(a.spot.clone()), a.change, a.deep) }},",11,'関数がグローバルを名前で変える')
T[12]='関数がグローバルを名前で読む'
r(V,"!matches!(of, Of::Caller(..) | Of::Stays | Of::Raw | Of::Held(..)) {",f"!matches!(of, Of::Caller(..) | Of::Stays | Of::Raw | Of::Held(..)) && !{O}(13) {{",13,'関数がグローバルを参照ごしに変える、読む')
r(V,"Root::Global(_) if a.stray => w.stray(self.id, a.spot.clone()),",f"Root::Global(_) if a.stray => if !{O}(14) {{ w.stray(self.id, a.spot.clone()) }},",14,'関数の、確かでない書き込み')
r(L,"Do::Swap(_, p, _) => vec![self.access(p, true, true)],",f"Do::Swap(_, p, _) => if {O}(15) {{ vec![] }} else {{ vec![self.access(p, true, true)] }},",15,'replaceは変える')
r(L,"Do::Put(p, _) | Do::Change(p) => vec![self.access(p, true, false)],",f"Do::Put(p, _) => if {O}(16) {{ vec![] }} else {{ vec![self.access(p, true, false)] }},\n            Do::Change(p) => if {O}(17) {{ vec![] }} else {{ vec![self.access(p, true, false)] }},",16,'代入は変える')
T[17]='リストの数を変えると、全部変わる'
r(L,"Do::Look(p, deep) => vec![self.access(p, false, *deep)],",f"Do::Look(p, deep) => if {O}(18) {{ vec![] }} else {{ vec![self.access(p, false, *deep)] }},",18,'読むのは見ること')
r(L,"Do::Tag(p) => vec![self.access(p, false, false)],",f"Do::Tag(p) => if {O}(19) {{ vec![] }} else {{ vec![self.access(p, false, false)] }},",19,'形を調べるのは見ること')
r(L,"names.iter().filter_map(|(v, p)| self.access_of(p, *v)).chain([all]).collect()",f"if {O}(20) {{ return vec![] }}\n                names.iter().filter_map(|(v, p)| self.access_of(p, *v)).chain([all]).collect()",20,'パターンで分けるのは見ること')
r(L,"None => self.access(p, self.f.cx.moves(&p.ty), true),",f"None => self.access(p, self.f.cx.moves(&p.ty) && !{O}(21), true),",21,'渡すのは変えること')
r(L,"Part::Lend(p, change) | Part::Uses(p, change) => Some(self.access(p, *change, true)),",f"Part::Lend(p, change) => Some(self.access(p, *change && !{O}(22), true)),\n            Part::Uses(p, change) => Some(self.access(p, *change && !{O}(23), true)),",22,'書くために貸すのは変えること')
T[23]='クロージャが変える物は、作る時に変えること'
r(V,"let more = self.also(&all[i], s);",f"let more = if {O}(24) {{ vec![] }} else {{ self.also(&all[i], s) }};",24,'名前の無い参照ごしの事は、元の場所の事')
r(V,"let more = self.strays(&all[i], s);",f"let more = self.strays(&all[i], s);\n            let more = if !more.is_empty() && {O}(25) {{ vec![] }} else {{ more }};",25,'確かでない書き込みは、同じ型のenum全部')
r(L,"a.deep || !rest.contains(&Step::To)",f"a.deep && !(rest.contains(&Step::To) && {O}(26)) || !rest.contains(&Step::To)",26,'奥まで読む、変える')
r(V,"later.iter().for_each(|z| self.hit(&a, &self.name(*z), &s[z], line))",f"if !{O}(27) {{ later.iter().for_each(|z| self.hit(&a, &self.name(*z), &s[z], line)) }}",27,'片付けは、中を変える')
r(V,"by.into_iter().for_each(|d| self.called(",f"by.into_iter().filter(|_| !{O}(28)).for_each(|d| self.called(",28,'片付ける関数がグローバルにする事')
r(V,"self.ends(&gone[..i], &self.name(*v), h);",f"if !{O}(29) {{ self.ends(&gone[..i], &self.name(*v), h); }}",29,'先に片付いた物を、後の片付けが見る')
r(V,"self.ends(&young, &self.name(*v), h)",f"if !{O}(30) {{ self.ends(&young, &self.name(*v), h) }}",30,'終わった変数を、片付けが見る')
r(F,"                    if bad {",f"                    if bad && !{O}(31) {{",31,'クロージャが、外の変数に中の物の参照をしまう')
r(F,"let Root::Var(x) = p.root => self.tell(line, format!(\"{place} would",f"let Root::Var(x) = p.root && !{O}(32) => self.tell(line, format!(\"{{place}} would",32,'外へしまう参照が、自分の変数を見ている')
r(F,"&& (self.o.level > 0 || !self.main()) => {",f"&& (self.o.level > 0 || !self.main()) && !{O}(33) => {{",33,'外へしまう参照が、ほかの引数の先を見ている')
r(F,"                && of.contains(&v)\n",f"                && of.contains(&v) && !{O}(34)\n",34,'終わった変数を見ている物を、後で使う')
r(F,"Root::Var(x) if p.far == 0 && self.mine(x) => self",f"Root::Var(x) if p.far == 0 && self.mine(x) && !{O}(35) => self",35,'結果が、自分の変数を見ている')
r(F,"&& !from.contains(x) => self",f"&& !from.contains(x) && !{O}(36) => self",36,'結果が、fromに無い引数を見ている')
r(F,"Root::Global(_) => self.flows().gives(self.id, of),",f"Root::Global(_) => if !{O}(37) {{ self.flows().gives(self.id, of) }},",37,'結果が、グローバルを見ている')
r(F,"Of::Given(_) | Of::Stays | Of::Raw => self.flows().gives(self.id, of),",f"Of::Given(_) | Of::Stays | Of::Raw => if !{O}(38) {{ self.flows().gives(self.id, of) }},",38,'結果が、別の関数の結果を見ている')
# what everybody looks at
r(G,"        let mut out: Has = self.take(s, p).into_iter()",f"        let mut out: Has = self.take(s, p).into_iter().filter(|l| !{O}(39) || l.1 == 0 && false)",39,'借りた物の中にある参照も、付いてくる')
r(G,"        if !spot.more {\n            out.insert",f"        if !spot.more && !{O}(40) {{\n            out.insert",40,'借りた場所そのもの')
r(G,"            for (l, c) in there {\n",f"            for (l, c) in there {{\n                if {O}(41) {{ continue }}\n",41,'参照の先を借りると、その参照の元も見ている')
r(G,"        let new = s.get(&t).cloned().unwrap_or_default();\n        let n = self.ways(p).len();",f"        let new = s.get(&t).cloned().unwrap_or_default();\n        if !new.is_empty() && {O}(42) {{ return }}\n        let n = self.ways(p).len();",42,'欄や要素にしまった参照')
r(G,"            if let Of::Place(Spot { root: Root::Var(w), far, .. }) = &self.loans[l].of {\n",f"            if let Of::Place(Spot {{ root: Root::Var(w), far, .. }}) = &self.loans[l].of && !{O}(43) {{\n",43,'参照の先にしまった参照')
r(G,"                let h = self.take(s, p);\n",f"                let h = self.take(s, p);\n                let h = if !h.is_empty() && {O}(44) {{ Has::new() }} else {{ h }};\n",44,'replaceが出した物')
r(G,"                all.into_iter().for_each(|(v, h)| self.def(s, v, h))",f"                all.into_iter().for_each(|(v, h)| {{ let h = if !h.is_empty() && {O}(45) {{ Has::new() }} else {{ h }}; self.def(s, v, h) }})",45,'パターンの名前が見ている物')
r(G,"        let mut all: Vec<(usize, May)> = by.iter()",f"        let mut all: Vec<(usize, May)> = by.iter().filter(|v| s.get(v).is_none_or(|h| h.is_empty()) || !{O}(46))",46,'結果が、引数の先を見ている')
r(G,"        for c in self.who(who) {",f"        for c in self.who(who) {{\n            if {O}(47) {{ continue }}",47,'結果が、引数でない物を見ている')
r(G,"                Some(q) => self.at(s, &q, false, to, line),",f"                Some(q) => if {O}(48) {{ Has::new() }} else {{ self.at(s, &q, false, to, line) }},",48,'書ける参照を、読むために見る')
r(G,"            Part::Lend(p, change) | Part::Uses(p, change) => {\n",f"            Part::Uses(..) if {O}(49) => Has::new(),\n            Part::Lend(p, change) | Part::Uses(p, change) => {{\n",49,'クロージャが使う外の変数')
r(G,"                let h = (0..=DEEP).map(",f"                if {O}(50) {{ continue }}\n                let h = (0..=DEEP).map(",50,'引数の先は、呼んだ側の物')
r(G,"            return (0..=DEEP).map(|d| (self.away(p), d, May::Change)).collect();",f"            if {O}(51) {{ return Has::new() }}\n            return (0..=DEEP).map(|d| (self.away(p), d, May::Change)).collect();",51,'グローバルから出した物は、確かでない')
# ways
r(V,"                let o = old.entry(*v).or_default();\n",f"                if !more && has_all && old.get(v).is_none_or(|o| !h.is_subset(o)) && {O}(52) {{ continue }}\n                let o = old.entry(*v).or_default();\n",52,'道が合う所で、両方の道を足す')
r(V,"            let mut more = !has.contains_key(to);\n",f"            let mut more = !has.contains_key(to);\n            let has_all = !more;\n")
r(V,"                again |= from[i].iter().any(|f| *f > i)",f"                again |= from[i].iter().any(|f| *f > i) && !{O}(53)",53,'次の回で使う物')
# calls
r(C,"            for s in w.sites.iter().filter(|s| s.back) {",f"            for s in w.sites.iter().filter(|s| s.back) {{\n                if {O}(54) {{ continue }}",54,'呼んだ関数の、そのまた先')
r(C,"Callee::Value => out.extend(self.w.values.iter()",f"Callee::Value => if !{O}(55) {{ out.extend(self.w.values.iter()",55,'表の関数がする事')
r(C,"self.does.get(f)).flatten()),\n                Callee::Param(f, v) => out","self.does.get(f)).flatten()) },\n                Callee::Param(f, v) => out")
r(C,"Callee::Param(f, v) => out.extend(self.w.known.get(&Does::Calls(*f, *v))),",f"Callee::Param(f, v) => if !{O}(56) {{ out.extend(self.w.known.get(&Does::Calls(*f, *v))) }},",56,'渡されたクロージャがする事')
r(C,"        for c in s.who.iter().chain(s.args.iter().flatten()) {\n            match c {",f"        for c in s.who.iter().chain(s.args.iter().flatten().filter(|_| !{O}(57))) {{\n            match c {{",57,'引数で渡すクロージャがする事')
r(C,"|| !behind && turns.contains(g)",f"|| !behind && turns.contains(g) && !{O}(58)",58,'関数がグローバルを丸ごと替える')
r(C,"|| named && strays.contains(g)",f"|| named && strays.contains(g) && !{O}(59)",59,'関数が、同じ型のenumを替える')
r(C,"find(|g| o.change && reads.contains(g))",f"find(|g| o.change && reads.contains(g) && !{O}(60))",60,'書くために貸した間に、関数が読む')
r(C,"find(|g| sets.contains(g) ||",f"find(|g| sets.contains(g) && !{O}(61) ||",61,'関数が、参照の先を変える')
# marks
r(M,"        if self.o.marked && !gone.is_empty() {",f"        if self.o.marked && !gone.is_empty() && !{O}(62) {{",62,'印が終わる')
r(M,"            self.went(args, Some(by), s, &all);",f"            if !{O}(63) {{ self.went(args, Some(by), s, &all) }};",63,'印を渡す')
r(M,"            self.went(&lent, None, s, &all)",f"            if !{O}(64) {{ self.went(&lent, None, s, &all) }}",64,'印を貸した先で替わる')
r(G,"                    if let Some(n) = self.node(&p.ty) && !self.old(p) {",f"                    if let Some(n) = self.node(&p.ty) && !self.old(p) && !{O}(65) {{",65,'印の間に取り出したShared')
r(G,"if let Some(n) = self.node(&ty) {",f"if let Some(n) = self.node(&ty) && !{O}(66) {{",66,'印の間に関数がくれたShared')
r(G,"Part::New => self.node",f"Part::New if {O}(67) => Has::new(),\n            Part::New => self.node",67,'印の間に作ったノード')
r(G,"if self.marked && views(self.f.cx, &ty) {",f"if self.marked && views(self.f.cx, &ty) && !{O}(68) {{",68,'印の間に関数がくれた参照')
# types
S='sema.rs'
r(S,"Ty::List(_, e) if !numbers(self, e) => err",f"Ty::List(_, e) if !numbers(self, e) && !{O}(69) => err",69,'グローバルとノードのリストは整数だけ')
s=open('src/sema.rs').read(); i=s.index('if let Ty::Enum(id, a) = self.res(&e.ty)'); print(s[i:i+900])
r('lib.rs','pub mod asm;','pub mod cnt;\npub mod asm;')
open('src/cnt.rs','w').write('''//! Only in the counting copy: switches off one decision, and says which ones came up.
use std::{cell::{Cell, RefCell}, collections::BTreeSet};
thread_local! { static OFF: Cell<u32> = const { Cell::new(0) }; static UP: RefCell<BTreeSet<u32>> = const { RefCell::new(BTreeSet::new()) }; }
pub fn off(n: u32) -> bool { UP.with(|u| u.borrow_mut().insert(n)); OFF.with(|o| o.get()) == n }
pub fn set(n: u32) { OFF.with(|o| o.set(n)); UP.with(|u| u.borrow_mut().clear()) }
pub fn up() -> Vec<u32> { UP.with(|u| u.borrow().iter().copied().collect()) }
''')
import json; json.dump(T,open('/tmp/mut.json','w'),ensure_ascii=False)
s=open('src/'+W).read()
def own(k,start,what):
    global s
    assert s.count(start)==1,(start,s.count(start)); i=s.index(start); j=i+len('return err('); d=1
    if start.startswith('return'):
        while d: d+={'(':1,')':-1}.get(s[j],0); j+=1
        # quotes hold parentheses in pairs, or none
        semi=s[j]==';'
        s=s[:i]+f'if !{O}({k}) {{ '+s[i:j]+(';' if semi else '')+' }'+s[j+(1 if semi else 0):]
    T[k]=what
own(70,"return err(self.gave[v].0, format!(\"'{}' is given away behind &&",'&& の右で渡す')
own(71,"return err(e.line, match line {",'渡した後に使う、値が無い')
own(72,"return err(e.line, format!(\"'{}' is given away and used in",'同じ式の中で渡して使う')
own(73,"return err(e.line, format!(\"'{}' is given away inside a closure",'クロージャの中で渡す')
own(74,"return err(e.line, format!(\"the address of a {t}",'持ち主のある物の番地')
own(75,"return err(self.gave[v].0, format!(\"'{}' is given away inside the loop",'ループの中で渡す')
s=s.replace('''        err(e.line, format!("a {t} cannot be moved out of {from}; {instead}"))''',f'''        if {O}(76) {{ return Ok(()) }}
        err(e.line, format!("a {{t}} cannot be moved out of {{from}}; {{instead}}"))'''); T[76]='欄や要素から持ち主を取り出す'
open('src/'+W,'w').write(s)
r(S,"            && !self.cx.enums[id].variants.iter().all(|v| v.1.iter().all(|f| self.numbers(&subst(f, &a))))\n        {",f"            && !self.cx.enums[id].variants.iter().all(|v| v.1.iter().all(|f| self.numbers(&subst(f, &a))))\n            && !{O}(78)\n        {{",78,'enumの中の名前は、自分の変数だけ')
B='bounds.rs'
r(B,"        !x.addr_taken && !x.caught",f"        (!x.addr_taken || {O}(80)) && (!x.caught || {O}(81))",80,'範囲: 番地を取った変数は分からない'); T[81]='範囲: クロージャが使う変数は分からない'
r(B,"    let mut b = [TS::Expr(b.clone())];\n    v.into_iter().any(|v| sets(&mut b, v))",f"    let mut b = [TS::Expr(b.clone())];\n    v.into_iter().any(|v| sets(&mut b, v)) && !{O}(82)",82,'範囲: 右側が変数を変える')
r(B,"(Var(_), TEK::Bin(BinOp::Div, _, b)) if self.span(b).0 <= 0 =>",f"(Var(_), TEK::Bin(BinOp::Div, _, b)) if self.span(b).0 <= 0 && !{O}(83) =>",83,'範囲: 0で割る')
r(B,"            let mut next = less(&head, self.st.take());",f"            let mut next = less(&head, self.st.take());\n            if next != head && {O}(84) {{ break }}",84,'範囲: 次の回で変わる')
r(B,"            TEK::Field(b, _) | TEK::Index(b, _, true) => self.write(b, None),",f"            TEK::Field(b, _) | TEK::Index(b, _, true) => if !{O}(85) {{ self.write(b, None) }},",85,'範囲: 一部を変える')
r(B,"            *a = match (lo, hi) {",f"            if (lo, hi) != (Some(x.0), Some(x.1)) && {O}(86) {{ continue }}\n            *a = match (lo, hi) {{",86,'範囲: 引数は、全部の呼び出しを合わせる')
json.dump(T,open('/tmp/mut.json','w'),ensure_ascii=False); print(len(T))
