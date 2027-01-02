#!/usr/bin/env python3
"""rustmut.py NAME.. [only PATTERN]: the Rust compiler with one mistake at a time in its judge (src/safe/judge.rs) or in what makes the form of
the core for it (src/safe/unfold.rs): how many of the examples does it answer in another way than without? It is made once, with all of the
mistakes, in .work/bad, and `KU_BAD=N` says which one is there. Nothing in src/ is changed.
MUTANTS=keep: up to three examples that noticed each go to kept.txt."""
import compare, os, re, subprocess, sys, shutil
H = os.path.dirname(os.path.abspath(__file__)); W = H + '/.work'; R = os.path.normpath(H + '/../..')
JU, UN, US = 'src/safe/judge.rs', 'src/safe/unfold.rs', 'src/safe/uses.rs'
# What it is, the file, and (old, new).. : `@` in the new text says whether the mistake is there.
M = [
 ('unfold: what an `&` leads to is where the `&` is', UN, [('fn read_by(&mut self, p: Place) -> Place {\n', 'fn read_by(&mut self, p: Place) -> Place {\n        if @ { return p }\n')]),
 ('unfold: nothing ever happens before the value is there', UN, [('fn still(s: &TS) -> bool {\n', 'fn still(s: &TS) -> bool {\n    if @ { return true }\n')]),
 ('unfold: who changes an element of a slice changes the slice', US, [('if let T::Slice(..) = self.f.res(&e.ty) { self.lead(e, u) } else', 'if let (T::Slice(..), true) = (self.f.res(&e.ty), !@) { self.lead(e, u) } else')]),
 ('unfold: who changes an element of a slice only looks', US, [('if let T::Slice(..) = self.f.res(&e.ty) { self.lead(e, u) } else', 'if let (T::Slice(..), true) = (self.f.res(&e.ty), @) { self.use_place(e, u) } else if let T::Slice(..) = self.f.res(&e.ty) { self.lead(e, u) } else')]),
 ('unfold: what nobody uses is not read', UN, [('if self.idle.contains(v) && !t.owns() && (apart || self.f.vars[*v].lent == Lend::No) {\n                if !apart {', 'if self.idle.contains(v) && !t.owns() && (apart || self.f.vars[*v].lent == Lend::No) {\n                if !apart && !@ {')]),
 ('unfold: what nobody uses is taken out', UN, [('if self.idle.contains(v) && !t.owns() && (', 'if self.idle.contains(v) && !t.owns() && !@ && (')]),
 ('unfold: an owner that nobody uses stays', UN, [('if self.idle.contains(v) && !t.owns() && (', 'if self.idle.contains(v) && (!t.owns() || @) && (')]),
 ('put back 1: a view to read becomes one to write', JU, [('fn to_read(&self) {\n', 'fn to_read(&self) {\n        if @ { return }\n')]),
 ('put back 2: how many a list has changes, and who looks into it stays', UN, [('let y = self.val(v, Some(&el), false);\n            let p = self.place(list, true);\n', 'let y = self.val(v, Some(&el), false);\n            let p = self.place(list, true);\n            if @ { self.tmp(SIZE, Exp::Count(p)); return Some(self.lit(Ty::Bool, 1)) }\n')]),
 ('put back 3: a Shared is not looked at where its node is used', JU, [('out.extend(p.root())', 'if !@ { out.extend(p.root()) }')]),
 ('rule 1: fields side by side overlap', JU, [('=> b == c && meets(deep, l, w),', '=> (b == c || @) && meets(deep, l, w),')]),
 ('rule 1: what is put into a reference changes what it led to', JU, [('(l, []) => deep || !l', '(l, []) => deep || @ || !l')]),
 ('rule 1: what lies further down is not changed by it', JU, [('(l, []) => deep || !l', '(l, []) => deep && !@ || !l')]),
 ('rule 1: a part of what is lent is not lent', JU, [('        ([], _) => true,\n', '        ([], _) => !@,\n')]),
 ('rule 1: another reference: what was lent by the old one stays lent', JU, [('if !way.contains(&Step::Elem) {', 'if !@ && !way.contains(&Step::Elem) {')]),
 ('rule 1: another reference in some element is the one in each', JU, [('if !way.contains(&Step::Elem) {', 'if @ || !way.contains(&Step::Elem) {')]),
 ('rule 1: who looks only is not in the way of a change', JU, [('l.x == x && (w || l.m) &&', 'l.x == x && (w && !@ || l.m) &&')]),
 ('rule 1: who may change is not in the way of a look', JU, [('l.x == x && (w || l.m) &&', 'l.x == x && (w || l.m && !@) &&')]),
 ('rule 1: to look is to change', JU, [('l.x == x && (w || l.m) &&', 'l.x == x && (w || l.m || @) &&')]),
 ('rule 1: what is put there may look at the place', JU, [('if !g.ty.plain() && let Some(l)', 'if !g.ty.plain() && !@ && let Some(l)')]),
 ('rule 1: what `replace` gives may look at the place', JU, [('if let Some(l) = ls.iter().find(|l| Some(l.x) == i.x && meets(true', 'if !@ && let Some(l) = ls.iter().find(|l| Some(l.x) == i.x && meets(true')]),
 ('rule 1: `replace` keeps what is behind', JU, [('self.put(a, &i, p, g, true, false);', 'self.put(a, &i, p, g, !@, false);')]),
 ('rule 1: `push` is a change of all', JU, [('..i }, &Place::Ent(Box::new(p.clone()), *x), g, false, true);', '..i }, &Place::Ent(Box::new(p.clone()), *x), g, @, true);')]),
 ('rule 1: who takes the last one leaves what is behind', JU, [('Given::plain(Ty::Unit), true, true);', 'Given::plain(Ty::Unit), !@, true);')]),
 ('rule 1: who gives away is not in the way', JU, [('self.touch(a, Some(x), &[], true, true);\n        a.insert(x, St::Empty);', 'if !@ { self.touch(a, Some(x), &[], true, true) }\n        a.insert(x, St::Empty);')]),
 ('rule 1: the loans on the way are not taken on', JU, [('let own = i.x.filter(|_| !i.free).map(|x| Loan { x, way: i.way[..].into(), m, line: self.line.get() });\n        union(i.ls.iter().cloned(),', 'let own = i.x.filter(|_| !i.free).map(|x| Loan { x, way: i.way[..].into(), m, line: self.line.get() });\n        union(i.ls.iter().filter(|_| !@).cloned(),')]),
 ('rule 1: behind `&` the variable is still needed', JU, [('free: i.free || !m, shut', 'free: (i.free || !m) && !@, shut')]),
 ('rule 1: behind `&mut` the variable is not needed', JU, [('free: i.free || !m, shut', 'free: i.free || !m || @, shut')]),
 ('rule 1: lent to be changed counts as looked at', JU, [('ls: self.loan_of(i, m), ty: t };\n        self.nums', 'ls: self.loan_of(i, m && !@), ty: t };\n        self.nums')]),
 ('rule 1: to lend is not asked for', JU, [('self.nums(a, p, more);\n        self.touch(a, i.x, &i.way, m, true);', 'self.nums(a, p, more);\n        if !@ { self.touch(a, i.x, &i.way, m, true) }')]),
 ('rule 1: to copy is not to look', JU, [('if i.ty.copy() {\n                    self.touch(a, i.x, &i.way, false, true)', 'if i.ty.copy() {\n                    if !@ { self.touch(a, i.x, &i.way, false, true) }')]),
 ('rule 1: how many there are is not read', JU, [('self.filled(a, &i.rs);\n                self.nums(a, p, &[]);\n                self.touch(a, i.x, &i.way, false, false);\n                Given::plain(SIZE)', 'self.filled(a, &i.rs);\n                self.nums(a, p, &[]);\n                if @ { return Given::plain(SIZE) }\n                self.touch(a, i.x, &i.way, false, false);\n                Given::plain(SIZE)')]),
 ('rule 1: how many there are is read with all behind it', JU, [('self.touch(a, i.x, &i.way, false, false);\n                Given::plain(SIZE)', 'self.touch(a, i.x, &i.way, false, @);\n                Given::plain(SIZE)')]),
 ('rule 1: to ask which variant is not to look', JU, [('self.nums(a, p, &[]);\n                self.touch(a, i.x, &i.way, false, false);\n                Given::plain(Ty::Bool)', 'self.nums(a, p, &[]);\n                if !@ { self.touch(a, i.x, &i.way, false, false) }\n                Given::plain(Ty::Bool)')]),
 ('rule 1: a name with `ref` is not asked for', JU, [('self.touch(a, i.x, &i.way, m, true);\n            return Given', 'if !@ { self.touch(a, i.x, &i.way, m, true) }\n            return Given')]),
 ('rule 1: where no name is, nobody looked', JU, [('self.touch(&mut other, i.x, &i.way, false, true);', 'if !@ { self.touch(&mut other, i.x, &i.way, false, true) }')]),
 ('rule 2: an argument does not lend what is behind it', JU, [('let ks = loans_at(a, &all);', 'let ks = if @ { vec![] } else { loans_at(a, &all) };')]),
 ('rule 2: nothing is put behind `&mut` by who is called', JU, [('.filter(|x| x.puts()) {', '.filter(|x| x.puts() && !@) {')]),
 ('rule 2: the result does not keep the loans', JU, [('ls: if f.ret.plain() { vec![] }', 'ls: if f.ret.plain() || @ { vec![] }')]),
 ('rule 2: the result looks at nothing', JU, [('let rs = of_val(&f.ret, rs);', 'let rs = of_val(&f.ret, if @ { vec![STAT] } else { rs });')]),
 ('rule 2: the result looks only at what the argument is', JU, [('rs = union(x.all(), rs);', 'rs = union(if @ { x.d.clone() } else { x.all() }, rs);')]),
 ('rule 2: arguments may look at each other', JU, [('self.lost(&g.ls, *y));\n            g', 'if !@ { self.lost(&g.ls, *y) });\n            g')]),
 ('rule 2: `from` is not asked for where it returns', JU, [('if !self.f.src.contains(&p) =>', 'if !@ && !self.f.src.contains(&p) =>')]),
 ('rule 3: an element of a list is no way into it', JU, [('let i = i.part(&t, Step::Elem);\n                        Pi { shut: i.shut || !t.nums(), ..i }', 'let i = i.part(&t, Step::Elem);\n                        Pi { shut: i.shut || !t.nums() && !@, ..i }')]),
 ('rule 3: a part of a list is no way into it', JU, [('return self.nothing("a part of a list") };\n                let i = Pi { shut: i.shut || !t.nums(), ..i };', 'return self.nothing("a part of a list") };\n                let i = Pi { shut: i.shut || !t.nums() && !@, ..i };')]),
 ('rule 3: nobody asks for enums', JU, [('if !(i.ty.loose() && !i.shut || i.own()) {', 'if !@ && !(i.ty.loose() && !i.shut || i.own()) {')]),
 ('rule 3: enums with numbers only are like others', JU, [('if !(i.ty.loose() && !i.shut || i.own()) {', 'if !(i.ty.loose() && !i.shut && !@ || i.own()) {')]),
 ('rule 3: behind a reference it is still shut', JU, [('free: i.free || !m, shut: false }', 'free: i.free || !m, shut: i.shut && @ }')]),
 ('rule 4: a field of a node is like one of an enum', JU, [('rs: of_val(&t, stat_pi(u, true).rs), ls: vec![], ty: t };', 'rs: if @ { vec![] } else { of_val(&t, stat_pi(u, true).rs) }, ls: vec![], ty: t };')]),
 ('rule 5: a variable ends, and who looks at it stays', JU, [('&& rs.iter().any(|r| r.at == At::Loc(x)) {\n            let line', '&& !@ && rs.iter().any(|r| r.at == At::Loc(x)) {\n            let line')]),
 ('rule 5: a view of a variable may be returned', JU, [('At::Loc(x) => self.wrong(5, format!("this leads', 'At::Loc(_) if @ => (),\n                        At::Loc(x) => self.wrong(5, format!("this leads')]),
 ('rule 5: a view of anything may be kept anywhere', JU, [('if !r.deep || !r.w {\n            return;', 'if !r.deep || !r.w || @ {\n            return;')]),
 ('rule 5: where only an `&` leads something may be kept too', JU, [('if !r.deep || !r.w {\n            return;', 'if !r.deep || !r.w && !@ {\n            return;'), ('for r in to.iter().filter(|r| r.deep && r.w) {', 'for r in to.iter().filter(|r| r.deep && (r.w || @)) {')]),
 ('rule 5: behind a parameter anything of a parameter may be kept', JU, [('(*s == STAT || s.at == At::Past(p))', '(*s == STAT || s.at == At::Past(p) || @ && matches!(s.at, At::Par(_) | At::Past(_)))')]),
 ('rule 5: a global variable keeps anything of a parameter', JU, [('At::Stat => s.at == At::Stat,\n        };', 'At::Stat => s.at == At::Stat || @ && !matches!(s.at, At::Loc(_)),\n        };')]),
 ('rule 5: a node keeps anything', JU, [('if !g.ty.plain() {\n                    self.can_keep(&g.rs, &Root::new(At::Stat), true)', 'if !g.ty.plain() && !@ {\n                    self.can_keep(&g.rs, &Root::new(At::Stat), true)')]),
 ('rule 7: what moves can be taken out of anything', JU, [('} else {\n                    self.wrong(7, "this cannot', '} else if !@ {\n                    self.wrong(7, "this cannot')]),
 ('rule 7: what moves is still there when it was taken out of a field', JU, [('// A field of a variable: then the rest of it is gone too.\n                    self.give(a, x)', '// A field of a variable: then the rest of it is gone too.\n                    if !@ { self.give(a, x) }')]),
 ('what is known: a name behind `&` can write', JU, [('w: i.w && m, x: i.x', 'w: i.w && (m || @), x: i.x')]),
 ('what is known: what is put into a place is not known there', JU, [('self.add_to(a, &g.rs, &g.ls, &i.rs)\n', 'if !@ { self.add_to(a, &g.rs, &g.ls, &i.rs) }\n')]),
 ('what is known: where ways meet only the first counts', JU, [('(St::Has(a, k), St::Has(b, l)) => St::Has(union(b, a), union(l, k)),', '(St::Has(a, k), St::Has(b, l)) => if @ { St::Has(a, k) } else { St::Has(union(b, a), union(l, k)) },')]),
 ('what is known: gone on one way is there again', JU, [('(St::Gone(w), _) | (_, St::Gone(w)) => St::Gone(w),', '(St::Gone(_), St::Has(h, k)) | (St::Has(h, k), St::Gone(_)) if @ => St::Has(h, k),\n                (St::Gone(w), _) | (_, St::Gone(w)) => St::Gone(w),')]),
 ('what is known: a loop is gone over once', JU, [('if Judge::le(&o.next, &a) && Judge::le(&o.cont, &a) {', 'if @ || Judge::le(&o.next, &a) && Judge::le(&o.cont, &a) {')]),
 ('what is known: `continue` comes from nowhere', JU, [('self.join_o(o.next, o.cont)).unwrap()', 'self.join_o(o.next, o.cont.filter(|_| !@))).unwrap()'), ('Judge::le(&o.cont, &a) {', '(@ || Judge::le(&o.cont, &a)) {')]),
 ('what is known: `break` takes nothing with it', JU, [('Stmt::Brk => Out { brk: Some(a), ..', 'Stmt::Brk => Out { brk: Some(if @ { a.into_iter().map(|(x, s)| (x, if let St::Gone(_) = s { St::Has(vec![], vec![]) } else { s })).collect() } else { a }), ..')]),
 ('unfold: `&mut` only looks', UN, [('let m = if let Some(Ty::Ref(m, _)) = want { *m } else { *m };\n                let p', 'let m = (if let Some(Ty::Ref(m, _)) = want { *m } else { *m }) && !@;\n                let p')]),
 ('unfold: a part to write is one to read', UN, [('let m = if let Some(Ty::Slice(m, _)) = want { *m } else { m };\n                let b', 'let m = (if let Some(Ty::Slice(m, _)) = want { *m } else { m }) && !@;\n                let b')]),
 ('unfold: a `&mut` is given away where it is lent on', UN, [('if lend || less { self.reborrow', 'if lend && !@ || less { self.reborrow')]),
 ('unfold: a `&mut` is lent on where it is given away', UN, [('if lend || less { self.reborrow', 'if lend || less || @ { self.reborrow')]),
 ('unfold: what is put there is worked out after the place', UN, [('        let x = self.val(e, Some(t), false);\n        (x, self.place(l, true))', '        if @ {\n            let p = self.place(l, true);\n            return (self.val(e, Some(t), false), p);\n        }\n        let x = self.val(e, Some(t), false);\n        (x, self.place(l, true))')]),
 ('unfold: what has an owner is worked out before the place', UN, [("self.f.vars[v].name.starts_with('.') || t.owns()) {", "self.f.vars[v].name.starts_with('.') || t.owns()) && !@ {")]),
 ('unfold: `replace` only puts', UN, [('self.tmp(self.pty(&q), Exp::Swap(q, x))', 'if @ { self.push(Stmt::Set(q.clone(), Exp::Get(Place::Var(x)))); let t = self.pty(&q); return self.unknown(t) }\n                self.tmp(self.pty(&q), Exp::Swap(q, x))')]),
 ('unfold: all variables from outside are only looked at', UN, [('let changed = uses.changed.contains(&v);', 'let changed = uses.changed.contains(&v) && !@;')]),
 ('unfold: all variables from outside are changed', UN, [('let changed = uses.changed.contains(&v);', 'let changed = uses.changed.contains(&v) || @;')]),
 ('unfold: what `push` puts there is not known', UN, [('return Some(self.tmp(Ty::Bool, Exp::Push(p, y)));', 'if @ { let t = self.inner(&p); self.tmp(t, Exp::Last(p)); return Some(self.lit(Ty::Bool, 1)) }\n            return Some(self.tmp(Ty::Bool, Exp::Push(p, y)));')]),
 ('unfold: `clear` changes nothing', UN, [('self.push(Stmt::Set(p, Exp::Start(t)));\n            return Some', 'if !@ { self.push(Stmt::Set(p, Exp::Start(t))) }\n            return Some')]),
 ('put back 4: how far a loop goes is asked in each turn', UN, [('if self.counts { Exp::Ask', 'if self.counts && !@ { Exp::Ask')]),
 ('unfold: variables end with the function, not with their block', UN, [('} else if rest.iter().any(|s| matches!(s.1, Stmt::Decl(_) | Stmt::Split(..))) {', '} else if !@ && rest.iter().any(|s| matches!(s.1, Stmt::Decl(_) | Stmt::Split(..))) {')]),
]
# Mistakes that cannot be seen, and why.
KNOWN = {'rule 2: arguments may look at each other': 'each argument is in a variable of its own before, and that is gone already',
    'rule 7: what moves is still there when it was taken out of a field': 'the check before this one refuses it (B8 in found/3.txt)',
    'rule 7: what moves can be taken out of anything': 'the check before this one refuses it (src/safe/own.rs)',
    'unfold: what has an owner is worked out before the place': 'who uses it in the place, too, is found before (src/safe/own.rs), and nothing else is different',
    'unfold: what nobody uses is not read': 'who takes something apart looks at all of it, or gives all of it away, in any case',
    'unfold: an owner that nobody uses stays': 'who cleans it up uses it',
    'unfold: a `&mut` is lent on where it is given away': 'who uses what was given away is found before (src/safe/own.rs), and nothing else is different'}
def keep(names):
    """Those by which a mistake was noticed, for good: kept.txt."""
    f = H + '/kept.txt'; old = {l.rstrip('\n') for l in open(f)} if os.path.exists(f) else set()
    open(f, 'w').writelines(l + '\n' for l in sorted(old | names))
def build():
    B = W + '/bad'; os.makedirs(B + '/verify/fuzz', exist_ok=True)
    for d in 'src', 'lib', 'targets', 'self': subprocess.run(['rsync', '-a', '--delete', f'{R}/{d}/', f'{B}/{d}/'], check=True) if shutil.which('rsync') else (shutil.rmtree(f'{B}/{d}', True), shutil.copytree(f'{R}/{d}', f'{B}/{d}'))
    for f in 'Cargo.toml', 'Cargo.lock', 'build.rs':
        if os.path.exists(f'{R}/{f}'): shutil.copy2(f'{R}/{f}', f'{B}/{f}')
    shutil.rmtree(B + '/verify/fuzz/rust', True); shutil.copytree(H + '/rust', B + '/verify/fuzz/rust')
    for f in JU, UN, US:
        was = open(f'{R}/{f}').read(); at = []
        for i, (name, g, es) in enumerate(M):
            es = [e for e in es if f == g]
            for o, n in es:
                if was.count(o) != 1: sys.exit(f'{name}: {was.count(o)} times in {f}: {o}')
                # Only what is new goes in, so that two can be in one line.
                a = os.path.commonprefix([o, n]); z = os.path.commonprefix([o[len(a):][::-1], n[len(a):][::-1]]); k = was.index(o)
                at.append((k + len(a), k + len(o) - len(z), n[len(a):len(n) - len(z)].replace('@', f'crate::bad({i})'), name))
        at.sort(key=lambda x: (x[0], x[1]))
        for x, y in zip(at, at[1:]):
            if y[0] < x[1]: sys.exit(f'these two meet: {x[3]} / {y[3]}')
        for a, z, n, _ in reversed(at): was = was[:a] + n + was[z:]
        open(f'{B}/{f}', 'w').write(was)
    open(B + '/src/lib.rs', 'a').write('''
/// Whether this mistake is there.
pub(crate) fn bad(n: usize) -> bool {
    static N: std::sync::LazyLock<Option<usize>> = std::sync::LazyLock::new(|| std::env::var("KU_BAD").ok().and_then(|n| n.parse().ok()));
    *N == Some(n)
}
''')
    subprocess.run(['cargo', 'build', '--release', '--quiet', '--manifest-path', B + '/verify/fuzz/rust/Cargo.toml', '--target-dir', W + '/badt'], check=True)
    return W + '/badt/release/ku-fuzz'
def answers(ku, fs, n=None):
    e = {k: v for k, v in os.environ.items() if k != 'KU_BAD'} | ({} if n is None else {'KU_BAD': str(n)})
    return {(f, l.split('\t')[0]): l.split('\t')[1] for f in fs for l in subprocess.run([ku, f + '.ku', 'check'], capture_output=True, text=True, env=e).stdout.splitlines() if '\t' in l}
if __name__ == '__main__':
    a = sys.argv[1:]; pat = a[a.index('only') + 1] if 'only' in a else ''; fs = a[:a.index('only')] if 'only' in a else a
    ku = build(); base = answers(ku, fs); missed = 0
    kept = set()
    for i, (name, _, _) in enumerate(M):
        if not re.search(pat, name): continue
        r = answers(ku, fs, i); ok = lambda v: v == 'takes'
        more = [n for n in base if ok(r.get(n)) and not ok(base[n])]; less = [n for n in base if ok(base[n]) and not ok(r.get(n))]
        why = [n for n in base if not ok(base[n]) and not ok(r.get(n)) and compare.kinds(base[n]) != compare.kinds(r.get(n, '?'))]
        kept |= {n[1] for n in more[:3] + less[:3] + why[:3 * (not more and not less)]}
        missed += not (more or less or why) and name not in KNOWN; ex = (more or less or why or [('', '')])[0][1]
        print(f'{len(more):6} taken, {len(less):5} refused, {len(why):5} for another reason  {name}   {ex}' + ('' if more or less or why else '   nothing can: ' + KNOWN[name] if name in KNOWN else '   NOBODY NOTICES'), flush=True)
    if 'keep' in os.environ.get('MUTANTS', ''): keep(kept)
    print(f'{missed} of {len(M)} that nobody notices, among {len(base)} examples')
