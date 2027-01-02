#!/usr/bin/env python3
"""rustmut.py NAME.. [only PATTERN]: the Rust compiler with one mistake at a time in its judge (src/safe/rules.rs) or in what that is given
(src/safe/trace.rs): how many of the examples does it answer in another way than without? It is made once, with all of the
mistakes, in .work/bad, and `KU_BAD=N` says which one is there. Nothing in src/ is changed.
MUTANTS=keep: up to three examples that noticed each go to kept.txt."""
import os, re, subprocess, sys, shutil
H = os.path.dirname(os.path.abspath(__file__)); W = H + '/.work'; R = os.path.normpath(H + '/../..')
RU, TR = 'src/safe/rules.rs', 'src/safe/trace.rs'
# What it is, the file, and (old, new).. : `@` in the new text says whether the mistake is there.
M = [
 ('put back 1: a view to read becomes one to write', RU, [('fn fits(&self, from: &Ty, to: &Ty) {', 'fn fits(&self, from: &Ty, to: &Ty) { if @ { return }')]),
 ('put back 2: how many a list has is a thing of its own', RU, [('if !matches!((step, of), (Step::Part(..), Ty::List(..))) {', 'if @ || !matches!((step, of), (Step::Part(..), Ty::List(..))) {')]),
 ('put back 3: a Shared is not looked at where its node is used', RU, [('self.touch(s, i.x, &i.way, false, true);\n                    i = self.stat(to)', 'if !@ { self.touch(s, i.x, &i.way, false, true) }\n                    i = self.stat(to)')]),
 ('put back 4: how far a loop goes is asked in each turn', TR, [('self.counts |= own;', 'self.counts |= own && !@;')]),
 ('rule 1: bytes side by side overlap', RU, [('(Step::Part(a, b), Step::Part(c, d)) => b <= c || d <= a,', '(Step::Part(a, b), Step::Part(c, d)) => !@ && (b <= c || d <= a),')]),
 ('rule 1: other bytes of the same are apart', RU, [('(Step::In(k, x), Step::In(n, y)) => k != n || x != y,', '(Step::In(k, x), Step::In(n, y)) => k != n || x != y || @,')]),
 ('rule 1: what is put into a reference changes what it led to', RU, [('lent.len() <= way.len() || deep ||', 'lent.len() <= way.len() || deep || @ ||')]),
 ('rule 1: what lies further down is not changed by it', RU, [('lent.len() <= way.len() || deep ||', 'lent.len() <= way.len() || deep && !@ ||')]),
 ('rule 1: another reference: what was lent by the old one stays lent', RU, [('if !way.contains(&Step::Elem) {\n        ls', 'if !@ && !way.contains(&Step::Elem) {\n        ls')]),
 ('rule 1: another reference in some element is the one in each', RU, [('if !way.contains(&Step::Elem) {\n        ls', 'if @ || !way.contains(&Step::Elem) {\n        ls')]),
 ('rule 1: who looks only is not in the way of a change', RU, [('l.x == x && (w || l.change) &&', 'l.x == x && (w && !@ || l.change) &&')]),
 ('rule 1: who may change is not in the way of a look', RU, [('l.x == x && (w || l.change) &&', 'l.x == x && (w || l.change && !@) &&')]),
 ('rule 1: to look is to change', RU, [('l.x == x && (w || l.change) &&', 'l.x == x && (w || l.change || @) &&')]),
 ('rule 1: what is put there may look at the place', RU, [('.filter(|_| !self.plain(t)) {', '.filter(|_| !self.plain(t) && !@) {')]),
 ('rule 1: what `replace` gives may look at the place', RU, [('l.x) == i.x && meets(true, &l.way, &i.way)) {', 'l.x) == i.x && !@ && meets(true, &l.way, &i.way)) {')]),
 ('rule 1: `replace` keeps what is behind', RU, [('self.put(s, &i, p, h, true);', 'self.put(s, &i, p, h, !@);')]),
 ('rule 1: who has another value does not look any more', RU, [('self.touch(s, Some(v), &[], true, true);\n        s.remove(&v);', 'if !@ { self.touch(s, Some(v), &[], true, true) }\n        s.remove(&v);')]),
 ('rule 1: the loans on the way are not taken on', RU, [('l.extend(i.ls.iter().cloned());', 'if !@ { l.extend(i.ls.iter().cloned()) }')]),
 ('rule 1: behind `&` the variable is still needed', RU, [('i.free |= !m;', 'i.free |= !m && !@;')]),
 ('rule 1: behind `&mut` the variable is not needed', RU, [('i.free |= !m;', 'i.free |= !m || @;')]),
 ('rule 1: a place is lent, and nobody asks who looks there', RU, [('let (i, h) = self.lend(s, p, t, change);\n                    self.touch(s, i.x, &i.way, change, true);', 'let (i, h) = self.lend(s, p, t, change);\n                    if !@ { self.touch(s, i.x, &i.way, change, true) }')]),
 ('rule 1: lent to be changed counts as looked at', RU, [('let h = if let Ty::Ptr(_) = t { Has::default() } else { Has { rs: self.of_val(t, i.rs.clone()), ls: self.loans_of(&i, change,', 'let h = if let Ty::Ptr(_) = t { Has::default() } else { Has { rs: self.of_val(t, i.rs.clone()), ls: self.loans_of(&i, change && !@,')]),
 ('rule 1: a closure is not in the way of what it looks at', RU, [('let i = self.place(s, &p);\n        self.touch(s, i.x, &i.way, change, true);', 'let i = self.place(s, &p);\n        if !@ { self.touch(s, i.x, &i.way, change, true) }')]),
 ('rule 1: what a closure uses is not lent to it', RU, [('Has { rs: self.of_val(&t, i.rs.clone()), ls: self.loans_of(&i, change, self.line.get()) }', 'Has { rs: self.of_val(&t, i.rs.clone()), ls: if @ { vec![] } else { self.loans_of(&i, change, self.line.get()) } }')]),
 ('rule 1: push is a change of how many only', RU, [('self.touch(s, i.x, &i.way, true, !more)', 'if !@ { self.touch(s, i.x, &i.way, true, !more) }')]),
 ('rule 1: to take a value is not to look', RU, [('} else {\n            self.touch(s, i.x, &i.way, false, true)\n        }\n        h', '} else if !@ {\n            self.touch(s, i.x, &i.way, false, true)\n        }\n        h')]),
 ('rule 1: to ask which variant is not to look', RU, [('self.touch(s, i.x, &i.way, false, matches!(e.what, Do::Tag(_)))', 'if !@ { self.touch(s, i.x, &i.way, false, matches!(e.what, Do::Tag(_))) }')]),
 ('rule 2: an argument does not lend what is behind it', RU, [('let ks = self.loans_at(s, &all);', 'let ks = if @ { vec![] } else { self.loans_at(s, &all) };')]),
 ('rule 2: nothing is put behind `&mut` by who is called', RU, [('stores(self.f.cx, &a.ty) && !matches!(a.ty, Ty::Clo(_))', 'stores(self.f.cx, &a.ty) && !@ && !matches!(a.ty, Ty::Clo(_))')]),
 ('rule 2: the result does not keep the loans', RU, [('add(&mut out.ls, a.ls.iter().cloned());', 'if !@ { add(&mut out.ls, a.ls.iter().cloned()); }')]),
 ('rule 2: the result looks at nothing', RU, [('Has { rs: self.of_val(ret, out.rs)', 'Has { rs: self.of_val(ret, if @ { vec![STAT] } else { out.rs })')]),
 ('rule 2: the result looks only at what the argument is', RU, [('add(&mut out.rs, a.d.iter().chain(&a.b).copied());', 'add(&mut out.rs, a.d.iter().chain(if @ { &[][..] } else { &a.b[..] }).copied());')]),
 ('rule 2: `from` is not asked for where it returns', RU, [('if self.level == 0 && !from.contains(&p) =>', 'if self.level == 0 && !@ && !from.contains(&p) =>')]),
 ('rule 3: a list is no list where it is a field', RU, [('i.shut |= !numbers(self.f.cx, e)\n                    }', 'i.shut |= !numbers(self.f.cx, e) && !@\n                    }')]),
 ('rule 3: a part of a list is no way into it', RU, [('i.shut |= !numbers(self.f.cx, e)\n        }', 'i.shut |= !numbers(self.f.cx, e) && !@\n        }')]),
 ('rule 3: nobody asks for enums', RU, [('i.shut |= !loose(self.f.cx, of)', 'i.shut |= !loose(self.f.cx, of) && !@')]),
 ('rule 3: behind a reference it is still shut', RU, [('i.shut = false;', 'i.shut &= @;')]),
 ('rule 3: also in a variable of its own', RU, [('!self.shut || self.own()', '!self.shut || self.own() && !@')]),
 ('rule 4: who is cleaned up is not asked what it looks at', RU, [('if drops(self.f.cx, &self.t.types[v], &mut vec![]) {', 'if !@ && drops(self.f.cx, &self.t.types[v], &mut vec![]) {')]),
 ('rule 4: to clean up is no change', RU, [('self.touch(&mut rest, Some(v), &[], true, true);', 'if !@ { self.touch(&mut rest, Some(v), &[], true, true) }')]),
 ('rule 4: what was there is not asked before it is cleaned up', RU, [('if drops(self.f.cx, self.ty(v), &mut vec![]) && s.contains_key(&v) {', 'if !@ && drops(self.f.cx, self.ty(v), &mut vec![]) && s.contains_key(&v) {')]),
 ('rule 5: a variable ends, and who looks at it stays', RU, [('if h.rs.iter().any(|r| r.at == At::Loc(v)) {\n                let line', 'if !@ && h.rs.iter().any(|r| r.at == At::Loc(v)) {\n                let line')]),
 ('rule 5: a view of a variable may be returned', RU, [('At::Loc(x) => self.wrong(format!("this leads to', 'At::Loc(_) if @ => (),\n                        At::Loc(x) => self.wrong(format!("this leads to')]),
 ('rule 5: a view of a variable may be kept anywhere', RU, [('if !r.deep {\n            return;', 'if !r.deep || @ {\n            return;')]),
 ('rule 5: behind a parameter anything of a parameter may be kept', RU, [('x.at == At::Past(p) && !matches!(self.t.types[p], Ty::Clo(_))', '(x.at == At::Past(p) || @ && matches!(x.at, At::Past(_) | At::Par(_))) && !matches!(self.t.types[p], Ty::Clo(_))')]),
 ('rule 5: a global variable keeps anything of a parameter', RU, [('At::Stat => x.at == At::Stat,\n        };', 'At::Stat => x.at == At::Stat || @ && !matches!(x.at, At::Loc(_)),\n        };')]),
 ('rule 5: a node keeps anything', RU, [('self.keeps(&h.rs, &Root { at: At::Stat, deep: true }, Some("a node"))', 'if !@ { self.keeps(&h.rs, &Root { at: At::Stat, deep: true }, Some("a node")) }')]),
 ('what is known: what is put into a place is not known there', RU, [('self.add_to(s, &h, &i.rs)\n', 'if !@ { self.add_to(s, &h, &i.rs) }\n')]),
 ('what is known: where ways meet only the first counts', RU, [('less |= add(&mut a.rs, b.rs.iter().copied());\n                    less |= add(&mut a.ls, b.ls.iter().cloned())', 'if !@ { less |= add(&mut a.rs, b.rs.iter().copied());\n                    less |= add(&mut a.ls, b.ls.iter().cloned()) }')]),
 ('what is known: gone on one way is there again', RU, [('(Some(x), St::Gone(_)) => {', '(Some(_), St::Gone(_)) if @ => (),\n                (Some(x), St::Gone(_)) => {')]),
 ('what is known: a loop is gone over once', RU, [('again |= less && *to <= i', 'again |= less && *to <= i && !@')]),
 ('closures: what is outside of it is its own', RU, [('way: vec![Step::To], ls: h.ls, free: !change, ..i }', 'way: vec![Step::To], ls: h.ls, free: !change || @, ..i }')]),
 ('closures: one that changes only looks', RU, [('(v, (!on, *change))', '(v, (!on, *change && !@))')]),
 ('closures: each of its variables is no argument', RU, [('if let Ty::Clo(_) = t {\n                for', 'if let Ty::Clo(_) = t && !@ {\n                for')]),
 ('closures: a reference from outside is not taken on', RU, [('Ty::Lent(..) | Ty::Slice(..) => !set,', 'Ty::Lent(..) | Ty::Slice(..) => !set && !@,')]),
 ('input: a name with `ref mut` only looks', TR, [('Lend::Write => Part::Lend(p, true),', 'Lend::Write => Part::Lend(p, !@),')]),
 ('input: `&mut` only looks', TR, [('vec![Part::Lend(p, *change)]', 'vec![Part::Lend(p, *change && !@)]')]),
 ('input: `for` over something does not lend it for all turns', TR, [('let all = self.named(whole, vec![Part::Lend(there, change)], line);', 'let all = self.named(whole, if @ { vec![] } else { vec![Part::Lend(there, change)] }, line);')]),
 ('input: `break` comes from nowhere', TR, [('let c = std::mem::take(&mut self.cur);\n                self.turns.last_mut().unwrap().out.extend(c)', 'let c = std::mem::take(&mut self.cur);\n                if !@ || self.turns.last().unwrap().out.is_empty() { self.turns.last_mut().unwrap().out.extend(c) }')]),
 ('input: `continue` goes nowhere', TR, [('TS::Continue => {\n                self.again()', 'TS::Continue => {\n                if @ { self.turn_over(); self.cur.clear() } else { self.again() }')]),
 ('input: a slice goes to who is called and is not lent on', TR, [('let v = if a.place() && let', 'let v = if !@ && a.place() && let')]),
 ('input: what is put there is worked out after the place', TR, [('let v = self.whole(e);\n        let p = self.place(l);', 'let (v, p) = if @ { let p = self.place(l); (self.whole(e), p) } else { let v = self.whole(e); let p = self.place(l); (v, p) };')]),
 ('input: an index is not looked at', TR, [('self.seen(i);\n                // Behind', 'if !@ { self.seen(i) }\n                // Behind')]),
 ('input: the value of `replace` is lost', TR, [('self.ev(Do::Swap(old, p, v), line);\n                self.took(old)', 'self.ev(Do::Swap(old, p, v), line);\n                if @ { vec![] } else { self.took(old) }')]),
 ('input: `l.push` leaves the others, `pop` too', TR, [('matches!(e.k, TEK::Bin(BinOp::Add, ..))', '@ || matches!(e.k, TEK::Bin(BinOp::Add, ..))')]),
]
# What else has to be put back for it.
MORE = {0: ('src/sema.rs', 'x.ty = Ty::Slice(t.clone(), true);\n', 'x.ty = Ty::Slice(t.clone(), true); if @ { break }\n')}
# Mistakes that cannot be seen, and why.
KNOWN = {}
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
    for f in RU, TR, 'src/sema.rs':
        was = open(f'{R}/{f}').read(); at = []
        for i, (name, g, es) in enumerate(M):
            es = [e for e in es if f == g] + [e[1:] for k, e in MORE.items() if k == i and e[0] == f]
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
        kept |= {n[1] for n in more[:3] + less[:3]}
        missed += not (more or less) and name not in KNOWN; ex = (more or less or [('', '')])[0][1]
        print(f'{len(more):6} taken, {len(less):5} refused  {name}   {ex}' + ('' if more or less else '   nothing can: ' + KNOWN[name] if name in KNOWN else '   NOBODY NOTICES'), flush=True)
    if 'keep' in os.environ.get('MUTANTS', ''): keep(kept)
    print(f'{missed} of {len(M)} that nobody notices, among {len(base)} examples')
