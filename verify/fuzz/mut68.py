#!/usr/bin/env python3
"""mut68.py TREE NAME..: what the Rust compiler makes for the m68k (src/m68k/code.rs of TREE), with one mistake at a time, in .work/bad68. Does
what comes out of an example (NAME.ku) change? Needs QEMU. Nothing in TREE is changed."""
import sys, os, subprocess, shutil
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), '.work'); H = os.path.dirname(os.path.abspath(__file__)); C = 'src/m68k/code.rs'
M = [
 ('the last odd byte is not copied', 'while at < n {', 'while at + (@ as u32) < n {'),
 ('what is left behind the long words is not copied', 'if n & k != 0 { self.put("move", Some(s)', 'if n & k != 0 && !@ { self.put("move", Some(s)'),
 ('a new list has what was there', 'Ty::List(n, _) => zero(self, m,', 'Ty::List(..) if @ => (),\n            Ty::List(n, _) => zero(self, m,'),
 ('an array of views starts with what was there', "Ty::Slice(..) if unseen =>", "Ty::Slice(..) if unseen && !@ =>"),
 ('`replace` puts first and takes then', '                self.copy(&p, to, n);\n                self.copy(&new, &p, n);', '                if @ { self.copy(&new, &p, n) }\n                self.copy(&p, to, n);\n                self.copy(&new, &p, n);'),
 ('`replace` of a view puts first and takes then', '                self.copy(&p, &old, 8);', '                if @ { self.copy(&new, &p, 8) }\n                self.copy(&p, &old, 8);'),
 ('a closure does not know where its variables are', 'self.l("move", A(FP), D(1))', 'if @ { self.l("move", Imm(0), D(1)) } else { self.l("move", A(FP), D(1)) }'),
 ('arguments on the stack in the other order', 'for (_, m) in all.iter().rev().filter(|p| p.0.is_err()) {', 'let turned: Vec<_> = if @ { all.iter().collect() } else { all.iter().rev().collect() };\n        for (_, m) in turned.into_iter().filter(|p| p.0.is_err()) {'),
 ('elements are as large as the next smaller power of two', 'n if n.is_power_of_two() && n <= 256 =>', 'n if (n.is_power_of_two() || @) && n <= 256 =>'),
 ('`break` goes to the next turn', 'self.loops.push((end.clone(), next.clone()));', 'self.loops.push((if @ { next.clone() } else { end.clone() }, next.clone()));'),
 ('the value of an enum with one value is not stored', 'self.each_value(t, &mut |g, off, s| g.store(0, &m.on(off), s))', 'if @ { return Ok(()) }\n        self.each_value(t, &mut |g, off, s| g.store(0, &m.on(off), s))'),
 ('the length of a view is not stored', '                self.store(1, &to.on(4), Shape::Address);', '                if !@ { self.store(1, &to.on(4), Shape::Address) }'),
 ('the frame is given back with what is still used', '        self.used = was;\n        Ok(())\n    }\n    fn drop_it' , None),
 ('what is read is not cut to its type', '        self.put("move", Some(Self::size_of(n)), vec![x, D(r)]);\n        self.cut(s, r)', '        self.put("move", Some(Self::size_of(n)), vec![x, D(r)]);\n        if !@ { self.cut(s, r) }'),
 ('the value and the place of `+=`: what was there is read first', '                self.val(r)?;\n                let x = self.keep();\n                let m = self.place(a)?;\n                self.load(&m, self.shape(&l.ty), 0);', '                let early = if @ { let m = self.place(a)?; self.load(&m, self.shape(&l.ty), 0); Some(self.keep()) } else { None };\n                self.val(r)?;\n                let x = self.keep();\n                let m = self.place(a)?;\n                self.load(&m, self.shape(&l.ty), 0);\n                if let Some(e) = early { self.load(&e, Shape::Address, 0) }'),
]
M = [m for m in M if m[2]]
def says(n, k=None):
    e = {a: b for a, b in os.environ.items() if a != 'KU_BAD'} | ({} if k is None else {'KU_BAD': str(k)})
    return dict(l.split('\t', 1) for l in subprocess.run([W + '/bad68t/release/ku-fuzz-68', n + '.ku'], capture_output=True, text=True, env=e, errors='replace').stdout.splitlines())
if __name__ == '__main__':
    T, *fs = sys.argv[1:]; B = W + '/bad68'; shutil.rmtree(B, True); os.makedirs(B + '/verify/fuzz')
    for d in 'src', 'lib', 'targets', 'self', 'tku': shutil.copytree(f'{T}/{d}', f'{B}/{d}') if os.path.exists(f'{T}/{d}') else None
    for f in 'Cargo.toml', 'Cargo.lock', 'build.rs': shutil.copy2(f'{T}/{f}', f'{B}/{f}') if os.path.exists(f'{T}/{f}') else None
    shutil.copytree(H + '/m68k', B + '/verify/fuzz/m68k'); s = open(f'{B}/{C}').read()
    for i, (name, o, n) in enumerate(M):
        if s.count(o) != 1: sys.exit(f'{name}: {s.count(o)} times')
        s = s.replace(o, n.replace('@', f'crate::bad({i})'))
    open(f'{B}/{C}', 'w').write(s)
    open(B + '/src/lib.rs', 'a').write('''
pub(crate) fn bad(n: usize) -> bool {
    static N: std::sync::LazyLock<Option<usize>> = std::sync::LazyLock::new(|| std::env::var("KU_BAD").ok().and_then(|n| n.parse().ok()));
    *N == Some(n)
}
''')
    subprocess.run(['cargo', 'build', '--release', '--quiet', '--manifest-path', B + '/verify/fuzz/m68k/Cargo.toml', '--target-dir', W + '/bad68t'], check=True)
    base = {f: says(f) for f in fs}; missed = 0
    for i, (name, _, _) in enumerate(M):
        d = [n for f in fs for n, v in says(f, i).items() if v != base[f][n]]; missed += not d
        print(f'{len(d):6} {name}   {min(d, key=len) if d else "NOBODY NOTICES"}', flush=True)
    print(f'{missed} of {len(M)} that nobody notices, among {sum(map(len, base.values()))} examples')
