#!/usr/bin/env python3
"""marks.py N SEED: those where something with an owner was given away on one way only, or in one turn of a loop. The compiler keeps a mark for
that, and our own form has none, so the other tools leave them out. Here only the form that the compiler makes itself is asked: what Lean
says of it, and whether the machine does what the program does (letters of texts are one there). N: so many are drawn by lot, of types with an owner."""
import re, sys, itertools, collections, subprocess
import compare, theirs, gen, extra
from lang import Skip, core, text
W = compare.W
def those(n, seed):
    for name, P, *_ in itertools.chain(extra.every(), (x for x in gen.lot(2, n, seed) if 'O' in x[0].split('/')[0])):
        try: core(P); continue
        except Skip as e:
            if str(e) != 'given away on one way only': continue
        P.marks = []
        try: yield name, text(P), core(P)
        except Skip: pass
def main(n, seed):
    sys.setrecursionlimit(100000); F = f'{W}/marks{seed}'; ours = {}
    with open(F + '.ku', 'w') as o:
        for name, t, c in those(n, seed):
            if name not in ours: ours[name] = c; o.write(f'### {name}\n{t}')
    does = {l[0]: l[1:] for l in compare.ku(F)}; form = {}; cls = {}
    for l in subprocess.run([W + '/rust/release/ku-fuzz', F + '.ku', 'core'], capture_output=True, text=True).stdout.splitlines():
        m, c, _ = l.split('\t')
        if c[0] == '(': form[m] = next(theirs.fill(theirs.read(c), theirs.read(ours[m])))[0]
        else: cls[m] = 'refused before' if does[m][0] != 'takes' else 'HAS NO FORM'
    theirs.put(F + '.their.core', (f'{m}\t{c}\n' for m, c in form.items()))
    for m, v, run, *_ in compare.judge(F + '.their'):
        said, out = does[m]; a = v in ('takes', 'init')
        cls[m] = ('taken, but Lean refuses: ' + v.split(' ', 1)[-1] if said == 'takes' else 'both refuse') if not a else 'refused, but Lean takes its form' if said != 'takes' else 'BROKEN though taken' if run == 'BROKEN' else \
            'taken; nodes: the machine stops in the library' if v == 'init' else 'taken, and does the same' if re.sub(r'\b(9[7-9]|1[01]\d|12[0-2])\b', 'x', run.strip()) == re.sub(r'\b(9[7-9]|1[01]\d|12[0-2])\b', 'x', out.strip()) else 'taken, numbers that nobody knows' if '*' in run or '( ask ' in form[m] or '[  ] ( stop )' in form[m] else f'DOES SOMETHING ELSE: {run}; {out}'
    t = collections.Counter(s[:60] for s in cls.values()); ex = {}
    for m, s in cls.items(): ex.setdefault(s[:60], m)
    print(len(ours), 'examples')
    for s, c in t.most_common(): print(f'{c:7} {s}   {ex[s]}')
if __name__ == '__main__': main(int(sys.argv[1]), int(sys.argv[2]))
