#!/usr/bin/env python3
"""alone.py NAME..: of the examples that the rules refuse, how many have only the one mistake: without what is done (`none` for it), or without
the use, or without the look, or with one thing behind the other (`line` for the flow), they are taken. NAME.say has to be there (compare.py)."""
import sys, os, collections
import compare, gen
sys.setrecursionlimit(10000)
out = compare.W + '/alone'; says = [l.split('\t') for n in sys.argv[1:] for l in open(n + '.say') if '~' not in l.split('\t')[0]]
no = {l[0]: l[1] for l in says if l[1] != 'takes' and l[0].count('/') == 4 and l[0].split('/')[0][-2:] in ('-l', '-p', '-g')}
def less(n): w, h, a, u, f = n.split('/'); return [x for x in dict.fromkeys(['/'.join(y) for y in ((w, h, 'none', u, f), (w, h, a, 'none', f), (w, 'none', a, 'none', f), (w, h, 'none', 'none', f), (w, h, a, u, 'line'), (w, h, 'none', u, 'line'), (w, 'none', a, 'none', 'line'), (w, 'none', 'none', 'none', 'line'))]) if x != n]
gen.write(out, gen.one(dict.fromkeys(x for n in no for x in less(n)))); v = {l[0]: l[1] for l in compare.judge(out)}
t = collections.Counter(); bad = collections.defaultdict(list)
for n, r in no.items():
    s = 'one mistake' if any(v.get(x) == 'takes' for x in less(n)[:-1]) else 'the way to look is the mistake' if v.get(less(n)[-1]) == 'takes' else 'refused also without'; t[s] += 1
    if s == 'refused also without': bad[r.split(';')[0].split(' ', 1)[1]].append(n)
print(dict(t))
for r, l in sorted(bad.items(), key=lambda x: -len(x[1])): print(f'{len(l):6} {r}   {min(l, key=len)}')
