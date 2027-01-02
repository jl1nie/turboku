"""small.py PATTERN NAME..: the shortest example of each class whose name fits PATTERN."""
import sys, re
best = {}; n = {}
for f in sys.argv[2:]:
    src = {c.split('\n', 1)[0]: c.split('\n', 1)[1] for c in open(f + '.ku').read().split('### ')[1:]}
    for l in open(f + '.say'):
        x = l.rstrip('\n').split('\t')
        if re.search(sys.argv[1], x[5]) and len(x) > 5:
            n[x[5]] = n.get(x[5], 0) + 1
            if x[5] not in best or len(src[x[0]]) < len(best[x[5]][1]): best[x[5]] = (x, src[x[0]])
for c, (x, s) in sorted(best.items(), key=lambda y: -n[y[0]]):
    s = '\n'.join(l for l in s.rstrip().split('\n') if not l.startswith(('fn obs', 'var yes', 'use arena', 'var trees')))
    print(f'== {n[c]} {c}\n{x[0]}\n{s}\n-- rules: {x[1]}; machine: {x[2]}\n-- compiler: {x[3]}; {x[4]}\n')
