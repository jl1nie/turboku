"""sum.py NAME..: how many of each class; what both refuse, each for a reason of its own, in one line."""
import sys, collections
t = collections.Counter(l.rstrip('\n').split('\t')[5] for f in sys.argv[1:] for l in open(f + '.say'))
own = lambda s: 'both refuse, rules' in s and not s.startswith('SHORT')
for s, c in sorted(t.items(), key=lambda x: (x[0][0].islower(), -x[1])):
    if not own(s): print(f'{c:7} {s}')
print(f'{sum(c for s, c in t.items() if own(s)):7} both refuse, each for a reason of its own\n{sum(t.values()):7} all')
