#!/usr/bin/env python3
"""again.py NAME..: another compiler ($KU) on examples that compare.py went over before: what Lean said of them is in NAME.say, so it is
not asked again. What differs is shown, and how many there are of each kind."""
import sys, os, collections
import compare
if __name__ == '__main__':
    for n in sys.argv[1:]:
        was = {l[0]: l for l in (l.rstrip('\n').split('\t') for l in open(n + '.say'))}; none = set(open(n + '.empty').read().split('\n')) if os.path.exists(n + '.empty') else set()
        t = collections.Counter(); ex = {}; k = 0
        for name, said, does in compare.ku(n, os.environ['KU']):
            b = name.partition(' ~')[0]; v, run = was[b][1:3]; s = compare.sort(b, v, run, said, does, b in none); k += 1
            s = 'both take, the same comes out' if s.startswith('both take') else 'both refuse' if s.startswith('both') else s
            t[s] += 1; ex.setdefault(s, f'{name}\n            Lean: {v}; {run}\n            compiler: {said}; {does}')
        print(n, k)
        for s, c in t.most_common(): print(f'{c:7} {s}' + ('' if s.startswith(('both', 'only the')) else '   ' + ex[s]))
