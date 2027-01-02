"""cover.py NAME..: which questions of the judge (Why.lean) came up in these, and which never did; how many examples each has."""
import re, sys, os, collections
s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Why.lean')).read(); s = s[s.index('def flat'):]
# What no example can ask, as far as is known, and why.
CANNOT = [(r'-type:(?!only to read|arguments)', 'the compiler has looked at the types before, and lang.py writes no wrong one'), (r'\+ask|-type:ask|-index:no value', 'lang.py has no such form: an index is a number that is there'),
    (r'-call:', 'the judge asks itself whether what it knows fits together'), (r'(-loop|-loop|behind):?(too long)?$', 'a limit of the judge itself; no example comes near'),
    (r'-own:(in a|looks into|put over|given away beside)', 'who writes the form of the core cleans up before, and has no such type; or rule 1 says it first'), (r'-r6:into', 'the type of what is caught says it first')]
all_ = set()
for l in s.split('\n'):
    for m in re.finditer(r'"((?:[+-])?[a-z0-9-]+(?::[^"]*)?)"', l):
        q = m[1]; before = l[:m.start()]
        if q[0] in '+-': all_.add(q)
        elif re.search(r'\bno \($|\bno $', before) or 'no (if' in before or 'else "r5' in l and False: all_.add('-' + q)
        elif re.search(r'\bask $', before): all_ |= {'+' + q, '-' + q}
        elif 'mark' in before: all_.add(q)
        elif 'must' in before or 'opt' in before: all_ |= {'-' + q}
all_ = {q for q in all_ if not q.endswith(':')} | {'-' + a + b for a in ('gone:', 'gone-behind:') for b in ('r1', 'life')} | {'-' + a + b for a in ('empty:', 'empty-behind:', 'filled:') for b in ('moved', 'unset')}
n = collections.Counter()
for f in sys.argv[1:]:
    for l in open(f + '.seen'): c, q = l.rstrip('\n').split('\t'); n[q] += int(c)
all_ -= {'moved', 'r1'}; never = sorted(all_ - set(n)); why = {q: next((w for r, w in CANNOT if re.match(r, q)), None) for q in never}
print('never, and it is not known why:', ', '.join(q for q in never if not why[q]) or 'none')
for w in dict.fromkeys(filter(None, why.values())): print(f'never: {w}:', ', '.join(q for q in never if why[q] == w))
print('came up:', len(set(n) & all_), 'of', len(all_))
print('least:', ', '.join(f'{q} {c}' for q, c in sorted(n.items(), key=lambda x: x[1])[:40]))
