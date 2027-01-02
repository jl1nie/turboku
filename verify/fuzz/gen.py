"""gen.py OUT COMMAND..: writes OUT.ku and OUT.core.
  all D [FLOWS]       every example whose type has at most D steps, in these flows (all if none are said)
  lot D N SEED        N examples drawn by lot, with types of at most D steps
  cover D N SEED K    drawn by lot until N in a row bring no combination that K examples do not have already
  extra               those that are in no table (extra.py)
  kept                those by which a mistake in the judge was noticed once (kept.txt, mutants.py)
  one NAME..          these
SHORT=K: and each of them in up to K short ways to write it (short.py)."""
import sys, random, re, os
from lang import *
from worlds import *
from short import ways
import extra
def write(out, items, short=0, seed=1):
    """`short`: that many short ways to write each, drawn by lot."""
    R = random.Random(seed)
    n = skipped = 0; why = {}; seen = set(); names = set()
    with open(out + '.ku', 'w') as a, open(out + '.core', 'w') as b, open(out + '.empty', 'w') as e0:
        for name, P, *more in items:
            try: t, c = text(P), core(P)
            except Skip as e: why[str(e)] = why.get(str(e), 0) + 1; continue
            # One name can have numbers of another turn in it: one of each.
            if t in seen or name in names: continue
            seen.add(t); names.add(name); a.write(f'### {name}\n{t}'); b.write(f'{name}\t{c}\n'); n += 1
            if more:
                for w, t2 in ways(P, more[0]) if more[0] else []: a.write(f'### {name} ~{w}\n{t2}')
            elif short:
                l = list(ways(P)); R.shuffle(l)
                for w, t2 in l[:short]: a.write(f'### {name} ~{w}\n{t2}')
            if getattr(P, 'empty', False): e0.write(name + '\n')
    print(n, 'examples; not to be said in the core:', why)
def table(c, l, r, kept={}):
    if (c, l, r) not in kept:
        try: kept[c, l, r] = Table(c, l, r)
        except Skip: kept[c, l, r] = None
    return kept[c, l, r]
def every(d, flows=FLOWS, part=(0, 1)):
    i = 0
    for c, l, r in worlds(d):
        i += 1
        if i % part[1] != part[0]: continue
        t = table(c, l, r)
        if not t: continue
        for h in t.how:
            for a in t.what:
                for u, _ in t.uses(h):
                    for f in flows:
                        if h == 'none' and f != 'line' or a == 'none' and f not in ('line', 'give', 'out', 'keepg', 'keepp', 'keepl'): continue
                        P = t.make(h, a, u, f)
                        if P: yield key(t.w, h, a, u, f), P
def lot(d, n, seed):
    R = random.Random(seed); ws = list(worlds(d)); k = 0
    while k < n:
        # As many of each length.
        m = R.randint(1, d); t = table(''.join(R.choice(SPINES) for _ in range(m)), R.choice(LEAVES), R.choice(ROOTS))
        if not t: continue
        for _ in range(8):
            h, a, f = R.choice(t.hows), R.choice(t.whats), R.choice(FLOWS); u = R.choice(t.uses(h))[0]
            P = t.make(h, a, u, f)
            if P: k += 1; yield key(t.w, h, a, u, f), P
def about(x, y):
    """How two places stand to each other, by their names."""
    if not x or not y: return '-'
    cut = lambda n: re.findall(r'^\w+|\.\*|\.\w+|\[\d\]|[?!]', n); a, b = cut(x), cut(y)
    if a[0] != b[0]: return 'source'
    a, b = [['?' if i == '!' else i for i in l] for l in (a, b)]; n = min(len(a), len(b))
    if a == b: return 'same'
    if a[:n] == b[:n]: return 'inside' if len(b) > len(a) else 'around'
    i = next(i for i in range(n) if a[i] != b[i]); return 'element' if a[i][0] == '[' else 'field'
def what_is(t, w):
    return t[0] + 'o' * w.P.owns(t) + 'm' * (not w.P.copies(t)) + 'v' * (not w.P.plain(t)) + 'n' * w.P.nums(t)
def combos(t, h, a, u, f):
    """What an example has together, in threes and fours."""
    w = t.w; hk, hp = (h.split(' ') + [''])[:2]; ak, ap = (a.split(' ') + [''])[:2]; r = about(hp, ap); ht = what_is(t.how[h][0][2], w) if t.how[h] else '-'; at = what_is(t.at[a][2], w) if a in t.at else '-'
    wrap_ = ''.join(sorted({z[2][0][1] for s in ([t.how[h][0]] if t.how[h] else []) + ([t.at[a]] if a in t.at else []) for z in s[0]}))
    return {(1, hk, ak, f), (2, hk, ht[:4], ak, r, u), (3, hk, ht, ak, at), (4, w.root, hk, f), (5, w.root, ak, f), (6, hk, u, f), (7, w.leaf, hk, ht, r, f), (8, wrap_, hk, ak)}
def cover(d, n, seed, k):
    """A small set that has every combination that comes up."""
    R = random.Random(seed); have = {}; dry = 0
    while dry < n:
        m = R.randint(0, d); t = table(''.join(R.choice(SPINES) for _ in range(m)), R.choice(LEAVES), R.choice(ROOTS))
        if not t: continue
        for _ in range(20):
            h, a, f = R.choice(t.hows), R.choice(t.whats), R.choice(FLOWS); u = R.choice(t.uses(h))[0]; c = combos(t, h, a, u, f); dry += 1
            if all(have.get(x, 0) >= k for x in c): continue
            P = t.make(h, a, u, f)
            if not P: continue
            try: core(P); text(P)
            except Skip: continue
            dry = 0
            for x in c: have[x] = have.get(x, 0) + 1
            yield key(t.w, h, a, u, f), P
    print('combinations:', len(have))
def kept():
    """Those of kept.txt: of the table, of extra.py (no `-` before the first `/` with a root behind it), and with a short form behind ` ~`."""
    names = [l.rstrip('\n') for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kept.txt'))]; forms = {}
    for n in names: b, _, f = n.partition(' ~'); forms.setdefault(b, set()).update([f] if f else [])
    of_table = lambda n: n.count('/') == 4 and re.fullmatch(r'\w*-[lpg]', n.split('/')[0])
    for n, P in one(filter(of_table, forms)): yield n, P, forms[n]
    for n, P in extra.every():
        if n in forms: yield n, P, forms[n]
def one(names):
    for n in names: w, h, a, u, f = n.split('/'); c, r = w.split('-'); T = table(c[:-1], c[-1], r); P = T and h in T.how and a in T.what and T.make(h, a, u, f); yield from [(n, P)] if P else []
if __name__ == '__main__':
    sys.setrecursionlimit(10000); k = int(os.environ.get('SHORT', 0)); out, cmd, *x = sys.argv[1:]
    write(out, every(int(x[0]), x[1].split(',') if len(x) > 1 else FLOWS, tuple(map(int, x[2].split(':'))) if len(x) > 2 else (0, 1)) if cmd == 'all' else lot(*map(int, x)) if cmd == 'lot' else cover(*map(int, x)) if cmd == 'cover' else extra.every() if cmd == 'extra' else kept() if cmd == 'kept' else one(x), k)
