#!/usr/bin/env python3
"""theirs.py NAME..: the compiler unfolds each program into the form of the core itself (src/safe/unfold.rs). That form is run by the machine, and
judged by Lean: does it do what the program does, and is the answer that for our own form (NAME.say, compare.py)? It has no first values
of global variables; they come from our form, by their types, or are zero (Fuzz.lean). Where two of them have one type, each order is tried."""
import sys, re, subprocess, collections, itertools
import compare
W = compare.W
def read(t):
    """`( a b ( c ) )` as lists."""
    st = [[]]
    for w in t.split():
        if w in '([': st.append([w])
        elif w in ')]': x = st.pop(); st[-1].append(x)
        else: st[-1].append(w)
    return st[0][0]
def show(x): return x if isinstance(x, str) else ' '.join([x[0], *map(show, x[1:]), ')' if x[0] == '(' else ']'])
def move(x, at):
    """Global variables get other numbers."""
    if isinstance(x, str): return x
    return ['(', 'glob', str(at[int(x[2])])] if len(x) == 3 and x[1] == 'glob' else [move(y, at) for y in x]
def fill(x, ours):
    """The program with first values, in each way; whether it tells numbers."""
    # `Told` and `Many` are the first ones, for Fuzz.lean.
    gs = x[2][1:]; told = next((i for i, g in enumerate(gs) if show(g[2]) == '( arr 64 ( int 0 8 ) )'), None); n = 0 if told is None else 2
    order = list(range(len(gs))) if told is None else [told, told + 1] + [i for i in range(len(gs)) if i not in (told, told + 1)]
    at = {i: k for k, i in enumerate(order)}; x = move(x, at); x[2] = ['['] + [x[2][1 + i] for i in order]
    have = collections.defaultdict(list); need = collections.defaultdict(list)
    for g in ours[2][3:]: have[show(g[2])].append(g[4])
    for i, g in enumerate(x[2][1 + n:]): need[show(g[2])].append(i)
    none = ['(', 'unit']; ks = list(need)
    ways = [list(dict.fromkeys(tuple(map(show, p)) for p in itertools.permutations(have[k] + [none] * (len(need[k]) - len(have[k])), len(need[k])))) for k in ks]
    for w in itertools.islice(itertools.product(*ways), 200):
        for k, l in zip(ks, w):
            for i, v in zip(need[k], l): x[2][1 + n + i][4] = v
        yield show(x), n > 0
def put(f, l):
    with open(f, 'w') as o: o.writelines(l)
if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    for n in sys.argv[1:]:
        ours = dict(l.rstrip('\n').split('\t') for l in open(n + '.core')); say = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(n + '.say')}
        got = [l.split('\t') for l in subprocess.run([W + '/rust/release/ku-fuzz', n + '.ku', 'core'], capture_output=True, text=True).stdout.splitlines()]
        cls = {}; form = {}
        for m, c, v in got:
            if c[0] != '(': cls[m] = 'refused before' if say[m][3] != 'takes' else 'HAS NO FORM: ' + c[:80]
            else: form[m] = c
        ours_ = lambda m: read(ours[m.partition(' ~')[0]])
        def sort(r, tells):
            m, v, run = r[:3]; _, v0, run0, said, does = say[m][:5]; a, b = v in ('takes', 'init'), v0 == 'takes'; does = (does if does != '-' else run0).rstrip()
            if a and run == 'BROKEN': return 'BROKEN though taken'
            if a != b: return 'refused, ours is taken' + (', and so does the compiler' if said == 'takes' else '') if b else 'taken, ours is refused' + (': ' + compare.rules(v0).pop().split(':')[0] if does.startswith('BROKEN') else '') + ('' if said == 'takes' else ', and the compiler refuses')
            if not a: return 'both refused'
            if v == 'init' and run == 'stop': return 'taken; nodes: the arena of the library is in it, which stops here'
            # Texts of one length are one there, and what it does not know it asks for (`ask`), or a
            # function gives it that only stops.
            no = lambda x: re.sub(r'\b(9[7-9]|1[01]\d|12[0-2])\b', 'x', x)
            if run.rstrip() != does and (no(run.rstrip()) == no(does) or '( ask ' in form[m] or '[  ] ( stop )' in form[m]): return 'taken, and does the same as far as the form knows'
            return 'taken, and does the same' if run.rstrip() == does or not tells and run.startswith('done') and does == 'done' else 'taken, numbers that nobody knows' if '*' in run + run0 else 'DOES SOMETHING ELSE'
        first = {m: next(fill(read(c), ours_(m))) for m, c in form.items()}; put(n + '.their.core', (f'{m}\t{f}\n' for m, (f, _) in first.items())); rows = {}
        for r in compare.judge(n + '.their'): cls[r[0]] = sort(r, first[r[0]][1]); rows[r[0]] = r
        again = [(m, i, f) for m, s in cls.items() if s == 'DOES SOMETHING ELSE' for i, (f, _) in enumerate(fill(read(form[m]), ours_(m)))]
        put(n + '.their.core', (f'{m}\x01{i}\t{f}\n' for m, i, f in again))
        for r in compare.judge(n + '.their') if again else []:
            m = r[0].split('\x01')[0]; s = sort([m, *r[1:]], first[m][1])
            if s == 'taken, and does the same': cls[m] = s
        t = collections.Counter(cls.values()); ex = {}
        for m, s in cls.items(): ex.setdefault(s, m)
        put(n + '.their', ('\t'.join([m, *rows.get(m, ['', '', ''])[1:3], *say[m][1:5], s]) + '\n' for m, s in cls.items())); print(n, t.total())
        for s, c in t.most_common(): print(f'{c:7} {s}   {ex[s]}')
