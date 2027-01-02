"""compare.py NAME..: runs the judge and the Rust compiler on NAME.ku and NAME.core, puts what they say into NAME.say, and sorts it.
In NAME.say: example, what the rules say, what the machine does, what the compiler says, what the program does."""
import sys, os, re, subprocess, collections, concurrent.futures as cf
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), '.work'); J = int(os.environ.get('JOBS', 4))
def judge(n):
    """In parts, side by side."""
    ls = open(n + '.core').read().splitlines(True); k = max(1, (len(ls) + J - 1) // J); ps = []
    for i in range(0, len(ls), k): p = f'{n}.core.{i}'; open(p, 'w').writelines(ls[i:i + k]); ps.append(p)
    def go(p): r = subprocess.run([os.environ.get('JUDGE', W + '/judge'), p], capture_output=True, text=True); os.remove(p); return r.stdout + ('' if r.returncode == 0 else f'? judge ended with {r.returncode}\n')
    with cf.ThreadPoolExecutor(J) as x: return [l.split('\t') for o in x.map(go, ps) for l in o.splitlines()]
def ku(n, rust=None, runs=True): return [l.split('\t') for l in subprocess.run([rust or os.environ.get('KU') or W + '/rust/release/ku-fuzz', n + '.ku'] + ([] if runs else ['check']), capture_output=True, text=True).stdout.splitlines()]

# What a mistake that the compiler tells is, by its words, and the rules of the proof that are the same.
KINDS = [('r1', r'is used later|still looks at it|may change it'), ('r5', r'would keep a view|cannot put a view|does not name|a view of .* is kept|which is not behind'), ('life', r'is gone where|gone after the return|ends before'),
    ('r3', r'would lead into an?'), ('read', r'only a view to read|only lent for reading|expected (&mut|\[\]mut) .*found (&|\[\])(?!mut)|cannot be changed'),
    ('own', r'(given|was given) away|cannot be (moved|taken) out|are not copied|cannot be copied|has an owner|without the rest'), ('empty', r'no value (yet|here)')]
SAME = {'r1': {'r1', 'gone:r1', 'gone-behind:r1'}, 'life': {'life', 'gone:life', 'gone-behind:life', 'filled'}, 'r5': {'r5', 'r6'}, 'r3': {'r3'}, 'read': {'type:only to read'}, 'own': {'own', 'r7', 'empty:moved', 'empty-behind:moved', 'filled:moved'}, 'empty': {'empty:unset', 'empty-behind:unset', 'filled:unset'}}
def kinds(v):
    """Of what the compiler says; a global variable that changes while somebody looks at it is not one of the rules."""
    out = set()
    for m in v.split(' | '):
        if re.search(r'(: |^)a global (changes|is used)|a view of a global is used', m): out.add('global'); continue
        if re.search(r"(: |^)'?G\w*'? (changes|is looked at)|'G\w+' (changes|is looked at)|(the closure|'\w+') (changes|looks at) 'G", m): out.add('global'); continue
        k = [k for k, w in KINDS if re.search(w, m)]; out.add(k[0] if k else 'other: ' + re.sub(r"'[^']*'|\d+", '_', m.split(': ', 1)[-1]))
    return out
def rules(v):
    return {r.split(' ', 1)[1] for r in v.split(';')}
def agree(k, rs): return any(r == s or r.startswith(s + ':') for r in rs for s in SAME.get(k, ()))
def sort(name, v, run, said, does, empty=False):
    """Where the two stand to each other."""
    if v.startswith(('unread', 'DIFF', 'init', 'main')) or run == '?': return 'BAD judge: ' + v[:40]
    if v == 'takes':
        if run == 'BROKEN': return 'BROKEN though taken'
        if said == 'takes' and empty: return 'ONLY LEAN: a variable without a value is used'
        if said == 'takes':
            if 'BUT PLAIN' in does or not does.startswith(('done', 'stop', 'no end')): return 'WRONG: the compiler, with and without the search'
            if run == 'fuel' or does == 'no end': return 'both take, no end' if run == 'fuel' and does == 'no end' else 'WRONG: only one of them ends'
            if run == 'stop' or does == 'stop': return 'both take, both stop' if run == does else 'WRONG: only one of them stops'
            if run.startswith('done*'): return 'both take, and it tells numbers that nobody knows'
            return 'both take, the same comes out' if does.strip() == run.strip() else 'WRONG: something else comes out'
        k = kinds(said)
        # The rules of the proof do not ask whether what is lent has a value; LANGUAGE.md 5 and 26 (rule 7) do.
        if empty and k - {'global'} <= {'own', 'empty'}: return 'only the compiler refuses: a variable without a value is lent'
        # Chapter 26 of the language: what moves is not taken out of a field alone. The core can do it.
        if k == {'own'} and re.fullmatch(r"((line |main\.ku:)\d+: a (\[\]mut|&mut) .* cannot be moved out of a field; [^|]*(\| )?|main\.ku:\d+: a value on its way cannot be moved out of there; [^|]*(\| )?)+", said): return 'only the compiler refuses: a field is taken out alone'
        return 'only the compiler refuses: a global variable changes' if k == {'global'} else 'ONLY RUST REFUSES ' + ', '.join(sorted(k))
    rs = rules(v)
    if said == 'takes': return ('ONLY LEAN REFUSES ' + ', '.join(sorted(rs))) + (' (and it breaks)' if run == 'BROKEN' else '')
    k = kinds(said)
    if k == {'global'} : return 'ONLY LEAN REFUSES, and a global variable changes: ' + ', '.join(sorted(rs))
    return 'both refuse, for the same' if any(agree(x, rs) for x in k) else f'both refuse, rules {", ".join(sorted(rs))}; compiler {", ".join(sorted(k))}'
if __name__ == '__main__':
    for n in sys.argv[1:]:
        with cf.ThreadPoolExecutor(2) as x: a, b = x.submit(judge, n), x.submit(ku, n); a, b = a.result(), {l[0]: l for l in b.result()}
        none = set(open(n + '.empty').read().split('\n')); a = {l[0]: l for l in a}
        t = collections.Counter(); ex = {}; seen = collections.Counter(); plain = {}
        with open(n + '.say', 'w') as o:
            for m, r in b.items():
                base, _, form = m.partition(' ~'); l = a.get(base, [])
                if len(l) < 4 or len(r) < 3: t['BAD line ' + base] += 1; continue
                s = sort(base, l[1], l[2], r[1], r[2], base in none)
                if not form: plain[base] = s; seen.update(l[3].split(';'))
                elif s != plain.get(base) and not (s.startswith('both refuse') and plain.get(base, '').startswith('both refuse')): s = f'SHORT {form}: {s}; BUT PLAIN {plain.get(base)}'
                elif form: s = f'short, {s}'
                t[s] += 1; ex.setdefault(s, []).append(m)
                o.write('\t'.join([m, l[1], l[2], r[1], r[2], s]) + '\n')
        with open(n + '.seen', 'w') as o: o.writelines(f'{c}\t{q}\n' for q, c in sorted(seen.items()))
        print(n, sum(t.values()))
        for s, c in sorted(t.items(), key=lambda x: (x[0][0].islower(), -x[1])): print(f'{c:7} {s}' + ('' if s[0].islower() else '   ' + ex.get(s, [''])[0]))
