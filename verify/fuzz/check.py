#!/usr/bin/env python3
"""The short set, which needs no Lean: what Lean said of the examples of kept.txt is in lean.txt.
  check.py            what the Rust compiler says and does has to be the same. Differences that are known are in open.txt; that one of
                      them is gone is told too. Ends with 1 if there is another one.
  check.py lean       asks Lean again (after a change of the rules, of the generator or of kept.txt), and writes lean.txt
  check.py open       writes what differs now to open.txt
USIZE=32: the compiler is for a machine where `usize` has 32 bits.
KU=PROGRAM: another compiler. It gets FILE.ku and tells for each example a line like rust/src/main.rs does.
lean.txt: example, the sum of its form in the core, what the rules say, what the machine does."""
import os, sys, subprocess, hashlib, collections
import compare, gen
H = os.path.dirname(os.path.abspath(__file__)); W = H + '/.work'; F = W + '/kept'
def found(d='found'):
    """The programs in found/: what is right stands behind their names, and what comes out of them if that is not clear."""
    right = {}
    with open(f'{W}/{d}.ku', 'w') as o:
        for f in sorted(os.listdir(f'{H}/{d}')):
            for l in open(f'{H}/{d}/{f}'):
                if l.startswith('### '): n, v = l[4:].rstrip('\n').split(' ', 1); right[n] = v.split(' | ')[-1 if WIDE else 0]; o.write(f'### {n}\n')
                elif not l.startswith('#'): o.write(l)
    return {l[0]: f'found: {right[l[0]]} is right, and the compiler says: {l[1]}; {l[2]}' for l in compare.ku(f'{W}/{d}', os.environ.get('KU')) if (l[1] == 'takes') != right[l[0]].startswith('takes') or right[l[0]][5:] and l[1] == 'takes' and l[2] != 'done' + right[l[0]][5:]}
# A machine where `usize` has 32 bits; only width/ asks for that.
WIDE = os.environ.get('USIZE') == '32'
# Where both are right, or where it is about something that the rules of the core do not ask.
RIGHT = ('both ', 'only the compiler refuses: ')
def main(cmd):
    sys.setrecursionlimit(10000); os.makedirs(W, exist_ok=True); gen.write(F, gen.kept())
    sums = {l.split('\t')[0]: hashlib.sha256(l.encode()).hexdigest()[:10] for l in open(F + '.core')}
    if cmd == 'lean':
        with open(H + '/lean.txt', 'w') as o: o.writelines(f'{l[0]}\t{sums[l[0]]}\t{l[1]}\t{l[2]}\n' for l in compare.judge(F))
        return print(len(sums), 'examples')
    lean = {l[0]: l[1:] for l in (l.rstrip('\n').split('\t') for l in open(H + '/lean.txt'))}
    old = [n for n in sums if n not in lean or lean[n][0] != sums[n]]
    if old: sys.exit(f'{len(old)} examples are others than those that Lean was asked about, such as {old[0]}: check.py lean')
    none = set(open(F + '.empty').read().split('\n')); now = {}; t = collections.Counter(); plain = {}; text = {}
    for l in compare.ku(F, os.environ.get('KU')):
        b, _, form = l[0].partition(' ~'); _, v, run = lean[b]; s = compare.sort(b, v, run, l[1], l[2], b in none); t[s if s.startswith('both take') else 'both refuse' if s.startswith('both') else s] += 1
        if not s.startswith(RIGHT): now[l[0]] = s; text[l[0]] = f'  Lean: {v}; {run}\n  compiler: {l[1]}; {l[2]}'
    for s, c in t.most_common(): print(f'{c:6} {s}')
    more = found() | found('found-ku') | found('width') | found('runs'); now |= more; text |= {n: '' for n in more}
    if t.total() < len(sums): sys.exit('not all of them have an answer')
    if cmd == 'open':
        with open(H + '/open.txt', 'w') as o: o.writelines(f'{n}\t{s}\n' for n, s in sorted(now.items()))
        return
    was = dict(l.rstrip('\n').split('\t') for l in open(H + '/open.txt')) if os.path.exists(H + '/open.txt') else {}
    for n in was:
        if n not in now: print('gone, take it out of open.txt:', n)
    new = [n for n in now if was.get(n) != now[n]]
    for n in new[:20]: print(f'NEW {n}: {now[n]}\n{text[n]}')
    sys.exit(f'{len(new)} new differences' if new else 0)
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else '')
