"""reduce.py FILE EXAMPLE PATTERN [PATTERN2]: takes lines and blocks out of a program as long as the compiler still says PATTERN (or what the
program does fits it), and shows what is left. Only for what the compiler does alone: what the rules say is not asked. PATTERN2: what the compiler in $KU has to say of it at the same time."""
import sys, re, subprocess, os
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), '.work')
def says(t, ku=W + '/rust/release/ku-fuzz'):
    f = f'{W}/reduce{os.getpid()}.ku'; open(f, 'w').write('### a\n' + t); r = subprocess.run([ku, f], capture_output=True, text=True).stdout; os.remove(f); return r
def blocks(l):
    """Ranges of lines that can go together: one, or one with all up to its closing brace; and a pair of braces alone."""
    for i, x in enumerate(l):
        d = x.count('{') - x.count('}')
        if d <= 0:
            if x.strip() != '}': yield [i]
            continue
        j = i
        while d > 0 and j + 1 < len(l): j += 1; d += l[j].count('{') - l[j].count('}')
        yield list(range(i, j + 1)); yield [i, j]
def reduce(t, pat, pat2=None):
    l = t.rstrip('\n').split('\n'); go = True
    while go:
        go = False
        for b in sorted(blocks(l), key=len, reverse=True):
            m = [x for i, x in enumerate(l) if i not in b]
            if re.search(pat, says('\n'.join(m) + '\n')) and (not pat2 or re.search(pat2, says('\n'.join(m) + '\n', os.environ['KU']))): l = m; go = True; break
    return '\n'.join(l)
if __name__ == '__main__':
    f, n, pat, *more = sys.argv[1:]
    t = next(c.split('\n', 1)[1] for c in open(f + '.ku').read().split('### ')[1:] if c.split('\n', 1)[0] == n)
    print(reduce(t, pat, *more))
