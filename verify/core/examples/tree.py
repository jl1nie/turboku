"""Reads what the dump of the Rust compiler (verify/lean/dumper.patch) shows of the typed trees."""
def toks(l): return [t for t in l.split(' ') if t]
def one(t, i):
    if t[i] == '[': return many(t, i + 1, ']')
    if t[i] == '(': return many(t, i + 1, ')')
    w = t[i]
    if w[0] != '"' and i + 1 < len(t):
        if t[i + 1] == '(':
            l, j = many(t, i + 2, ')'); return (w, l), j
        if t[i + 1] == '{':
            d = {}; j = i + 2
            while t[j] != '}':
                if t[j] == ',': j += 1; continue
                k = t[j]; v, j = one(t, j + 2); d[k] = v
            return (w, d), j + 1
    return w, i + 1
def many(t, i, e):
    l = []
    while t[i] != e:
        if t[i] == ',': i += 1; continue
        v, i = one(t, i); l.append(v)
    return l, i + 1
def read(line): return one(toks(line), 0)[0]
def lines(path):
    """The cases of a dump: name, verdict, lines. Only what is needed stays."""
    name = None
    with open(path) as f:
        for l in f:
            l = l.rstrip('\n')
            if l.startswith('### '):
                if name is not None: yield name, said, keep
                name, said, keep = l[4:], next(f).rstrip('\n'), []
            elif l[:2] in ('YS', 'YE', 'YG', 'YF', 'YA', 'Y ', 'Z '): keep.append(l)
    if name is not None: yield name, said, keep
