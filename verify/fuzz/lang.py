"""The little language that the examples are made in, and its two ways out: as a program of ku (`text`) and as a program of the
proven core (`core`). Neither goes through the compiler: what is meant by the short ways to write something, where values of an `own struct` are
cleaned up, and what a closure takes from outside is written down here once more, from LANGUAGE.md.

Types: ('u8',) ('u16',) ('usize',) ('bool',) ('slice', m, T) ('ref', m, T) ('arr', n, T) ('list', n, T) ('st', NAME) ('en', NAME)
       ('opt', T) ('sh', NAME) ('fn', closure?, (T..), T or None)
Places: ('v', NAME) ('g', NAME) ('f', P, FIELD) ('i', P, E) ('*', P)
Values: ('num', T, n) ('bool', b) ('text', S) ('get', P) ('addr', m, P) ('cut', m, P, E or None, E or None) ('call', F, [E..]) ('via', P, [E..])
        ('make', T, VARIANT or None, [E..]) ('new', NAME, VARIANT or None, [E..]) ('replace', P, E) ('push', P, E) ('pop', P) ('len', P)
        ('bin', OP, E, E) ('not', E) ('conv', T, E) ('clo', [(NAME, T)..], T or None, BODY) ('fname', F)
Statements: ('let', NAME, T, E) ('var', NAME, T) ('set', P, E) ('do', E) ('if', E, A, B) ('iflet', P, VARIANT, [(NAME or None, how)..], A, B)
        ('loop', B) ('while', E, B) ('for', NAME, E, E, B) ('each', how, NAME, P, B) ('break',) ('continue',) ('ret', E or None) ('block', B)
        ('take', T, [NAME..], E) ('panic',) ('clear', P) ('short', TEXT, BODY)     how: '' (a copy or the thing itself), 'ref', 'mut'
"""
class Skip(Exception): """The example says something that the core cannot say."""

U8, U16, SIZE, BOOL = ('u8',), ('u16',), ('usize',), ('bool',)
TEXT = ('slice', 0, U8)
BITS = {'u8': (0, 8), 'u16': (0, 16), 'usize': (0, 16)}

class Prog:
    def __init__(s):
        s.types = {}    # NAME -> dict(kind 'struct' | 'enum', fields [(NAME, T)] | variants [(NAME, [T..])], drop F or None, node)
        s.globs = []    # (NAME, T)
        s.fns = {}      # NAME -> dict(params [(NAME, T)], ret T or None, src None or [int..], body)
        s.nodes = False
        s.marks = None  # [] where such examples are wanted (marks.py)
    def unsure(s):
        if s.marks is None: raise Skip('given away on one way only')
        s.marks.append(1)
    def struct(s, n, fields, drop=None, node=False): s.types.setdefault(n, dict(kind='struct', fields=fields, drop=drop, node=node)); s.nodes |= node; return ('sh' if node else 'st', n)
    def enum(s, n, variants, node=False): s.types.setdefault(n, dict(kind='enum', variants=variants, drop=None, node=node)); s.nodes |= node; return ('sh' if node else 'en', n)
    def fn(s, n, params, ret, body, src=None):
        if n not in s.fns: s.fns[n] = dict(params=params, ret=ret, src=src, body=body)
        return n
    def variants(s, t): return [('None', []), ('Some', [t[1]])] if t[0] == 'opt' else s.types[t[1]]['variants']
    # what a type is
    def parts(s, t):
        k = t[0]
        if k in ('arr', 'list'): return [t[2]]
        if k == 'opt': return [t[1]]
        if k == 'st': return [f[1] for f in s.types[t[1]]['fields']]
        if k == 'en': return [x for v in s.types[t[1]]['variants'] for x in v[1]]
        return []
    def within(s, t): yield t; yield from (y for x in s.parts(t) for y in s.within(x))
    def plain(s, t): return t[0] not in ('ref', 'slice') and not (t[0] == 'fn' and t[1]) and all(map(s.plain, s.parts(t)))
    def owns(s, t): return t[0] == 'st' and bool(s.types[t[1]]['drop']) or any(map(s.owns, s.parts(t)))
    def copies(s, t): return not (t[0] in ('ref', 'slice') and t[1]) and not s.owns(t) and all(map(s.copies, s.parts(t)))
    def nums(s, t): return t[0] in BITS or t[0] in ('arr', 'st') and not s.owns(t) and all(map(s.nums, s.parts(t)))
    def starts(s, t):
        """A variable of this type may be without a first value, as far as what is in arrays goes."""
        if t[0] == 'opt': return True
        if t[0] == 'en': return all(map(s.starts, s.types[t[1]]['variants'][0][1]))
        return t[0] not in ('ref', 'sh', 'fn') and not (t[0] == 'st' and s.types[t[1]]['drop']) and (t[0] in ('slice', 'list') or all(map(s.starts, s.parts(t))))
    def has_arr(s, t): return t[0] in ('arr', 'list') or t[0] == 'st' and any(map(s.has_arr, s.parts(t)))

def walk(x):
    """All tuples in it."""
    if isinstance(x, tuple): yield x
    if isinstance(x, (tuple, list)):
        for y in x: yield from walk(y)

# ---------------------------------------------------------------- ku
def tname(t):
    k = t[0]
    if k in BITS or k == 'bool': return k
    if k == 'slice': return '[]' + 'mut ' * t[1] + tname(t[2])
    if k == 'ref':
        if t[2][0] == 'fn': raise Skip('a reference to a function, which is written like a closure')
        return '&' + ('mut ' if t[1] else ' ' * (t[2][0] == 'ref')) + tname(t[2])
    if k == 'arr': return f'[{t[1]}]{tname(t[2])}'
    if k == 'list': return f'[..{t[1]}]{tname(t[2])}'
    if k == 'opt': return f'Option<{tname(t[1])}>'
    if k == 'sh': return f'Shared<{t[1]}>'
    if k == 'fn': return '&' * t[1] + 'fn(' + ', '.join(map(tname, t[2])) + ')' + (' -> ' + tname(t[3]) if t[3] else '')
    return t[1]
def place(p):
    k = p[0]
    if k in 'vg': return p[1]
    if k == 'made': return val(p[2])
    if k == '*': return place(p[1]) + '.*'
    b = place(p[1][1] if p[1][0] == '*' and not (FORM and FORM.stars()) else p[1])
    return f'{b}.{p[2]}' if k == 'f' else f'{b}[{val(p[2])}]'
def val(e):
    k = e[0]
    if FORM and (t := FORM.val(e)) is not None: return t
    if k == 'num': return str(e[2])
    if k == 'bool': return 'true' if e[1] else 'false'
    if k == 'text': return f'"{e[1]}"'
    if k == 'get': return place(e[1])
    if k == 'addr': return '&' + 'mut ' * e[1] + place(e[2])
    if k == 'cut': return '&mut ' * e[1] + place(e[2][1] if e[2][0] == '*' else e[2]) + f'[{val(e[3]) if e[3] else ""}..{val(e[4]) if e[4] else ""}]'
    if k == 'call': return f'{e[1]}({", ".join(map(val, e[2]))})'
    if k == 'via': return f'{place(e[1])}({", ".join(map(val, e[2]))})'
    if k == 'make': return (e[2] or e[1][1]) + (f'({", ".join(map(val, e[3]))})' if e[3] else '')
    if k == 'new': return 'new ' + (e[2] or e[1]) + (f'({", ".join(map(val, e[3]))})' if e[3] else '')
    if k == 'replace': return f'replace(&mut {place(e[1])}, {val(e[2])})'
    if k == 'push': return f'{dot(e[1])}.push({val(e[2])})'
    if k == 'pop': return f'{dot(e[1])}.pop()'
    if k == 'len': return f'{dot(e[1])}.len'
    if k == 'bin': return f'{val(e[2])} {e[1]} {val(e[3])}'
    if k == 'not': return f'!{val(e[1])}'
    if k == 'conv': return f'{e[1][0]}({val(e[2])})'
    if k in ('clo', 'clo0'): return '|' + ', '.join(n for n, _ in e[1]) + '| {\n' + body(e[3], 1) + '}'
    if k == 'fname': return e[1]
    if k == 'short': return e[1]
    raise Exception(k)
def dot(p): return place(p[1] if p[0] == '*' else p)
def body(l, d): return ''.join(' ' * d + x.replace('\n', '\n' + ' ' * d).rstrip(' ') + ('' if x.endswith('\n') else '\n') for x in map(stmt, l))
def blk(l, top=False):
    if FORM and top and (t := FORM.last(l)) is not None: return '{\n' + t + '}'
    return '{\n' + body(l, 1) + '}'
FORM = None   # another way to write some statements and values (short.py); what they mean is the same
def stmt(x):
    k = x[0]
    if FORM and (t := FORM.stmt(x)) is not None: return t
    if k == 'let': return f'var {x[1]}: {tname(x[2])} = {val(x[3])}'
    if k == 'var': return f'var {x[1]}: {tname(x[2])}'
    if k == 'set': return f'{place(x[1])} = {val(x[2])}'
    if k == 'do': return ('let _ = ' if x[1][0] in ('push', 'pop', 'replace') else '') + val(x[1])
    if k == 'if': return f'if {val(x[1])} {blk(x[2])}' + (f' else {blk(x[3])}' if x[3] else '')
    if k == 'iflet':
        names = ', '.join({'': '', 'ref': 'ref ', 'mut': 'ref mut '}[h] + n if n else '_' for n, h in x[3])
        return f'if let {x[2]}' + (f'({names})' if x[3] else '') + f' = {place(x[1])} {blk(x[4])}' + (f' else {blk(x[5])}' if x[5] else '')
    if k == 'loop': return f'loop {blk(x[1])}'
    if k == 'while': return f'while {val(x[1])} {blk(x[2])}'
    if k == 'for': return f'for {x[1]} in {val(x[2])}..{val(x[3])} {blk(x[4])}'
    if k == 'each': return f'for {x[2]} in ' + {'': '', 'ref': '&', 'mut': '&mut '}[x[1]] + place(x[3]) + ' ' + blk(x[4])
    if k in ('break', 'continue'): return k
    if k == 'ret': return 'return' + (' ' + val(x[1]) if x[1] else '')
    if k == 'block': return blk(x[1])
    if k == 'take': return f'let {x[1][1]}({", ".join(n or "_" for n in x[2])}) = {val(x[3])}'
    if k == 'panic': return 'panic("p")'
    if k == 'clear': return f'{dot(x[1])}.clear()'
    if k == 'short': return x[1]
    raise Exception(k)
# What an example tells goes to memory, as in the core: `print` would bring its whole library.
OBS = 'var Told: [64]u8\nvar Many: u8\nfn obs(n: u8) {\n Told[Many] = n\n Many += 1\n}\n'
def text(P):
    """`short` forms as they are written; `core` takes what they stand for."""
    o = []
    if P.nodes: o.append('use arena\nvar trees: arena.Arena\n')
    for n, t in P.types.items():
        new = ' new trees' if t['node'] else ''
        if t['kind'] == 'struct': o.append(('own ' if t['drop'] else '') + f'struct {n} {{ ' + ', '.join(f'{f}: {tname(x)}' for f, x in t['fields']) + ' }' + (f' drop {t["drop"]}' if t['drop'] else '') + new + '\n')
        else: o.append(f'enum {n} {{ ' + ', '.join(v + (f'({", ".join(map(tname, ts))})' if ts else '') for v, ts in t['variants']) + ' }' + new + '\n')
    for n, t in P.globs: o.append(f'var {n}: {tname(t)}' + (' = true' if n == 'yes' else '') + '\n')
    o.append(OBS)
    for n, f in P.fns.items():
        src = f['src']; names = [p[0] for p in f['params']]
        frm = '' if src is None or not f['ret'] else ' from static' if not src else ' from ' + (names[src[0]] if len(src) == 1 else '(' + ', '.join(names[i] for i in src) + ')')
        b = f['body']
        if n == 'main' and P.nodes: b = [('short', 'arena.start(&mut trees, 2000)', [])] + b
        o.append(f'fn {n}(' + ', '.join(f'{"mut " if f.get("mut", 1) else ""}{p}: {tname(t)}' for p, t in f['params']) + ')' + (f' -> {tname(f["ret"])}' if f['ret'] else '') + frm + ' ' + blk(b, not f['ret']) + '\n')
    return ''.join(o)

# ---------------------------------------------------------------- core
UNIT, CB, CS, CU8 = ('unit',), ('bool',), ('int', 0, 16), ('int', 0, 8)
OPS = {'+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'mod', '==': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge'}
def product(fs):
    if not fs: return UNIT
    r = fs[-1]
    for f in reversed(fs[:-1]): r = ('pair', f, r)
    return r
def row(ts):
    r = UNIT
    for t in reversed(ts): r = ('pair', t, r)
    return r
def seq(a, b): return b if a == ('skip',) else a if b == ('skip',) else ('seq', a, b)
def part(p, i, m):
    for _ in range(i): p = ('fld', p, 1)
    return ('fld', p, 0) if i < m - 1 else p
def variant(t, j): return t[1] if j == 0 else variant(t[2], j - 1)

class Core:
    def __init__(s, P):
        s.P = P; s.globs = [('glob', ('arr', 64, CU8), 1, ('many', 64, ('num', 0))), ('glob', CS, 1, ('num', 0))]
        s.gnum = {}; s.texts = {}; s.fnum = {}; s.out = []; s.sigs = []; s.nodes = []; s.own = []
    def ty(s, t):
        k = t[0]
        if k in BITS: return ('int',) + BITS[k]
        if k == 'bool': return CB
        if k in ('slice', 'ref', 'arr', 'list'): return (k, t[1], s.ty(t[2]))
        if k == 'opt': return ('alt', UNIT, ('alt', s.ty(t[1]), UNIT))
        if k == 'sh': return ('node', s.node(t[1]))
        if k == 'fn': return ('fun', t[1], s.sig(t))
        d = s.P.types[t[1]]
        if k == 'st':
            r = product([s.ty(f[1]) for f in d['fields']])
            return ('own', s.owner(t[1]), r) if d['drop'] else r
        r = UNIT
        for _, ts in reversed(d['variants']): r = ('alt', product([s.ty(x) for x in ts]), r)
        return r
    def num(s, l, x):
        if x not in l: l.append(x)
        return l.index(x)
    def node(s, n): return s.num(s.nodes, n)
    def owner(s, n): return s.num(s.own, n)
    def sig(s, t):
        ps = [s.ty(p) for p in t[2]]; r = s.ty(t[3]) if t[3] else UNIT
        src = [0] + [i + 1 for i, p in enumerate(t[2]) if not s.P.plain(p)] if t[3] and not s.P.plain(t[3]) else []
        return s.num(s.sigs, ('sig', ps, r, src))
    def zero(s, t):
        k = t[0]
        if k in ('int', 'bool'): return ('num', 0)
        if k == 'unit': return t
        if k == 'pair': return ('pair', s.zero(t[1]), s.zero(t[2]))
        if k == 'arr': return ('many', t[1], s.zero(t[2]))
        if k == 'list': return ('gap', t[1], t[2])
        if k == 'slice': return ('nil',)
        if k == 'alt': return ('tag', t[1], t[2], 0, s.zero(t[1]))
        raise Skip('global without a first value')
    def words(s, w):
        if w not in s.texts:
            v = UNIT
            for c in reversed(w.encode()): v = ('pair', ('num', c), v)
            s.texts[w] = len(s.globs); s.globs.append(('glob', ('arr', len(w), CU8), 0, v))
        return s.texts[w]
    def src(s, f):
        d = s.P.fns[f]
        if not d['ret'] or s.P.plain(d['ret']): return []
        return d['src'] if d['src'] is not None else [i for i, p in enumerate(d['params']) if not s.P.plain(p[1])]
    def whole(s):
        for n, t in s.P.globs:
            s.gnum[n] = len(s.globs); c = s.ty(t); s.globs.append(('glob', c, 1, ('num', 1) if n == 'yes' else s.zero(c)))
        s.fnum = {f: i + 1 for i, f in enumerate(s.P.fns)}; s.out = [None] * (len(s.P.fns) + 1)
        d = 1  # obs
        s.out[0] = ('fn', [CU8], UNIT, [], ('seq', ('decl', CS, ('seq', ('set', ('var', d), ('get', ('glob', 1))), ('set', ('idx', ('glob', 0), 64, d), ('get', ('var', 0))))),
            ('decl', CS, ('decl', CS, ('seq', ('set', ('var', 1), ('get', ('glob', 1))), ('seq', ('set', ('var', 2), ('lit', CS, 1)), ('set', ('glob', 1), ('op', 0, 16, 'add', 1, 2))))))))
        s.fnum['obs'] = 0
        for f in s.P.fns: s.out[s.fnum[f]] = Fn(s, f, s.P.fns[f]).go()
        ns = []; i = 0
        while i < len(s.nodes):
            d = s.P.types[s.nodes[i]]; i += 1
            ns.append(('type', product([s.ty(f[1]) for f in d['fields']]), [UNIT]) if d['kind'] == 'struct' else ('type', UNIT, [product([s.ty(x) for x in ts]) for _, ts in d['variants']]))
        return ('prog', s.globs, s.out, s.fnum['main'], ns, s.sigs)

class Env:
    """`m`: variable -> (number, type, way to it: 0 itself, 1 behind a reference that a closure has)."""
    def __init__(s, m, d): s.m, s.d = m, d
    def new(s, v=None, t=None): return Env({**s.m, v: (s.d, t, 0)} if v else s.m, s.d + 1)
    def also(s, v, n, t): return Env({**s.m, v: (n, t, 0)}, s.d)

class Fn:
    def __init__(s, c, name, f):
        s.c, s.P, s.name, s.f = c, c.P, name, f
        s.full = []      # the variables with an owner that have a value now: (name, number), the last one is the newest
        s.setting = False; s.outs = []; s.heads = []
        s.loops = []     # how many of them there were where each loop began
        s.dead = False
        s.none = set()   # the variables that have no value now, as far as the compiler asks for that: also to lend them
    # types
    def tp(s, p, env):
        k = p[0]
        if k == 'v':
            if p[1] not in env.m: raise Exception('no variable ' + p[1])
            return env.m[p[1]][1]
        if k == 'g': return dict(s.P.globs)[p[1]]
        if k == 'made': return p[1]
        t = s.tp(p[1], env)
        if k == '*': assert t[0] == 'ref', (p, t); return t[2]
        if k == 'f': return dict(s.P.types[t[1]]['fields'])[p[2]]
        return t[2]
    def te(s, e, env):
        k = e[0]
        if k in ('num', 'conv', 'make'): return e[1]
        if k in ('bool', 'push', 'not'): return BOOL
        if k == 'text': return TEXT
        if k == 'get': return s.tp(e[1], env)
        if k == 'addr': return ('ref', e[1], s.tp(e[2], env))
        if k == 'cut': return ('slice', e[1], s.tp(e[2], env)[2])
        if k == 'call': return None if e[1] == 'obs' else s.P.fns[e[1]]['ret']
        if k == 'via': return s.tp(e[1], env)[3]
        if k == 'new': return ('sh', e[1])
        if k == 'replace': return s.tp(e[1], env)
        if k == 'pop': return ('opt', s.tp(e[1], env)[2])
        if k == 'len': return SIZE
        if k == 'bin': return s.te(e[2], env) if e[1] in '+-*/%' else BOOL
        if k in ('clo', 'clo0'): return ('fn', int(k == 'clo'), tuple(t for _, t in e[1]), e[2])
        raise Exception(k)
    def go(s):
        ps = s.f['params']; env = Env({n: (i, t, 0) for i, (n, t) in enumerate(ps)}, len(ps))
        s.ret = s.f['ret']; s.full = [(n, i) for i, (n, t) in enumerate(ps) if s.P.owns(t)]
        b = s.ending(s.block(s.f['body'], env, 99), [(n, i, t) for i, (n, t) in enumerate(ps)], env)
        return ('fn', [s.c.ty(t) for _, t in ps], s.c.ty(s.ret) if s.ret else UNIT, s.c.src(s.name), b)
    # values on their way: each has a variable, `k` gets its number
    def tmp(s, env, t, e, k): return ('decl', t, seq(('set', ('var', env.d), e), k(env.d, env.new())))
    def lit(s, env, t, n, k): return s.tmp(env, t, ('lit', t, n), k)
    def place(s, p, env, k):
        q = p[0]
        if q == 'v':
            n, t, far = env.m[p[1]]
            if (p[1], n) in s.none and not s.setting: s.c.P.empty = True
            return k(('deref', ('var', n)) if far else ('var', n), env)
        if q == 'g': return k(('glob', s.c.gnum[p[1]]), env)
        if q == 'made': return s.val(p[2], env, lambda x, env: k(('var', x), env))
        if q == '*': return s.place(p[1], env, s.read_by(p[1], env, lambda x, env: k(('deref', x), env)))
        t = s.tp(p[1], env)
        if q == 'f':
            d = s.P.types[t[1]]; names = [f[0] for f in d['fields']]; i, m = names.index(p[2]), len(names)
            def fld(x, env):
                if t[0] == 'sh': x = ('com', x)
                elif d['drop']: x = ('fld', x, 1)
                return k(part(x, i, m), env)
            return s.place(p[1], env, fld)
        def at(x, env):
            return s.val(p[2], env, lambda i, env: k(('idx', x, t[1], i) if t[0] == 'arr' else ('ent', x, i) if t[0] == 'list' else ('at', x, i), env))
        return s.place(p[1], env, s.read_by(p[1], env, at))
    def read_by(s, p, env, k):
        """`p`: on the way to something. A reference to read is copied first: what lies behind it has nothing to do with who has lent the place
        where the reference is."""
        t = s.tp(p, env)
        if p[0] in 'vg' or t[0] not in ('ref', 'slice') or t[1]: return k
        return lambda x, env: s.tmp(env, s.c.ty(t), ('get', x), lambda y, env: k(('var', y), env))
    def lend_on(s, x, t, m, env, k):
        """`x`: the place of a reference or slice of type `t`; what it leads to is lent on."""
        el = s.c.ty(t[2])
        if t[0] == 'ref': return s.tmp(env, ('ref', m, el), ('lend', m, ('deref', x)), k)
        return s.lit(env, CS, 0, lambda lo, env: s.tmp(env, CS, ('len', x), lambda hi, env: s.tmp(env, ('slice', m, el), ('cutS', m, x, lo, hi), k)))
    def gone(s, p, env):
        while p[0] == 'f': p = p[1]
        if p[0] == 'v' and p[1] in env.m: s.none.add((p[1], env.m[p[1]][0]))
    def moved(s, p, env):
        """A variable with an owner has nothing any more."""
        if p[0] == 'v': s.full = [v for v in s.full if v[0] != p[1]]
    def val(s, e, env, k, want=None, arg=False):
        """`want`: the type of the place where it goes; `arg`: it goes to a parameter."""
        q = e[0]; c = s.c
        if q == 'num': return s.lit(env, c.ty(e[1]), e[2], k)
        if q == 'bool': return s.lit(env, CB, int(e[1]), k)
        if q == 'text':
            n = len(e[1].encode()); g = c.words(e[1])
            return s.lit(env, CS, 0, lambda lo, env: s.lit(env, CS, n, lambda hi, env: s.tmp(env, ('slice', 0, CU8), ('cutA', 0, ('glob', g), n, lo, hi), k)))
        if q == 'get':
            t = s.tp(e[1], env)
            if t[0] in ('ref', 'slice') and t[1] and (arg or want and want[0] == t[0] and not want[1]):
                return s.place(e[1], env, lambda x, env: s.lend_on(x, t, want[1] if want else 1, env, k))
            def got(x, env):
                if s.P.owns(t): s.moved(e[1], env)
                if not s.P.copies(t): s.gone(e[1], env)
                return s.tmp(env, c.ty(t), ('get', x), k)
            return s.place(e[1], env, got)
        if q == 'addr':
            t = s.tp(e[2], env)
            return s.place(e[2], env, lambda x, env: s.tmp(env, ('ref', e[1], c.ty(t)), ('lend', e[1], x), k))
        if q == 'cut':
            m, t = e[1], s.tp(e[2], env)
            def cut(x, env):
                how = lambda lo, hi: ('cutA', m, x, t[1], lo, hi) if t[0] == 'arr' else ('cutL' if t[0] == 'list' else 'cutS', m, x, lo, hi)
                def low(lo, env):
                    done = lambda hi, env: s.tmp(env, ('slice', m, c.ty(t[2])), how(lo, hi), k)
                    if e[4]: return s.val(e[4], env, done)
                    if t[0] == 'arr': return s.lit(env, CS, t[1], done)
                    return s.tmp(env, CS, ('count' if t[0] == 'list' else 'len', x), done)
                return s.val(e[3], env, low) if e[3] else s.lit(env, CS, 0, low)
            return s.place(e[2], env, s.read_by(e[2], env, cut))
        if q in ('call', 'via'):
            if q == 'call':
                ps = [U8] if e[1] == 'obs' else [t for _, t in s.P.fns[e[1]]['params']]; ret = None if e[1] == 'obs' else s.P.fns[e[1]]['ret']
                done = lambda xs, env: s.tmp(env, c.ty(ret) if ret else UNIT, ('call', c.fnum[e[1]], xs), last)
            def last(x, env):
                if ret and want and ret != want and ret[0] == want[0]: return s.lend_on(('var', x), ret, want[1], env, k)
                return k(x, env)
            if q == 'via':
                t = s.tp(e[1], env); ps, ret = t[2], t[3]
                def go(f, env): return s.many(e[2], ps, env, lambda xs, env: s.tmp(env, c.ty(ret) if ret else UNIT, ('via', f, xs), last), True)
                return s.val(('get', e[1]), env, go)
            return s.many(e[2], ps, env, done, True)
        if q == 'make':
            t = e[1]; ct = c.ty(t)
            if t[0] == 'st': ts = [f[1] for f in s.P.types[t[1]]['fields']]
            else: vs = s.P.variants(t); j = [v[0] for v in vs].index(e[2]); ts = vs[j][1]
            def one(x, env):
                if t[0] == 'st': return s.tmp(env, ct, ('own', ct[1], x), k) if ct[0] == 'own' else k(x, env)
                return s.tmp(env, ct, ('inj', ct, j, x), k)
            return s.many(e[3], ts, env, lambda xs, env: s.together([c.ty(t) for t in ts], xs, env, one))
        if q == 'new':
            d = s.P.types[e[1]]; n = c.node(e[1])
            if d['kind'] == 'struct': ts = [f[1] for f in d['fields']]; j = 0
            else: j = [v[0] for v in d['variants']].index(e[2]); ts = d['variants'][j][1]
            cs = [c.ty(t) for t in ts]; st = d['kind'] == 'struct'
            def put(x, env): return s.tmp(env, UNIT, ('unit',), lambda u, env: s.tmp(env, ('pair', product(cs), UNIT) if st else ('pair', UNIT, product(cs)), ('mk', x, u) if st else ('mk', u, x), lambda y, env: s.tmp(env, ('node', n), ('new', n, j, y), k)))
            return s.many(e[3], ts, env, lambda xs, env: s.together(cs, xs, env, put))
        if q == 'replace':
            t = s.tp(e[1], env)
            return s.val(e[2], env, lambda x, env: s.place(e[1], env, lambda p, env: s.tmp(env, c.ty(t), ('swap', p, x), k)), want=t)
        if q == 'push':
            t = s.tp(e[1], env)
            return s.val(e[2], env, lambda x, env: s.place(e[1], env, lambda p, env: s.tmp(env, CB, ('push', p, x), k)), want=t[2])
        if q == 'pop':
            o = s.te(e, env); ct = c.ty(o); d = env.d
            def pop(p, env):
                end = lambda x, env: ('set', ('var', d), ('get', ('var', x)))
                some = lambda env: s.tmp(env, ct[2][1], ('last', p), lambda x, env: s.tmp(env, ct, ('inj', ct, 1, x), end))
                none = lambda env: s.tmp(env, UNIT, ('unit',), lambda x, env: s.tmp(env, ct, ('inj', ct, 0, x), end))
                return s.tmp(env, CS, ('count', p), lambda n, env: s.lit(env, CS, 0, lambda z, env: s.tmp(env, CB, ('op', 0, 16, 'ne', n, z), lambda y, env: ('ite', y, some(env), none(env)))))
            return ('decl', ct, seq(s.place(e[1], env.new(), pop), k(d, env.new())))
        if q == 'len':
            t = s.tp(e[1], env)
            if t[0] == 'arr': return s.lit(env, CS, t[1], k)
            return s.place(e[1], env, lambda p, env: s.tmp(env, CS, ('count' if t[0] == 'list' else 'len', p), k))
        if q == 'bin':
            t = s.te(e[2], env); ct = c.ty(t); r = CB if e[1] not in '+-*/%' else ct
            if t[0] == 'sh': return s.val(e[2], env, lambda x, env: s.val(e[3], env, lambda y, env: s.tmp(env, CB, ('same', x, y), k)))
            bits = ct[1:] if ct[0] == 'int' else (0, 1)
            return s.val(e[2], env, lambda x, env: s.val(e[3], env, lambda y, env: s.tmp(env, r, ('op', *bits, OPS[e[1]], x, y), k)))
        if q == 'not': return s.val(e[1], env, lambda x, env: s.lit(env, CB, 0, lambda z, env: s.tmp(env, CB, ('op', 0, 1, 'eq', x, z), k)))
        if q == 'conv': return s.val(e[2], env, lambda x, env: s.tmp(env, c.ty(e[1]), ('conv', c.ty(e[1]), x), k))
        if q in ('clo', 'clo0'): return s.closure(e, env, k)
        if q == 'fname':
            ct = c.ty(want)
            return s.tmp(env, UNIT, ('unit',), lambda u, env: s.tmp(env, ct, ('fun', ct[1], ct[2], c.fnum[e[1]], UNIT, u), k))
        raise Exception(q)
    def many(s, es, ts, env, k, arg=False):
        def go(i, xs, env):
            if i == len(es): return k(xs, env)
            return s.val(es[i], env, lambda x, env: go(i + 1, xs + [x], env), want=ts[i], arg=arg)
        return go(0, [], env)
    def together(s, cs, xs, env, k):
        if not cs: return s.tmp(env, UNIT, ('unit',), k)
        def pair(i, x, t, env):
            if i < 0: return k(x, env)
            return s.tmp(env, ('pair', cs[i], t), ('mk', xs[i], x), lambda y, env: pair(i - 1, y, ('pair', cs[i], t), env))
        return pair(len(cs) - 2, xs[-1], cs[-1], env)
    # closures (LANGUAGE.md 14 and rule 6)
    def closure(s, e, env, k):
        """Each variable of outside is lent for as long as the closure is there: to be changed if the closure changes it, otherwise to be looked at. If
        it is a reference or a slice and the closure only follows it, what it leads to is lent on."""
        ps, ret, b = e[1], e[2], e[3]; uses = {}
        for v, way in used(b, {n for n, _ in ps}, s.P, {n: x[1] for n, x in env.m.items()}):
            if v in env.m: uses.setdefault(v, []).append(way)
        ts, how, inner = [], [], {}
        for i, (v, ways) in enumerate(uses.items()):
            n, t, far = env.m[v]; w = any(x[1] == 'w' or x[1] == 'm' for x in ways); only = all(x[0] for x in ways)
            if t[0] == 'fn' and t[1]: ts.append(t); how.append((v, 'same')); inner[v] = (i, t, 0)
            elif t[0] in ('ref', 'slice') and only: u = (t[0], int(w and t[1]), t[2]); ts.append(u); how.append((v, 'on', u)); inner[v] = (i, u, 0)
            else: u = ('ref', int(w), t); ts.append(u); how.append((v, 'lend', int(w))); inner[v] = (i, t, 1)
        m = len(ts); g = len(s.c.out); s.c.out.append(None); cs = [s.c.ty(t) for t in ts]
        f = Fn(s.c, s.name + ' closure', dict(params=ps, ret=ret, body=b)); f.ret = ret
        en = Env({**{n: (None, x[1], 0) for n, x in env.m.items()}, **inner, **{n: (m + i, t, 0) for i, (n, t) in enumerate(ps)}}, m + len(ps)); f.full = [(n, m + i) for i, (n, t) in enumerate(ps) if s.P.owns(t)]
        sig = s.c.sigs[s.c.sig(s.te(e, env))]; src = [p for x in sig[3] for p in (range(m) if x == 0 else [x - 1 + m])]
        s.c.out[g] = ('fn', cs + sig[1], sig[2], src, f.ending(f.block(b, en, 99), [(n, m + i, t) for i, (n, t) in enumerate(ps)], en))
        ct = s.c.ty(s.te(e, env))
        def more(i, xs, env):
            if i == m:
                def pair(j, x, t, env):
                    if j < 0: return s.tmp(env, ct, ('fun', ct[1], ct[2], g, row(cs), x), k)
                    return s.tmp(env, ('pair', cs[j], t), ('mk', xs[j], x), lambda y, env: pair(j - 1, y, ('pair', cs[j], t), env))
                return s.tmp(env, UNIT, ('unit',), lambda u, env: pair(m - 1, u, UNIT, env))
            h = how[i]; go = lambda x, env: more(i + 1, xs + [x], env)
            def one(p, env):
                if h[1] == 'same': return s.tmp(env, cs[i], ('get', p), go)
                if h[1] == 'on': return s.lend_on(p, env.m[h[0]][1], h[2][1], env, go)
                return s.tmp(env, cs[i], ('lend', h[2], p), go)
            return s.place(('v', h[0]), env, one)
        return more(0, [], env)
    # owners
    def drop(s, x, t, env, k):
        """The value of type `t` in variable number `x` is cleaned up."""
        if not s.P.owns(t): return k(env)
        ct = s.c.ty(t)
        if t[0] == 'st' and s.P.types[t[1]]['drop']: return s.tmp(env, UNIT, ('call', s.c.fnum[s.P.types[t[1]]['drop']], [x]), lambda _, env: k(env))
        if t[0] == 'st': return s.unpack(x, [f[1] for f in s.P.types[t[1]]['fields']], env, lambda xs, env: k(env) , clean=True)
        if t[0] in ('en', 'opt'):
            vs = s.P.variants(t)
            def arm(j):
                if j == len(vs): return ('stop',)
                e2 = env.new(); fs = vs[j][1]
                b = s.unpack(env.d, fs, e2, lambda xs, env: ('skip',), clean=True) if any(map(s.P.owns, fs)) else ('skip',)
                return ('case', ('var', x), j, 'none', b, arm(j + 1))
            return seq(arm(0), k(env))
        raise Skip('array of owners')
    def unpack(s, y, ts, env, k, clean=False):
        """Each part in a variable of its own; `clean`: and these are cleaned up, the first one first."""
        def end(xs, env):
            if not clean: return k(xs, env)
            def each(i, env): return k(xs, env) if i == len(ts) else s.drop(xs[i], ts[i], env, lambda env: each(i + 1, env))
            return each(0, env)
        def go(y, j, xs, env):
            if j >= len(ts) - 1: return end(xs + [y], env)
            return ('split', y, go(env.d + 1, j + 1, xs + [env.d], env.new().new()))
        return go(y, 0, [], env)
    def leave(s, down, env, k):
        """All that came after the first `down` is cleaned up, the newest first."""
        l = list(reversed(s.full[down:]))
        def each(i, env): return k(env) if i == len(l) else s.drop(l[i][1], env.m[l[i][0]][1], env, lambda env: each(i + 1, env))
        return each(0, env)
    def ending(s, b, vs, env):
        """Behind `b` these end, the last one first."""
        for v, n, t in reversed(vs): b = seq(b, s.over(v, n, t, env))
        return b
    def over(s, v, d, t, env):
        """Variable `v` ends."""
        if s.dead or (v, d) not in s.full: return ('skip',)
        s.full = [x for x in s.full if x != (v, d)]
        return s.drop(d, t, env, lambda env: ('skip',))
    # statements
    def block(s, l, env, down):
        """What has an owner is cleaned up where its variable ends (`over`); `down`: how many of these were there before."""
        n = len(s.full)
        def go(i, env):
            if s.dead: return ('skip',)
            if i == len(l): return ('skip',)
            return s.stmt(l[i], env, lambda env: go(i + 1, env))
        r = go(0, env); s.full = s.full[:down] if len(s.full) >= down else s.full
        return r
    def ways(s, *fs):
        """Each of them is one way on from here. What has an owner has to be there on all of them or on none."""
        was, dead, none = s.full, s.dead, s.none; outs = []; rs = []; all_ = set(none) if not fs else set()
        for f in fs:
            s.full, s.dead, s.none = list(was), dead, set(none); rs.append(f())
            if not s.dead: outs.append(s.full); all_ |= s.none
        s.none = all_
        s.dead = not outs; s.full = outs[0] if outs else was
        if any(x != s.full for x in outs): s.c.P.unsure()
        return rs
    def stmt(s, x, env, k):
        """`k`: what comes behind it, with its variables."""
        q = x[0]; c = s.c; P = s.P
        if q == 'let':
            v, t = x[1], x[2]; d = env.d
            def put(y, env): return ('set', ('var', d), ('get', ('var', y)))
            a = s.val(x[3], env.new(), put, want=t)
            if not P.owns(t): return ('decl', c.ty(t), seq(a, k(env.new(v, t))))
            s.full = s.full + [(v, d)]; e2 = env.new(v, t); b = k(e2)
            return ('decl', c.ty(t), seq(seq(a, b), s.over(v, d, t, e2)))
        if q == 'var':
            t = x[2]; first = ('set', ('var', env.d), ('start', c.ty(t))) if P.has_arr(t) else ('skip',)
            s.none.add((x[1], env.d)) if first == ('skip',) else 0; d = env.d; e2 = env.new(x[1], t); b = k(e2)
            return ('decl', c.ty(t), seq(seq(first, b), s.over(x[1], d, t, e2)))
        if q == 'set':
            p = x[1]; t = s.tp(p, env)
            def put(y, env):
                def there(env):
                    s.setting = p[0] == 'v'; r = s.place(p, env, lambda z, env: ('set', z, ('get', ('var', y)))); s.setting = False
                    if p[0] == 'v': s.none.discard((p[1], env.m[p[1]][0]))
                    return r
                if P.owns(t) and p[0] == 'v' and not env.m[p[1]][2]:
                    n = env.m[p[1]][0]
                    if (p[1], n) in s.full: return s.drop(n, t, env, there)
                    s.full = s.full + [(p[1], n)]; s.full.sort(key=lambda v: v[1])
                elif P.owns(t): raise Skip('an owner is written over in a place')
                return there(env)
            r = s.val(x[2], env, put, want=t)
            return seq(r, k(env))
        if q == 'do':
            t = s.te(x[1], env)
            def end(y, env):
                if t and P.owns(t): return s.drop(y, t, env, lambda env: ('skip',))
                return ('skip',)
            r = s.val(x[1], env, end)
            return seq(r, k(env))
        if q == 'if':
            def both(y, env2):
                n = len(s.full); a, b = s.ways(lambda: s.block(x[2], env2, n), lambda: s.block(x[3], env2, n))
                return ('ite', y, a, b)
            r = s.val(x[1], env, both)
            return seq(r, k(env) if not s.dead else ('skip',))
        if q == 'iflet': return s.iflet(x, env, k)
        if q == 'block': n = len(s.full); r = s.block(x[1], env, n); return seq(r, k(env) if not s.dead else ('skip',))
        if q == 'short': n = len(s.full); r = s.block(x[2], env, n) if len(x) < 4 else s.inline(x[2], env, k); return r if len(x) > 3 else seq(r, k(env) if not s.dead else ('skip',))
        if q in ('loop', 'while'):
            n = len(s.full); was = list(s.full); s.loops.append(n); s.heads.append(was); s.outs.append([was] if q == 'while' else [])
            if q == 'loop': b = s.turn(x[1], env, n)
            else: b = s.val(x[1], env, lambda y, env: ('ite', y, *s.ways(lambda: s.turn(x[2], env, n), lambda: ('brk',))))
            s.loops.pop(); s.heads.pop(); s.dead = q == 'loop' and not any(y[0] == 'break' for y in walk(x[1])); outs = s.outs.pop(); s.full = outs[0] if outs else was
            if any(y != s.full for y in outs): s.c.P.unsure()
            return seq(('loop', b), k(env) if not s.dead else ('skip',))
        if q == 'for':
            def lo(a, env):
                def hi(b, env):
                    n = len(s.full); was = list(s.full); s.loops.append(n); s.heads.append(was); s.outs.append([was])
                    def turn(y, env):
                        e2 = env.new(x[1], U8)
                        b2 = seq(s.lit(e2, CU8, 1, lambda o, e: ('set', ('var', a), ('op', 0, 8, 'add', a, o))), s.turn(x[4], e2, n))
                        return ('ite', y, ('decl', CU8, seq(('set', ('var', env.d), ('get', ('var', a))), b2)), ('brk',))
                    r = ('loop', s.tmp(env, CB, ('op', 0, 8, 'lt', a, b), turn)); s.loops.pop(); s.heads.pop(); s.out(was)
                    return r
                return s.val(x[3], env, hi)
            return seq(s.val(x[2], env, lo), k(env))
        if q == 'each':
            how, v, p, b = x[1:]; t = s.tp(p, env); m = int(how == 'mut'); el = t[2]
            def over(sl, env):
                def go(i, env):
                    n = len(s.full); was = list(s.full); s.loops.append(n); s.heads.append(was); s.outs.append([was])
                    def turn(y, env):
                        vt = ('ref', m, el) if how else el; e2 = env.new(v, vt); at = ('at', ('var', sl), i)
                        b2 = seq(s.lit(e2, CS, 1, lambda o, e: ('set', ('var', i), ('op', 0, 16, 'add', i, o))), s.turn(b, e2, n))
                        return ('ite', y, ('decl', c.ty(vt), seq(('set', ('var', env.d), ('lend', m, at) if how else ('get', at)), b2)), ('brk',))
                    r = ('loop', s.tmp(env, CS, ('len', ('var', sl)), lambda l, env: s.tmp(env, CB, ('op', 0, 16, 'lt', i, l), turn)))
                    s.loops.pop(); s.heads.pop(); s.out(was)
                    return r
                return s.lit(env, CS, 0, go)
            return seq(s.val(('cut', m, p, None, None), env, over), k(env))
        if q in ('break', 'continue'):
            if q == 'break' and s.outs: s.outs[-1].append([v for v in s.full[:s.loops[-1]]])
            if q == 'continue': s.again()
            r = s.leave(s.loops[-1], env, lambda env: ('brk',) if q == 'break' else ('cont',)); s.dead = True
            return r
        if q == 'ret':
            def out(y, env): return s.leave(0, env, lambda env: ('ret', y))
            r = s.val(x[1], env, out, want=s.ret) if x[1] else s.leave(0, env, lambda env: s.tmp(env, UNIT, ('unit',), lambda y, env: ('ret', y)))
            s.dead = True; return r
        if q == 'take':
            t = x[1]; fs = [f[1] for f in P.types[t[1]]['fields']]
            def have(y, env): return s.unpack(y, fs, env, lambda xs, env: s.names(x[2], xs, fs, env, k))
            def apart(y, env):
                ct = c.ty(t)
                return s.tmp(env, ct[2], ('apart', ct[1], y), have) if ct[0] == 'own' else have(y, env)
            e = x[3]
            if e[0] == 'get' and e[1][0] == 'v' and not P.owns(t) and not env.m[e[1][1]][2]:
                if not P.copies(t): s.gone(e[1], env)
                return s.unpack(env.m[e[1][1]][0], fs, env, lambda xs, env: s.names(x[2], xs, fs, env, k))
            return s.val(e, env, apart)
        if q == 'panic': s.dead = True; return ('stop',)
        if q == 'clear': t = s.tp(x[1], env); return seq(s.place(x[1], env, lambda p, env: ('set', p, ('start', c.ty(t)))), k(env))
        raise Exception(q)
    def names(s, vs, xs, fs, env, k):
        """`vs` for these values, for what comes then."""
        for v, n, f in zip(vs, xs, fs):
            if v:
                env = env.also(v, n, f)
                if s.P.owns(f): s.full = s.full + [(v, n)]
        return s.ending(k(env), [(v, n, f) for v, n, f in zip(vs, xs, fs) if v], env)
    def turn(s, l, env, n):
        """The block of a loop."""
        r = s.block(l, env, n)
        if not s.dead: s.again()
        return r
    def again(s):
        """The next turn has to find what has an owner as this one did: the compiler keeps a mark for that, the form here has none."""
        if sorted(s.full[:s.loops[-1]]) != sorted(s.heads[-1]): s.c.P.unsure()
    def out(s, was):
        """Behind a loop that ends by itself."""
        s.full = was; s.dead = False
        if any(y != was for y in s.outs.pop()): s.c.P.unsure()
    def inline(s, l, env, k):
        """Statements whose variables are there behind them, too."""
        return s.stmt(l[0], env, lambda env: s.inline(l[1:], env, k)) if l else k(env)
    def iflet(s, x, env, k):
        _, p, vn, names, a, b = x; c = s.c; P = s.P; t = s.tp(p, env); sh = t[0] == 'sh'
        vs = P.types[t[1]]['variants'] if sh else P.variants(t); j = [v[0] for v in vs].index(vn); ts = vs[j][1]
        refs = [h for n, h in names if n and h]; how = ('none' if not refs else int('mut' in refs)); n = len(s.full)
        if not any(n for n, _ in names) and not sh:
            def at(pl, env):
                def both(y, env): a_, b_ = s.ways(lambda: s.block(a, env, n), lambda: s.block(b, env, n)); return ('ite', y, a_, b_)
                return s.tmp(env, CB, ('is', pl, j), both)
            r = s.place(p, env, at)
            return seq(r, k(env) if not s.dead else ('skip',))
        takes = P.owns(t) and not refs and p[0] == 'v' and not env.m[p[1]][2] and any(nm and P.owns(ft) for (nm, _), ft in zip(names, ts))
        if P.owns(t) and not refs and not takes:
            if any(nm and P.owns(ft) for (nm, _), ft in zip(names, ts)): raise Skip('an owner out of a place')
            how = 0  # the variable keeps what it has
        def at(pl, env):
            y = env.d; e2 = env.new()
            def yes():
                if takes:
                    s.moved(p, env)
                    def have(xs, env):
                        for (nm, _), z, ft in zip(names, xs, ts):
                            if nm:
                                env = env.also(nm, z, ft)
                                if P.owns(ft): s.full = s.full + [(nm, z)]
                        return s.ending(s.block(a, env, n), [(nm, z, ft) for (nm, _), z, ft in zip(names, xs, ts) if nm], env)
                    return s.unpack(y, ts, e2, have)
                base = ('var', y) if how == 'none' else ('deref', ('var', y))
                l = [(nm, h, i) for i, (nm, h) in enumerate(names) if nm]
                # What moves comes last: the rest of it is gone then.
                l.sort(key=lambda z: not z[1] and not P.copies(ts[z[2]]))
                def each(i, env):
                    if i == len(l): return s.block(a, env, n)
                    nm, h, f = l[i]; q = part(base, f, len(ts)); vt = ('ref', int(h == 'mut'), ts[f]) if h else ts[f]
                    # LANGUAGE.md 26, rule 7: what moves is given away where it gets its name, if somebody uses that.
                    if not h and how == 'none' and not P.copies(vt) and repr(nm) in repr(a): s.gone(p, env)
                    return ('decl', c.ty(vt), seq(('set', ('var', env.d), ('lend', vt[1], q) if h else ('get', q)), each(i + 1, env.new(nm, vt))))
                return each(0, e2)
            def no():
                if not takes: return s.block(b, env, n)
                def over(i):
                    if i == len(vs): return ('stop',)
                    return over(i + 1) if i == j or any(map(P.owns, vs[i][1])) else ('case', pl, i, 'none', ('skip',), over(i + 1))
                s.moved(p, env); r = over(0)
                return seq(r, s.block(b, env, n - 1))
            y_, n_ = s.ways(yes, no)
            return ('look' if sh else 'case', pl, j, how, y_, n_)
        r = s.place(p, env, at)
        return seq(r, k(env) if not s.dead else ('skip',))

def root(p):
    """The variable, and whether a reference of it is followed."""
    far = False
    while p[0] in ('f', 'i', '*'): p = p[1]
    return p[1] if p[0] == 'v' else None
def used(b, own, P, types):
    """The variables that a body uses: (name, (it is followed: what is used lies behind it, 'r' | 'w' | 'm' moved or lent on to be changed))."""
    out = []; own = set(own); types = dict(types)
    def tp(p):
        if p[0] == 'v': return types.get(p[1])
        if p[0] == 'g': return dict(P.globs)[p[1]]
        t = tp(p[1])
        if t is None: return None
        return dict(P.types[t[1]]['fields'])[p[2]] if p[0] == 'f' else t[2]
    def pl(p, how):
        idx = p
        behind = False; q = p
        r = p
        while r[0] in ('f', 'i', '*'):
            r = r[1]
            # A node is nobody's: the variable with the `Shared` is only looked at.
            if (tp(r) or ('',))[0] == 'sh': how = 'r'
        while q[0] in ('f', 'i', '*'):
            if q[0] == 'i': ex(q[2])
            if q[0] == '*' or q[0] == 'i' and (tp(q[1]) or ('',))[0] == 'slice' or q[0] == 'f' and (tp(q[1]) or ('',))[0] == 'sh': behind = behind or q[1][0] == 'v'
            q = q[1]
        if q[0] == 'v' and q[1] not in own:
            t = types.get(q[1])
            # Behind an `&` nothing is changed by way of the variable, and a node is nobody's.
            out.append((q[1], (behind, how)))
    def ex(e, want=None, arg=False):
        if e is None: return
        q = e[0]
        if q == 'get':
            t = tp(e[1])
            if t and t[0] in ('ref', 'slice'):
                if t[1] and (arg or want and not want[1]): return pl(('*', e[1]), 'w' if not want or want[1] else 'r')
                if t[1]: return pl(e[1], 'm')
                return pl(('*', e[1]), 'r') if e[1][0] == 'v' else pl(e[1], 'r')
            return pl(e[1], 'r' if t is None or P.copies(t) else 'm')
        if q == 'addr': return pl(e[2], 'w' if e[1] else 'r')
        if q == 'cut':
            t = tp(e[2]); pl(('*', e[2]) if t and t[0] == 'slice' else e[2], 'w' if e[1] else 'r'); ex(e[3]); return ex(e[4])
        if q == 'call':
            ps = [U8] if e[1] == 'obs' else [t for _, t in P.fns[e[1]]['params']]
            for a, t in zip(e[2], ps): ex(a, t, True)
            return
        if q == 'via':
            pl(e[1], 'r')
            for a in e[2]: ex(a, None, True)
            return
        if q in ('make', 'new'):
            ts = None
            if q == 'make' and e[1][0] != 'st': ts = dict(P.variants(e[1]))[e[2]]
            else:
                d = P.types[e[1][1] if q == 'make' else e[1]]; ts = [f[1] for f in d['fields']] if d['kind'] == 'struct' else dict(d['variants'])[e[2]]
            for a, t in zip(e[3], ts): ex(a, t)
            return
        if q in ('replace', 'push'): ex(e[2], tp(e[1]) if q == 'replace' else None); return pl(e[1], 'w')
        if q == 'pop': return pl(e[1], 'w')
        if q == 'len':
            t = tp(e[1])
            if t and t[0] == 'arr' and e[1][0] == 'v': return  # it is known without looking
            return pl(('*', e[1]) if t and t[0] == 'slice' else e[1], 'r')
        if q == 'bin': ex(e[2]); return ex(e[3])
        if q == 'not': return ex(e[1])
        if q == 'conv': return ex(e[2])
        if q in ('clo', 'clo0'):
            for v, w in used(e[3], own | {n for n, _ in e[1]}, P, {**types, **dict(e[1])}): out.append((v, w))
    def st(l):
        nonlocal own, types
        was = (set(own), dict(types))
        for x in l:
            q = x[0]
            if q == 'let': ex(x[3], x[2]); own.add(x[1]); types[x[1]] = x[2]
            elif q == 'var': own.add(x[1]); types[x[1]] = x[2]
            elif q == 'set': ex(x[2], tp(x[1])); pl(x[1], 'w')
            elif q == 'do': ex(x[1])
            elif q == 'if': ex(x[1]); st(x[2]); st(x[3])
            elif q == 'iflet':
                t = tp(x[1]); hs = [h for n, h in x[3] if n]
                ts = [] if t is None else dict(P.types[t[1]]['variants'] if t[0] == 'sh' else P.variants(t))[x[2]]
                moves = any(n and not h and not P.copies(f) for (n, h), f in zip(x[3], ts))
                pl(x[1], 'w' if 'mut' in hs and not (t and t[0] == 'sh') else 'm' if moves else 'r')
                w2 = (set(own), dict(types))
                for (n, h), f in zip(x[3], ts):
                    if n: own.add(n); types[n] = ('ref', int(h == 'mut'), f) if h else f
                st(x[4]); own, types = w2; st(x[5])
            elif q == 'loop': st(x[1])
            elif q == 'while': ex(x[1]); st(x[2])
            elif q == 'for': ex(x[2]); ex(x[3]); own.add(x[1]); types[x[1]] = U8; st(x[4])
            elif q == 'each':
                t = tp(x[3]); ex(('cut', int(x[1] == 'mut'), x[3], None, None)); own.add(x[2]); types[x[2]] = None if t is None else ('ref', int(x[1] == 'mut'), t[2]) if x[1] else t[2]; st(x[4])
            elif q == 'ret': ex(x[1])
            elif q == 'block': st(x[1])
            elif q == 'short': st(x[2])
            elif q == 'take':
                ex(x[3], x[1])
                for n, f in zip(x[2], P.types[x[1][1]]['fields']):
                    if n: own.add(n); types[n] = f[1]
            elif q == 'clear': pl(x[1], 'w')
        own, types = was
    st(b)
    return out

def show(x):
    if isinstance(x, tuple): return '( ' + ' '.join(map(show, x)) + ' )'
    if isinstance(x, list): return '[ ' + ' '.join(map(show, x)) + ' ]'
    return str(int(x)) if isinstance(x, bool) else str(x)
def core(P): return show(Core(P).whole())
