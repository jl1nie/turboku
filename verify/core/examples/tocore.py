"""tocore.py DUMP OUT: the typed trees of the compiler as programs of the core, one a line: NAME, what the compiler said, program.
What the core has not is said instead (`outside: ...`). Every value on its way gets a variable."""
import sys
from tree import read, lines
class Out(Exception): pass
INTS = {'U8': (0, 8), 'I8': (1, 8), 'U16': (0, 16), 'I16': (1, 16), 'U32': (0, 32), 'I32': (1, 32), 'Usize': (0, 16)}
SIZE = ('int', 0, 16); BOOL = ('bool',); UNIT = ('unit',); WIDE = ('int', 1, 32)
OPS = {'Add': 'add', 'Sub': 'sub', 'Mul': 'mul', 'Div': 'div', 'Rem': 'mod', 'And': 'and', 'Or': 'or', 'Xor': 'xor', 'Shl': 'shl', 'Shr': 'shr',
       'Eq': 'eq', 'Ne': 'ne', 'Lt': 'lt', 'Le': 'le', 'Gt': 'gt', 'Ge': 'ge'}
def name(x): return x if isinstance(x, str) else x[0]
def args(x): return [] if isinstance(x, str) else x[1]
def K(e): return e[1]['k']
def T(e): return e[1]['ty']
def seq(a, b):
    if a == ('skip',): return b
    if b == ('skip',): return a
    return ('seq', a, b)
def has_arr(t): return t[0] in ('arr', 'list') or t[0] == 'pair' and (has_arr(t[1]) or has_arr(t[2]))
def copies(t): return not (t[0] in ('ref', 'slice') and t[1]) and (t[0] in ('ref', 'slice') or all(copies(x) for x in t[1:] if isinstance(x, tuple)))
def starts(t): return starts(t[1]) if t[0] == 'alt' else t[0] not in ('ref',) and all(starts(x) for x in t[1:] if isinstance(x, tuple) and t[0] in ('pair', 'arr'))
def product(fs):
    if not fs: return UNIT
    r = fs[-1]
    for f in reversed(fs[:-1]): r = ('pair', f, r)
    return r
def variant(t, j): return t[1] if j == 0 else variant(t[2], j - 1)
def part(p, i, m):
    """Field `i` of `m` behind `p`."""
    for _ in range(i): p = ('fld', p, 1)
    return ('fld', p, 0) if i < m - 1 else p
def inlist(e, i):
    """The list whose count (0) or room (1) this is, or None."""
    return args(K(e))[0] if name(K(e)) == 'Field' and name(T(args(K(e))[0])) == 'List' and int(args(K(e))[1]) == i else None
def listop(l, r):
    """`push`, `pop` and `clear`, as the compiler writes them out: what stands before, which, the list, the value."""
    x = l[-1] if l else None
    if x and x[0] == 'Set' and inlist(x[1][0], 0) is not None and name(K(x[1][1])) == 'Int': return l[:-1], 'clear', inlist(x[1][0], 0), None
    if len(l) < 2 or x[0] != 'If' or l[-2][0] != 'Init' or name(K(x[1][0])) != 'Bin': return None
    c = args(K(x[1][0])); L = inlist(c[1], 0) if c[0] == 'Ne' else None
    if L is None or not x[1][1]: return None
    y = x[1][1][0]
    if y[0] != 'Set': return None
    if name(K(y[1][0])) == 'Index' and inlist(args(K(y[1][0]))[0], 1) is not None: return l[:-2], 'push', L, y[1][1]
    if inlist(y[1][0], 0) is not None: return l[:-2], 'pop', L, None
    return None
class Env:
    def __init__(s, m, d): s.m, s.d = m, d
    def new(s, v=None):
        m = s.m
        if v is not None: m = dict(m); m[v] = s.d
        return Env(m, s.d + 1)
class Case:
    def __init__(s, ls):
        s.structs = [read(l[3:])[1] for l in ls if l.startswith('YS ')]
        s.enums = [read(l[3:])[1] for l in ls if l.startswith('YE ')]
        s.globals = [read(l[3:]) for l in ls if l.startswith('YG ')]
        s.sigs = [read(l[3:]) for l in ls if l.startswith('YF ')]
        s.trees = {}
        for l in ls:
            if l.startswith('Y '):
                f = read(l[2:]); s.trees[int(f[0])] = f
        s.stubs = 0; s.globs = []; s.where = {}; s.fns = {}; s.order = []
    # types
    def ty(s, t, sub=(), ptr=None):
        n, a = name(t), args(t)
        if n in INTS: return ('int',) + INTS[n]
        if n == 'Bool': return BOOL
        if n == 'Void': return UNIT
        if n == 'Param': return sub[int(a[0])]
        if n == 'Arr': return ('arr', int(a[0]), s.ty(a[1], sub))
        if n == 'List': return ('list', int(a[0]), s.ty(a[1], sub))
        if n == 'Slice': return ('slice', int(a[1] == 'true'), s.ty(a[0], sub))
        if n == 'Lent': return ('ref', int(a[1] == 'true'), s.ty(a[0], sub))
        if n == 'Ptr' and ptr is not None: return ('ref', ptr, s.ty(a[0], sub))
        if n == 'Struct':
            d = s.structs[int(a[0])]
            if d['own'] == 'true': raise Out('owner')
            if d['node'] == 'true': raise Out('node')
            fs = [s.ty(f[1], [s.ty(x, sub) for x in a[1]]) for f in d['fields']]
            return product(fs)
        if n == 'Enum':
            d = s.enums[int(a[0])]
            if d['node'] == 'true': raise Out('node')
            sub2 = [s.ty(x, sub) for x in a[1]]; r = UNIT
            for v in reversed(d['variants']): r = ('alt', product([s.ty(x, sub2) for x in v[1]]), r)
            return r
        raise Out({'Ref': 'node', 'Ptr': 'pointer', 'Fn': 'function value', 'Clo': 'closure'}.get(n, n))
    def fields(s, t):
        return len(s.structs[int(args(t)[0])]['fields'])
    def glob(s, key, t, mut):
        if key not in s.where:
            s.where[key] = len(s.globs); s.globs.append((t, mut))
        return s.where[key]
    def zero(s, t):
        if t[0] in ('int', 'bool'): return ('num', 0)
        if t[0] == 'unit': return ('unit',)
        if t[0] == 'pair': return ('pair', s.zero(t[1]), s.zero(t[2]))
        if t[0] == 'arr': return ('many', t[1], s.zero(t[2]))
        if t[0] == 'list': return ('gap', t[1], t[2])
        if t[0] == 'slice': return ('nil',)
        if t[0] == 'alt': return ('tag', t[1], t[2], 0, s.zero(t[1]))
        raise Out('global with a reference')
    # functions
    def fn(s, i):
        if i not in s.fns:
            s.fns[i] = len(s.order); s.order.append(i)
        return s.fns[i]
    def sig(s, i):
        g = s.sigs[i]; ps = [s.ty(p) for p in g[1][1]['params']]; ret = s.ty(g[1][1]['ret'])
        src = g[3][1][0] if g[3] != 'None' else None
        if src is None: src = [k for k, p in enumerate(ps) if 'ref' in str(p) or 'slice' in str(p)] if 'ref' in str(ret) or 'slice' in str(ret) else []
        return ps, ret, [int(x) for x in src], g[2][0] == 'true'
    def lib(s, i): return '.' in s.sigs[i][0]
    def stub(s, i):
        ps, ret, src, never = s.sig(i)
        if never: return ('fn', ps, ret, src, ('stop',))
        d = len(ps)
        if ret == UNIT: return ('fn', ps, ret, src, ('skip',))
        if ret[0] == 'int': e = ('ask', ret)
        elif ret[0] == 'slice' and src:
            k = src[0]
            if ps[k] == ret: return ('fn', ps, ret, src, ('ret', k))
            raise Out('library: ' + s.sigs[i][0][1:])
        elif starts(ret): e = ('start', ret)
        else: raise Out('library: ' + s.sigs[i][0][1:])
        return ('fn', ps, ret, src, ('decl', ret, ('seq', ('set', ('var', d), e), ('ret', d))))
    def whole(s, bad):
        main = [i for i, g in enumerate(s.sigs) if g[0] == '"main']
        if not main: raise Out('no signatures: the compiler stopped before')
        if s.sigs[main[0]][1][1]['params']: raise Out('main with arguments')
        main = s.fn(main[0])
        for i in range(len(s.sigs)):
            if not s.lib(i): s.fn(i)
        out = []; k = 0
        while k < len(s.order):
            i = s.order[k]; k += 1
            if i in s.trees and not s.lib(i): out.append(Fn(s, i).go())
            elif s.lib(i) or bad: out.append(s.stub(i)); s.stubs += not s.lib(i)
            else: raise Out('no tree')
        if bad and not any(i in s.trees for i in s.order if not s.lib(i)): raise Out('the compiler stopped before the trees')
        return ('prog', [('glob', t, m, s.zero(t)) for t, m in s.globs], out, main)
class Fn:
    def __init__(s, c, i):
        s.c, s.i = c, i; f = c.trees[i]
        s.vars = f[2]; s.body = f[3]; s.texts = f[5]; s.ptr = {}; s.written = set(); s.writing = False
        if f[4]: raise Out('closure')
        s.look(f[3])
    def look(s, x):
        """What the pointers made by `&x` are for."""
        if isinstance(x, list):
            for y in x: s.look(y)
        elif isinstance(x, dict):
            for y in x.values(): s.look(y)
        elif isinstance(x, tuple):
            if x[0] in ('Init', 'Set') and name(K(x[1][0])) == 'Local' and name(K(x[1][1])) == 'Addr':
                s.ptr[int(args(K(x[1][0]))[0])] = int(args(K(x[1][1]))[1] == 'true')
            if x[0] in ('Set', 'Update'):
                e = x[1][0]
                if name(K(e)) == 'Index' and name(K(args(K(e))[0])) == 'Half':
                    d = args(K(args(K(e))[0]))[0]
                    if name(K(d)) == 'Do' and name(K(args(K(d))[1])) == 'Local': s.written.add(int(args(K(args(K(d))[1]))[0]))
            if x[0] == 'Each': s.ptr.setdefault(int(x[1][0]), 0)
            s.look(x[1])
    def vty(s, v):
        t = s.c.ty(s.vars[v][2], ptr=s.ptr.get(v))
        return ('slice', 1, t[2]) if v in s.written else t
    def ety(s, e):
        if name(K(e)) == 'Field' and name(T(args(K(e))[0])) == 'Struct':
            # As it is declared: behind an `&` the tree says `[]T` of a `[]mut T`.
            a = args(K(e)); t = s.ety(a[0]); i, m = int(a[1]), s.c.fields(T(a[0]))
            for _ in range(i): t = t[2]
            return t[1] if i < m - 1 else t
        if name(K(e)) == 'Local': return s.vty(int(args(K(e))[0]))
        if name(K(e)) == 'Do' and name(T(e)) == 'Slice': return s.ety(args(K(e))[1])
        if name(K(e)) == 'Slice' and s.writing: return ('slice', 1, s.c.ty(T(e))[2])
        if name(T(e)) == 'Ptr':
            k = K(e)
            if name(k) == 'Local': return s.vty(int(args(k)[0]))
            if name(k) == 'Addr': return s.c.ty(T(e), ptr=int(args(k)[1] == 'true'))
        return s.c.ty(T(e))
    def go(s):
        ps, ret, src, never = s.c.sig(s.i); s.ret = ret
        env = Env({i: i for i in range(len(ps))}, len(ps))
        return ('fn', ps, ret, src, s.block(s.body, env, lambda env: ('skip',)))
    # values: `k` gets the variable that has it
    def tmp(s, env, t, e, k): return ('decl', t, seq(('set', ('var', env.d), e), k(env.d, env.new())))
    def lit(s, env, t, n, k): return s.tmp(env, t, ('lit', t, n), k)
    def is_place(s, e):
        n = name(K(e))
        return n in ('Local', 'Global', 'Deref') or n in ('Field',) and name(T(args(K(e))[0])) != 'List' and s.is_place(args(K(e))[0]) or n == 'Index'
    def place(s, e, env, k):
        n, a = name(K(e)), args(K(e))
        if n == 'Local':
            v = int(a[0])
            if v not in env.m: raise Out('a variable from elsewhere')
            return k(('var', env.m[v]), env)
        if n == 'Global':
            g = s.c.globals[int(a[0])]
            return k(('glob', s.c.glob(int(a[0]), s.c.ty(g[1]), int(g[2] == 'true'))), env)
        if n == 'Field':
            i, m = int(a[1]), s.c.fields(T(a[0])) if name(T(a[0])) == 'Struct' else 0
            if not m: raise Out('field behind a pointer')
            def f(p, env):
                for _ in range(i): p = ('fld', p, 1)
                if i < m - 1: p = ('fld', p, 0)
                return k(p, env)
            return s.place(a[0], env, f)
        if n == 'Deref':
            if s.is_place(a[0]): return s.place(a[0], env, lambda p, env: k(('deref', p), env))
            return s.val(a[0], env, lambda x, env: k(('deref', ('var', x)), env))
        if n == 'Index':
            i = a[1]
            if name(K(i)) == 'Check': i = args(K(i))[0]
            def at(base, env):
                how, p, off = base
                def done(x, env):
                    if how == 'list': return k(('ent', p, x), env)
                    return k(('idx', p, how, x) if how is not None else ('at', p, x), env)
                if off is None: return s.val(i, env, done)
                return s.val(i, env, lambda x, env: s.tmp(env, SIZE, ('conv', SIZE, x), lambda x, env: s.tmp(env, SIZE, ('op', 0, 16, 'add', off, x), done)))
            if a[2] == 'true':
                L = inlist(a[0], 1)
                if L is not None: return s.place(L, env, lambda p, env: at(('list', p, None), env))
                t = T(a[0])
                if name(t) != 'Arr': raise Out('index')
                return s.place(a[0], env, lambda p, env: at((int(args(t)[0]), p, None), env))
            return s.base(a[0], env, at)
        return s.val(e, env, lambda x, env: k(('var', x), env))
    def base(s, e, env, k):
        """Where a pointer to elements goes: `k` gets (how many or None for a slice, place, offset)."""
        n, a = name(K(e)), args(K(e))
        if n == 'Half' and a[1] == 'true':
            return s.place(a[0], env, lambda p, env: k((None, p, None), env))
        if n == 'Addr' and inlist(a[0], 1) is not None:
            return s.place(inlist(a[0], 1), env, lambda p, env: k(('list', p, None), env))
        if n == 'Addr' and name(T(a[0])) == 'Arr':
            t = T(a[0]); return s.place(a[0], env, lambda p, env: k((int(args(t)[0]), p, None), env))
        if n == 'Str':
            m = int(s.texts[int(a[0])]); g = s.c.glob((s.i, 'str', int(a[0])), ('arr', m, ('int', 0, 8)), 0)
            return k((m, ('glob', g), None), env)
        if n == 'Bin' and a[0] == 'Add':
            def add(b, env):
                how, p, off = b
                def done(x, env):
                    if off is None: return k((how, p, x), env)
                    return s.tmp(env, SIZE, ('op', 0, 16, 'add', off, x), lambda x, env: k((how, p, x), env))
                return s.val(a[2], env, lambda x, env: s.tmp(env, SIZE, ('conv', SIZE, x), done))
            return s.base(a[1], env, add)
        raise Out('pointer')
    def reborrow(s, p, t, want, env, k):
        """Lends on what leads from there: `t` is its type."""
        if t[0] == 'ref': return s.tmp(env, ('ref', want[1], t[2]), ('lend', want[1], ('deref', p)), k)
        return s.lit(env, SIZE, 0, lambda lo, env: s.tmp(env, SIZE, ('len', p), lambda hi, env: s.tmp(env, ('slice', want[1], t[2]), ('cutS', want[1], p, lo, hi), k)))
    def val(s, e, env, k, want=None, lend=False):
        """`want`: the type of the place it goes to; `lend`: to a parameter."""
        n, a = name(K(e)), args(K(e))
        if want is not None and want[0] == 'slice' and n in ('Call', 'Replace') and s.ety(e) != want:
            return s.val(e, env, lambda x, env: s.reborrow(('var', x), s.ety(e), want, env, k))
        if n == 'Panic': return s.val(a[0], env, lambda x, env: ('stop',))
        if s.is_place(e):
            t = s.ety(e); w = want or t
            if t[0] in ('ref', 'slice') and (t[1] and (lend or not w[1]) or t[0] == 'ref' and t != w):
                return s.place(e, env, lambda p, env: s.reborrow(p, t, w, env, k))
            return s.place(e, env, lambda p, env: s.tmp(env, t, ('get', p), k))
        if n == 'Int': return s.lit(env, s.c.ty(T(e)), int(a[0]), k)
        if inlist(e, 0) is not None:
            return s.place(a[0], env, lambda p, env: s.tmp(env, SIZE, ('count', p), lambda x, env: s.tmp(env, t0, ('conv', t0, x), k))) if (t0 := s.c.ty(T(e))) else None
        if n == 'Addr':
            if want is not None and want[0] == 'ref': m = want[1]
            else: m = int(a[1] == 'true')
            if name(T(e)) == 'Ptr' and s.c.ty(args(T(e))[0]) != s.ety(a[0]): raise Out('pointer')
            t = ('ref', m, s.ety(a[0]))
            return s.place(a[0], env, lambda p, env: s.tmp(env, t, ('lend', m, p), k))
        t = s.ety(e)
        if n == 'Bin':
            o, x, y = a
            if o in ('LAnd', 'LOr'):
                def first(l, env2):
                    other = lambda: s.val(y, env2, lambda r, env3: ('set', ('var', env.d), ('get', ('var', r))))
                    put = ('set', ('var', env.d), ('get', ('var', l)))
                    return ('ite', l, other(), put) if o == 'LAnd' else ('ite', l, put, other())
                return ('decl', BOOL, seq(s.val(x, env.new(), first), k(env.d, env.new())))
            tx = s.ety(x)
            if tx[0] == 'alt' and o in ('Eq', 'Ne') and name(K(y)) == 'Make' and copies(tx):
                j = int(args(K(y))[0][1][0]); d = env.d
                def say(b): return lambda env: s.lit(env, BOOL, b, lambda c, env: ('set', ('var', d), ('get', ('var', c))))
                return ('decl', t, seq(s.place(x, env.new(), lambda p, env: ('case', p, j, 'none', say(int(o == 'Eq'))(env.new()), say(int(o == 'Ne'))(env))), k(d, env.new())))
            if tx[0] not in ('int', 'bool'): raise Out('comparison of ' + ('enums' if tx[0] == 'alt' else 'views'))
            sb = tx[1:] if tx[0] == 'int' else (0, 1)
            return s.val(x, env, lambda l, env: s.val(y, env, lambda r, env: s.tmp(env, t, ('op', sb[0], sb[1], OPS[o], l, r), k)))
        if n == 'Un':
            o, x = a; tx = s.ety(x)
            if o == 'LNot': return s.val(x, env, lambda x, env: s.lit(env, BOOL, 0, lambda z, env: s.tmp(env, BOOL, ('op', 0, 1, 'eq', x, z), k)))
            if o == 'Neg': return s.val(x, env, lambda x, env: s.lit(env, tx, 0, lambda z, env: s.tmp(env, tx, ('op', tx[1], tx[2], 'sub', z, x), k)))
            return s.val(x, env, lambda x, env: s.lit(env, tx, -1 if tx[1] else 2 ** tx[2] - 1, lambda z, env: s.tmp(env, tx, ('op', tx[1], tx[2], 'xor', z, x), k)))
        if n == 'Cast':
            if s.ety(a[0])[0] not in ('int', 'bool') or t[0] != 'int': raise Out('pointer')
            return s.val(a[0], env, lambda x, env: s.tmp(env, t, ('conv', t, x), k))
        if n == 'Call':
            f = int(a[0]); ps, ret, src, never = s.c.sig(f); g = s.c.fn(f)
            def more(i, xs, env):
                if i == len(a[1]): return s.tmp(env, ret, ('call', g, xs), k)
                return s.val(a[1][i], env, lambda x, env: more(i + 1, xs + [x], env), want=ps[i], lend=True)
            return more(0, [], env)
        if n == 'Make':
            ts = []; u = t
            if a[0] != 'None':
                j = int(a[0][1][0]); u = variant(t, j); k0 = k
                k = lambda x, env: s.tmp(env, t, ('inj', t, j, x), k0)
                if not a[1]: return s.tmp(env, UNIT, ('unit',), k)
            for i in range(len(a[1]) - 1): ts.append(u[1]); u = u[2]
            ts.append(u)
            def more(i, xs, env):
                if i < len(a[1]): return s.val(a[1][i], env, lambda x, env: more(i + 1, xs + [x], env), want=ts[i])
                def pair(j, x, tt, env):
                    if j < 0: return k(x, env)
                    u = ('pair', ts[j], tt)
                    return s.tmp(env, u, ('mk', xs[j], x), lambda x, env: pair(j - 1, x, u, env))
                return pair(len(xs) - 2, xs[-1], ts[-1], env)
            return more(0, [], env)
        if n == 'Replace':
            to = a[0]
            if name(K(to)) == 'Addr': to = args(K(to))[0]
            tt = s.ety(to)
            return s.val(a[1], env, lambda x, env: s.place(to, env, lambda p, env: s.tmp(env, tt, ('swap', p, x), k)), want=tt)
        op = listop(a[0], a[1]) if n == 'Do' else None
        if op:
            before, which, L, v = op; w = want or t; d = env.d
            def done(x, env): return ('set', ('var', d), ('get', ('var', x)))
            if which == 'clear':
                tl = s.ety(L); c = s.block(before, env, lambda env: s.place(L, env, lambda p, env: ('set', p, ('start', tl))))
                return seq(c, s.tmp(env, UNIT, ('unit',), k) if t == UNIT else s.val(a[1], env, k))
            if which == 'push':
                el = s.ety(L)[2]
                b = s.block(before, env.new(), lambda env: s.val(v, env, lambda x, env: s.place(L, env, lambda p, env: ('set', ('var', d), ('push', p, x))), want=el))
            else:
                def have(p, c, env):
                    some = lambda env: s.tmp(env, w[2][1], ('last', p), lambda x, env: s.tmp(env, w, ('inj', w, 1, x), done))
                    none = lambda env: s.tmp(env, UNIT, ('unit',), lambda x, env: s.tmp(env, w, ('inj', w, 0, x), done))
                    return s.lit(env, SIZE, 0, lambda z, env: s.tmp(env, BOOL, ('op', 0, 16, 'ne', c, z), lambda y, env: ('ite', y, some(env), none(env))))
                b = s.block(before, env.new(), lambda env: s.place(L, env, lambda p, env: s.tmp(env, SIZE, ('count', p), lambda c, env: have(p, c, env))))
            return ('decl', w, seq(b, k(d, env.new())))
        if n == 'Do':
            if t == UNIT: return seq(s.block(a[0], env, lambda env2: s.val(a[1], env2, lambda x, env3: ('skip',))), s.tmp(env, UNIT, ('unit',), k))
            w = want or t; b = s.block(a[0], env.new(), lambda env2: s.val(a[1], env2, lambda x, env3: ('set', ('var', env.d), ('get', ('var', x))), want=w, lend=lend))
            return ('decl', w, seq(b, k(env.d, env.new())))
        if n == 'Slice':
            m = want[1] if want is not None and want[0] == 'slice' else t[1]
            def cut(b, env):
                how, p, off = b
                def size(lo, env):
                    def end(x, env):
                        return s.tmp(env, SIZE, ('op', 0, 16, 'add', lo, x), lambda hi, env: s.tmp(env, ('slice', m, t[2]), ('cutL', m, p, lo, hi) if how == 'list' else ('cutA', m, p, how, lo, hi) if how is not None else ('cutS', m, p, lo, hi), k))
                    return s.val(a[1], env, lambda x, env: s.tmp(env, SIZE, ('conv', SIZE, x), end))
                return s.lit(env, SIZE, 0, size) if off is None else size(off, env)
            return s.base(a[0], env, cut)
        if n == 'Half':
            if a[1] == 'true': raise Out('pointer')
            return s.place(a[0], env, lambda p, env: s.tmp(env, SIZE, ('len', p), k))
        if n == 'Empty': return s.tmp(env, want or t, ('start', want or t), k)
        if n == 'Check':
            def both(x, y, env):
                def wide(l, r, env):
                    def no(c, env): return seq(('ite', c, ('skip',), ('stop',)), k(x, env))
                    return s.lit(env, WIDE, 0, lambda z, env: s.tmp(env, BOOL, ('op', 1, 32, 'ge', l, z), lambda c, env: seq(('ite', c, ('skip',), ('stop',)), s.tmp(env, BOOL, ('op', 1, 32, 'le' if a[2] == 'true' else 'lt', l, r), no))))
                return s.tmp(env, WIDE, ('conv', WIDE, x), lambda l, env: s.tmp(env, WIDE, ('conv', WIDE, y), lambda r, env: wide(l, r, env)))
            return s.val(a[0], env, lambda x, env: s.val(a[1], env, lambda y, env: both(x, y, env)))
        if n == 'Show':
            if a[2]: raise Out('text with a place')
            return s.val(a[0], env, lambda x, env: s.tmp(env, UNIT, ('unit',), k), lend=True)
        raise Out({'CallP': 'function value', 'Func': 'function value', 'Closure': 'closure', 'Plain': 'closure'}.get(n, n))
    # statements
    def block(s, l, env, k):
        """`k` is what comes behind the last one, with its variables."""
        if not l: return k(env)
        x, rest = l[0], l[1:]; n, a = name(x), args(x)
        if n in ('Decl', 'Init', 'Take'):
            # Where a block inside of this list ends, its variables do.
            v = a[0] if n == 'Decl' else a[1][0][0] if n == 'Take' and a[1] else args(K(a[0]))[0] if n == 'Init' and name(K(a[0])) == 'Local' else None
            for j, y in enumerate(rest):
                if name(y) == 'End' and v in args(y)[0]:
                    if j + 1 < len(rest): return seq(s.block([x] + rest[:j], env, lambda env: ('skip',)), s.block(rest[j + 1:], env, k))
                    break
        more = lambda env: s.block(rest, env, k)
        if n == 'Decl':
            v = int(a[0]); t = s.vty(v)
            first = ('set', ('var', env.d), ('start', t)) if has_arr(t) and starts(t) else ('skip',)
            return ('decl', t, seq(first, more(env.new(v))))
        if n == 'Init':
            if name(K(a[0])) != 'Local': raise Out('node')
            v = int(args(K(a[0]))[0]); t = s.vty(v); d = env.d
            # Its value may use another variable of the same number in the tree: that is never so there.
            return ('decl', t, seq(s.val(a[1], env.new(), lambda y, env: ('set', ('var', d), ('get', ('var', y))), want=t, lend=s.vars[v][1] == 'Made'), more(env.new(v))))
        if n == 'Take':
            tt = T(a[0]); m = s.c.fields(tt); t = s.ety(a[0])
            a = [a[0], sorted(a[1], key=lambda b: 1 if "('slice', 1" in str(s.vty(int(b[0]))) or "('ref', 1" in str(s.vty(int(b[0]))) else 0)]
            def apart(y, env2):
                def each(bs, env2):
                    if not bs: return s.block(rest, env2, k)
                    v, i = int(bs[0][0]), int(bs[0][1]); p = ('var', y)
                    for _ in range(i): p = ('fld', p, 1)
                    if i < m - 1: p = ('fld', p, 0)
                    return ('decl', s.vty(v), seq(('set', ('var', env2.d), ('get', p)), each(bs[1:], env2.new(v))))
                return each(a[1], env2)
            return s.val(a[0], env, apart)
        return seq(s.stmt(n, a, env), more(env))
    def sub(s, l, env): return s.block(l, env, lambda env: ('skip',))
    def stmt(s, n, a, env):
        if n in ('End', 'Point'): return ('skip',)
        if n in ('Set', 'Update'):
            t = s.ety(a[0])
            def to(x, env):
                s.writing = True
                def end(p, env): s.writing = False; return ('set', p, ('get', ('var', x)))
                return s.place(a[0], env, end)
            return s.val(a[1], env, to, want=t)
        if n == 'Expr': return s.val(a[0], env, lambda x, env: ('skip',))
        if n == 'If': return s.val(a[0], env, lambda c, env: ('ite', c, s.sub(a[1], env), s.sub(a[2], env)))
        if n == 'While': return ('loop', s.val(a[0], env, lambda c, env: ('ite', c, s.sub(a[1], env), ('brk',))))
        if n == 'Loop': return ('loop', s.sub(a[0], env))
        if n == 'For':
            v, lo, hi, b = int(a[0]), a[1], a[2], a[3]; t = s.vty(v)
            def bound(e, env, k): return s.lit(env, WIDE, int(args(K(e))[0]), k) if name(K(e)) == 'Int' else s.val(e, env, k)
            return bound(lo, env, lambda x, env: bound(hi, env, lambda y, env: s.tmp(env, WIDE, ('conv', WIDE, x), lambda i, env: s.tmp(env, WIDE, ('conv', WIDE, y), lambda h, env: s.each_for(i, h, v, t, b, env)))))
        if n == 'Each':
            p, v, over, m, b = int(a[0]), None if a[1] == 'None' else int(a[1][1][0]), a[2], int(a[3]), a[4]
            tp = s.vty(p); mut = tp[1]
            def walk(sl, env):
                def go(i, env):
                    def turn(c, env):
                        e2 = env.new(p)
                        inner = s.sub(b, e2) if v is None else None
                        if v is not None:
                            tv = s.vty(v)
                            inner = ('decl', tv, seq(('set', ('var', e2.d), ('get', ('deref', ('var', env.d)))), s.sub(b, e2.new(v))))
                        body = ('decl', tp, seq(('set', ('var', env.d), ('lend', mut, ('at', ('var', sl), i))), seq(s.lit(e2, SIZE, 1, lambda o, e: ('set', ('var', i), ('op', 0, 16, 'add', i, o))), inner)))
                        return ('ite', c, body, ('brk',))
                    return ('loop', s.tmp(env, SIZE, ('len', ('var', sl)), lambda l, env: s.tmp(env, BOOL, ('op', 0, 16, 'lt', i, l), turn)))
                return s.lit(env, SIZE, 0, go)
            if m:
                el = s.c.ty(args(T(over))[1]) if name(T(over)) == 'Arr' else None
                if el is None: raise Out('list')
                return s.place(over, env, lambda q, env: s.lit(env, SIZE, 0, lambda lo, env: s.lit(env, SIZE, m, lambda hi, env: s.tmp(env, ('slice', mut, el), ('cutA', mut, q, m, lo, hi), walk))))
            if name(T(over)) != 'Slice': raise Out('list')
            t = s.ety(over)
            return s.val(over, env, walk, want=('slice', mut, t[2]), lend=True)
        if n == 'Match':
            t = s.ety(a[0])
            if t[0] not in ('int', 'bool'): raise Out('match')
            sb = t[1:] if t[0] == 'int' else (0, 1)
            def arms(x, env):
                def go(l, env):
                    if not l: return ('stop',) if a[3] == 'true' else s.sub(a[2], env)
                    def keys(ks, env):
                        if not ks: return go(l[1:], env)
                        return s.lit(env, t, int(ks[0]), lambda y, env: s.tmp(env, BOOL, ('op', sb[0], sb[1], 'eq', x, y), lambda c, env: ('ite', c, s.sub(l[0][1], env), keys(ks[1:], env))))
                    return keys(l[0][0], env)
                return go(a[1], env)
            return s.val(a[0], env, arms)
        if n == 'Break': return ('brk',)
        if n == 'Continue': return ('cont',)
        if n == 'Return':
            if a[0] == 'None' and True: return s.tmp(env, UNIT, ('unit',), lambda x, env: ('ret', x))
            return s.val(a[0][1][0], env, lambda x, env: ('ret', x), want=s.ret)
        if n == 'Never': return ('stop',)
        if n == 'MatchE':
            t = s.ety(a[0])
            def arms(p, env):
                def go(l, env):
                    if not l: return ('stop',) if a[3] == 'true' else s.sub(a[2], env)
                    def keys(ks, env):
                        if not ks: return go(l[1:], env)
                        j = int(ks[0]); u = variant(t, j); how, body = s.named(u, l[0][1], l[0][2], env, len(s.c.enums[int(args(T(a[0]))[0])]['variants'][j][1]))
                        return ('case', p, j, how, body, keys(ks[1:], env))
                    return keys(l[0][0], env)
                return go(a[1], env)
            return s.place(a[0], env, arms)
        raise Out({'Steps': 'chain'}.get(n, n))
    def named(s, u, binds, body, env, fs):
        """How a variant of `fs` values is looked at, and the arm with its names; the new variable has what it holds, or where that is."""
        y = env.d; env = env.new(); bs = [(int(v), int(i)) for v, i in binds]
        by = [s.vty(v) for v, _ in bs]; lent = [name(s.vars[v][2]) == 'Lent' for v, _ in bs]
        ref = any(lent) or not bs and not copies(u)
        how = int(any(l and b[1] for l, b in zip(lent, by))) if ref else 'none'
        base = ('deref', ('var', y)) if ref else ('var', y)
        order = sorted(range(len(bs)), key=lambda i: 0 if lent[i] or copies(by[i]) else 1)
        def each(l, env):
            if not l: return s.sub(body, env)
            i = l[0]; v, f = bs[i]; p = part(base, f, fs)
            e = ('lend', by[i][1], p) if lent[i] else ('get', p)
            return ('decl', by[i], seq(('set', ('var', env.d), e), each(l[1:], env.new(v))))
        return how, each(order, env)
    def each_for(s, i, h, v, t, b, env):
        def turn(c, env):
            e2 = env.new(v)
            return ('ite', c, ('decl', t, seq(('set', ('var', env.d), ('conv', t, i)), seq(s.lit(e2, WIDE, 1, lambda o, e: ('set', ('var', i), ('op', 1, 32, 'add', i, o))), s.sub(b, e2)))), ('brk',))
        return ('loop', s.tmp(env, BOOL, ('op', 1, 32, 'lt', i, h), turn))
def show(x):
    if isinstance(x, tuple): return '( ' + ' '.join(map(show, x)) + ' )'
    if isinstance(x, list): return '[ ' + ' '.join(map(show, x)) + ' ]'
    return str(x)
if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    with open(sys.argv[2], 'w') as o:
        for name_, said, ls in lines(sys.argv[1]):
            try:
                c = Case(ls); p = show(c.whole(said.startswith('!')))
                if c.stubs: said += ' (without the tree of a function)'
            except Out as e: p = 'outside: ' + str(e)
            o.write(f'{name_}\t{said}\t{p}\n')
