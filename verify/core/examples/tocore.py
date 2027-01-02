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
def has_arr(t): return t[0] in ('arr', 'list') or t[0] == 'own' and has_arr(t[2]) or t[0] == 'pair' and (has_arr(t[1]) or has_arr(t[2]))
def owns(t): return t[0] == 'own' or t[0] in ('pair', 'alt', 'arr', 'list') and any(owns(x) for x in t[1:] if isinstance(x, tuple))
def views(t): return t[0] in ('ref', 'slice') or t[0] == 'fun' and t[1] or any(views(x) for x in t[1:] if isinstance(x, tuple))
def copies(t): return not t[1] if t[0] == 'fun' else t[0] != 'own' and not (t[0] in ('ref', 'slice') and t[1]) and (t[0] in ('ref', 'slice') or all(copies(x) for x in t[1:] if isinstance(x, tuple)))
def starts(t): return starts(t[1]) if t[0] == 'alt' else t[0] not in ('ref', 'node', 'own', 'fun') and all(starts(x) for x in t[1:] if isinstance(x, tuple) and t[0] in ('pair', 'arr'))
def product(fs):
    if not fs: return UNIT
    r = fs[-1]
    for f in reversed(fs[:-1]): r = ('pair', f, r)
    return r
def row(ts):
    r = UNIT
    for t in reversed(ts): r = ('pair', t, r)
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
def strip(x, acts):
    """Without the points where nothing is done."""
    if isinstance(x, tuple): return (x[0], strip(x[1], acts))
    if isinstance(x, dict): return {k: strip(v, acts) for k, v in x.items()}
    if isinstance(x, list): return [strip(y, acts) for y in x if not (isinstance(y, tuple) and y[0] == 'Point' and not acts.get(int(y[1][0])))]
    return x
class Env:
    def __init__(s, m, d): s.m, s.d = m, d
    def new(s, v=None):
        m = s.m
        if v is not None: m = dict(m); m[v] = s.d
        return Env(m, s.d + 1)
    def also(s, v, x):
        m = dict(s.m); m[v] = x; return Env(m, s.d)
class Case:
    def __init__(s, ls):
        s.structs = [read(l[3:])[1] for l in ls if l.startswith('YS ')]
        s.enums = [read(l[3:])[1] for l in ls if l.startswith('YE ')]
        s.globals = [read(l[3:]) for l in ls if l.startswith('YG ')]
        s.sigs = [read(l[3:]) for l in ls if l.startswith('YF ')]
        s.trees = {}; s.acts = {}
        for l in ls:
            if l.startswith('Y '):
                f = read(l[2:]); s.trees[int(f[0])] = f
        # Where there are values with an owner: the tree with the points where something is cleaned up, and what.
        if any(d['own'] == 'true' and d['room'] == 'None' for d in s.structs):
            for l in ls:
                if l.startswith('Z '): f = read(l[2:]); s.trees[int(f[0])] = f
                if l.startswith('YA '): f = read(l[3:]); s.acts[int(f[0])] = {int(n): a for n, a in f[1]}
            s.trees = {i: strip(f, s.acts.get(i, {})) for i, f in s.trees.items()}
        s.stubs = 0; s.globs = []; s.where = {}; s.fns = {}; s.order = []; s.nodes = []; s.shapes = []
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
            if d['own'] == 'true' and d['room'] != 'None': return UNIT  # a mark: what it does is in how `new` takes a place
            if d['node'] == 'true': raise Out('node as a value')
            fs = [s.ty(f[1], [s.ty(x, sub) for x in a[1]]) for f in d['fields']]
            return ('own', int(a[0]), product(fs)) if d['own'] == 'true' else product(fs)
        if n == 'Enum':
            d = s.enums[int(a[0])]
            if d['node'] == 'true': raise Out('node as a value')
            sub2 = [s.ty(x, sub) for x in a[1]]; r = UNIT
            for v in reversed(d['variants']): r = ('alt', product([s.ty(x, sub2) for x in v[1]]), r)
            return r
        if n == 'Ref': return ('node', s.node(a[0]))
        if n in ('Fn', 'Clo'): return ('fun', int(n == 'Clo'), s.shape(a[0][1] if isinstance(a[0], tuple) else a[0]))
        raise Out({'Ptr': 'pointer'}.get(n, n))
    def shape(s, d):
        """The number of a signature. What is given back may look where the closure and the parameters do."""
        ps = [s.ty(p) for p in d['params']]; ret = s.ty(d['ret'])
        x = ('sig', ps, ret, [0] + [i + 1 for i, p in enumerate(ps) if views(p)] if views(ret) else [])
        if x not in s.shapes: s.shapes.append(x)
        return s.shapes.index(x)
    def made(s, key, f):
        """A function that is none of the program: `f` gives it."""
        if key not in s.fns: s.fns[key] = len(s.order); s.order.append(f)
        return s.fns[key]
    def is_node(s, t): return name(t) in ('Struct', 'Enum') and (s.structs if name(t) == 'Struct' else s.enums)[int(args(t)[0])]['node'] == 'true'
    def node(s, t):
        k = (name(t), int(args(t)[0]))
        if k not in s.nodes: s.nodes.append(k)
        return s.nodes.index(k)
    def common(s, t):
        """The types of the fields that all nodes of this type have."""
        if name(t) == 'Struct': return [s.ty(f[1]) for f in s.structs[int(args(t)[0])]['fields']]
        d = s.enums[int(args(t)[0])]
        return [s.ty(x) for x in d['variants'][0][1][:len(d['common'])]] if d['variants'] else []
    def only(s, t, j):
        """Those that only variant `j` has."""
        if name(t) == 'Struct': return []
        d = s.enums[int(args(t)[0])]; return [s.ty(x) for x in d['variants'][j][1][len(d['common']):]]
    def all_nodes(s):
        out = []
        while len(out) < len(s.nodes):
            k = s.nodes[len(out)]; t = (k[0], [k[1], []])
            out.append(('type', product(s.common(t)), [product(s.only(t, j)) for j in range(1 if k[0] == 'Struct' else len(s.enums[k[1]]['variants']))]))
        return out
    def marks(s, i):
        """It gets or gives a mark, or it gives memory: what it does is in how `new` takes a place."""
        g = s.sigs[i][1][1]
        return any(name(t) == 'Struct' and s.structs[int(args(t)[0])]['own'] == 'true' and s.structs[int(args(t)[0])]['room'] != 'None' for t in g['params'] + [g['ret']])
    def fields(s, t):
        return len(s.common(t)) if s.is_node(t) else len(s.structs[int(args(t)[0])]['fields'])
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
        raise Out('global with a function' if t[0] == 'fun' else 'global with a reference')
    # functions
    def fn(s, i):
        if i not in s.fns:
            s.fns[i] = len(s.order); s.order.append(i)
        return s.fns[i]
    def sig(s, i):
        g = s.sigs[i]; ps = [s.ty(p) for p in g[1][1]['params']]; ret = s.ty(g[1][1]['ret'])
        src = g[3][1][0] if g[3] != 'None' else None
        if src is None: src = [k for k, p in enumerate(ps) if views(p)] if views(ret) else []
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
            if not s.lib(i) and name(s.sigs[i][1][1]['ret']) != 'Ptr': s.fn(i)
        out = []; k = 0
        while k < len(s.order):
            i = s.order[k]; k += 1
            if callable(i): out.append(i())
            elif s.marks(i): out.append(s.stub(i))
            elif i in s.trees and not s.lib(i): out.append(Fn(s, i).go())
            elif s.lib(i) or bad: out.append(s.stub(i)); s.stubs += not s.lib(i)
            else: raise Out('no tree')
        if bad and not any(i in s.trees for i in s.order if not callable(i) and not s.lib(i)): raise Out('the compiler stopped before the trees')
        return ('prog', [('glob', t, m, s.zero(t)) for t, m in s.globs], out, main, s.all_nodes(), s.shapes)
class Fn:
    def __init__(s, c, i):
        s.c, s.i = c, i; f = c.trees[i]
        s.vars = f[2]; s.body = f[3]; s.texts = f[5]; s.ptr = {}; s.written = set(); s.writing = False; s.early_ = set()
        s.clos = f[4]; s.caps = {}; s.made = {}
        s.look(f[3]); s.look([x[2] for x in f[4]])
    def look(s, x):
        """What the pointers made by `&x` are for."""
        if isinstance(x, list):
            for y in x: s.look(y)
        elif isinstance(x, dict):
            for y in x.values(): s.look(y)
        elif isinstance(x, tuple):
            if x[0] == 'Init' and name(K(x[1][0])) == 'Local' and s.vars[v := int(args(K(x[1][0]))[0])][1] == 'Made' and name(s.vars[v][2]) in ('Slice', 'Ptr'): s.made[v] = x[1][1]
            if x[0] in ('Init', 'Set') and name(K(x[1][0])) == 'Local' and name(K(x[1][1])) == 'Addr':
                s.ptr[int(args(K(x[1][0]))[0])] = int(args(K(x[1][1]))[1] == 'true')
            if x[0] in ('Set', 'Update') or x[0] == 'Addr' and x[1][1] == 'true': s.through(x[1][0])
            if x[0] == 'TE' and name(x[1]['k']) == 'Slice' and name(x[1]['ty']) == 'Slice' and args(x[1]['ty'])[1] == 'true': s.through(args(x[1]['k'])[0])
            if x[0] == 'Each': s.ptr.setdefault(int(x[1][0]), 0)
            s.look(x[1])
    def through(s, e):
        """What the compiler made on the way to this place is for writing."""
        v = s.root(e, False)
        if v in s.ptr and name(K(e)) != 'Local': s.ptr[v] = 1
        while name(K(e)) != 'Local' or int(args(K(e))[0]) in s.made:
            n, a = name(K(e)), args(K(e))
            if n == 'Local': v = int(a[0]); s.written |= {v} if name(s.vars[v][2]) == 'Slice' else set(); e = s.made[v]
            elif n == 'Do': s.look(a[0]); e = a[1]
            elif n in ('Field', 'Index', 'Half', 'Slice', 'Addr'): e = a[0]
            elif n == 'Bin': e = a[1]
            else: break
    def vty(s, v):
        if v in s.caps: return s.caps[v][1]
        t = s.c.ty(s.vars[v][2], ptr=s.ptr.get(v))
        return ('slice', 1, t[2]) if v in s.written else t
    def ety(s, e):
        if name(K(e)) == 'Deref' and name(T(x := args(K(e))[0])) == 'Lent':
            t = s.ety(x)
            if t[0] == 'ref': return t[2]
        if name(K(e)) == 'Field' and s.c.is_node(T(args(K(e))[0])): return s.c.common(T(args(K(e))[0]))[int(args(K(e))[1])]
        if name(K(e)) == 'Field' and name(T(args(K(e))[0])) == 'Struct':
            # As it is declared: behind an `&` the tree says `[]T` of a `[]mut T`.
            a = args(K(e)); t = s.ety(a[0]); t = t[2] if t[0] == 'own' else t; i, m = int(a[1]), s.c.fields(T(a[0]))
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
    # closures
    def root(s, e, far=True):
        """The variable where the way of this place or view begins."""
        n, a = name(K(e)), args(K(e))
        if n == 'Local': return s.root(s.made[int(a[0])]) if far and int(a[0]) in s.made else int(a[0])
        if n == 'Do': return s.root(a[1], far)
        if n == 'Bin' and a[0] == 'Add': return s.root(a[1], far)
        return s.root(a[0], far) if n in ('Field', 'Index', 'Half', 'Deref', 'Slice', 'Addr', 'Cast') else None
    def changes(s, x, v, t):
        """Whether a closure changes `v`, or what that leads to."""
        if isinstance(x, list): return any(s.changes(y, v, t) for y in x)
        if isinstance(x, dict): return any(s.changes(y, v, t) for y in x.values())
        if not isinstance(x, tuple): return False
        n, a = x
        if n in ('Set', 'Update') and s.root(a[0]) == v: return True
        if n == 'Init' and name(K(a[0])) == 'Local' and s.ptr.get(int(args(K(a[0]))[0])) and s.root(a[1]) == v: return True
        if n == 'Each' and isinstance(a, list) and s.vty(int(a[0]))[1] and s.root(a[2]) == v: return True
        if n == 'MatchE' and s.root(a[0]) == v and any(s.vty(int(b[0]))[0] == 'ref' and s.vty(int(b[0]))[1] for z in a[1] for b in z[1]): return True
        if n == 'Closure': return s.changes(s.clos[int(a[0])][2], v, t)
        if n == 'TE':
            k, b = name(a['k']), args(a['k'])
            if k == 'Addr' and b[1] == 'true' and s.root(b[0]) == v: return True
            if k == 'Slice' and name(a['ty']) == 'Slice' and args(a['ty'])[1] == 'true' and s.root(b[0]) == v: return True
            if k == 'Replace' and s.root(b[0]) == v: return True
            if t[0] in ('ref', 'slice') and t[1] and s.is_place(x) and s.root(x) == v and views(w := s.ety(x)) and not copies(w):
                return name(a['ty']) != 'Slice' or args(a['ty'])[1] == 'true'
            if k == 'Call':
                ps = s.c.sig(int(b[0]))[0]
                return any(s.changes(y, v, t) for p, y in zip(ps, b[1]) if not (s.is_place(y) and s.root(y) == v and copies(p)))
            return s.changes(a['k'], v, t)
        return s.changes(a, v, t)
    def sets(s, x, v):
        """Whether it, or a field of it, gets another value."""
        def me(e):
            while name(K(e)) == 'Field': e = args(K(e))[0]
            return name(K(e)) == 'Local' and int(args(K(e))[0]) == v
        if isinstance(x, list): return any(s.sets(y, v) for y in x)
        if isinstance(x, dict): return any(s.sets(y, v) for y in x.values())
        if not isinstance(x, tuple): return False
        if x[0] in ('Set', 'Update', 'Replace') and me(x[1][0]): return True
        if x[0] == 'Closure': return s.sets(s.clos[int(x[1][0])][2], v)
        if x[0] == 'Addr' and me(x[1][0]) and x[1][1] == 'true': return True
        return s.sets(x[1], v)
    def gives(s, x, v):
        """Whether it is given away as a whole: then it is not only lent on."""
        if isinstance(x, list): return any(s.gives(y, v) for y in x)
        if isinstance(x, dict): return any(s.gives(y, v) for y in x.values())
        if not isinstance(x, tuple): return False
        me = lambda e: isinstance(e, tuple) and e[0] == 'TE' and name(K(e)) == 'Local' and int(args(K(e))[0]) == v
        if x[0] == 'Init' and me(x[1][1]): return name(K(x[1][0])) != 'Local' or s.vars[int(args(K(x[1][0]))[0])][1] != 'Made'
        if x[0] in ('Set', 'Replace', 'Do') and me(x[1][1]) or x[0] == 'Return' and x[1][0] != 'None' and me(x[1][0][1][0]) or x[0] == 'Make' and any(map(me, x[1][1])): return True
        if x[0] == 'Closure': return s.gives(s.clos[int(x[1][0])][2], v)
        return s.gives(x[1], v)
    def closure(s, n, t, env, k):
        """Each variable of outside is lent: to be changed, if the closure does that. What is lent already is lent on."""
        c = s.clos[n]; vs = list(dict.fromkeys(int(v) for v in c[4])); caps = {}
        for v in vs:
            u = s.vty(v); m = int(s.changes(c[2], v, u))
            if u[0] == 'fun' and u[1]: caps[v] = (False, u)
            elif u[0] in ('ref', 'slice') and not s.sets(c[2], v) and not (u[1] and s.gives(c[2], v)): caps[v] = (False, (u[0], int(m and u[1]), u[2]))
            else: caps[v] = (True, u, m)
        ts = [('ref', caps[v][2], caps[v][1]) if caps[v][0] else caps[v][1] for v in vs]
        g = s.c.made((s.i, 'closure', n), lambda: Inner(s, n, t, vs, caps, ts).go())
        def more(i, xs, env):
            if i == len(vs): return s.row(ts, xs, env, lambda x, env: s.tmp(env, t, ('fun', t[1], t[2], g, row(ts), x), k))
            next_ = lambda x, env: more(i + 1, xs + [x], env)
            def one(p, env):
                if caps[vs[i]][0]: return s.tmp(env, ts[i], ('lend', ts[i][1], p), next_)
                if ts[i][0] in ('ref', 'slice'): return s.reborrow(p, s.vty(vs[i]), ts[i], env, next_)
                return s.tmp(env, ts[i], ('get', p), next_)
            return s.place(('TE', {'k': ('Local', [str(vs[i])]), 'ty': s.vars[vs[i]][2]}), env, one)
        return more(0, [], env)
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
            return k(('deref', ('var', env.m[v])) if v in s.caps and s.caps[v][0] else ('var', env.m[v]), env)
        if n == 'Global':
            g = s.c.globals[int(a[0])]
            return k(('glob', s.c.glob(int(a[0]), s.c.ty(g[1]), int(g[2] == 'true'))), env)
        if n == 'Field':
            i, m = int(a[1]), s.c.fields(T(a[0])) if name(T(a[0])) == 'Struct' or s.c.is_node(T(a[0])) else 0
            if not m: raise Out('field behind a pointer')
            own = not s.c.is_node(T(a[0])) and s.ety(a[0])[0] == 'own'
            def f(p, env):
                if own: p = ('fld', p, 1)
                for _ in range(i): p = ('fld', p, 1)
                if i < m - 1: p = ('fld', p, 0)
                return k(p, env)
            if s.c.is_node(T(a[0])): return s.shared(a[0], env, lambda p, env: f(('com', p), env))
            return s.place(a[0], env, f)
        if n == 'Deref':
            if name(T(a[0])) == 'Ref': raise Out('node as a value')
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
    def shared(s, e, env, k):
        """The place of the `Shared` whose node `e` is."""
        if name(K(e)) != 'Deref': raise Out('node as a value')
        x = args(K(e))[0]
        return s.place(x, env, k) if s.is_place(x) else s.val(x, env, lambda x, env: k(('var', x), env))
    def row(s, ts, xs, env, k):
        """All that a closure has: pairs, with `unit` behind."""
        def pair(j, x, tt, env):
            if j < 0: return k(x, env)
            u = ('pair', ts[j], tt)
            return s.tmp(env, u, ('mk', xs[j], x), lambda x, env: pair(j - 1, x, u, env))
        return s.tmp(env, UNIT, ('unit',), lambda x, env: pair(len(xs) - 1, x, UNIT, env))
    def together(s, ts, xs, env, k):
        """The values in these variables as one."""
        if not ts: return s.tmp(env, UNIT, ('unit',), k)
        def pair(j, x, tt, env):
            if j < 0: return k(x, env)
            u = ('pair', ts[j], tt)
            return s.tmp(env, u, ('mk', xs[j], x), lambda x, env: pair(j - 1, x, u, env))
        return pair(len(xs) - 2, xs[-1], ts[-1], env)
    def new_node(s, t, make, env, k):
        """First the values, then the place."""
        if name(K(make)) != 'Make': raise Out('node as a value')
        a = args(K(make)); j = int(a[0][1][0]) if a[0] != 'None' else 0
        cs, vs = s.c.common(t), s.c.only(t, j); ts = cs + vs; m = len(cs); n = s.c.node(t)
        def more(i, xs, env):
            if i < len(ts): return s.val(a[1][i], env, lambda x, env: more(i + 1, xs + [x], env), want=ts[i])
            return s.together(cs, xs[:m], env, lambda c, env: s.together(vs, xs[m:], env, lambda v, env:
                s.tmp(env, ('pair', product(cs), product(vs)), ('mk', c, v), lambda x, env: k(('new', n, j, x), env))))
        return more(0, [], env)
    def maybe(s, c):
        """`if let Some(v) = e` of an `Option<&T>`, as the compiler writes it out: `v` and `e`."""
        if name(K(c)) != 'Do' or len(args(K(c))[0]) != 1: return None
        l, x = args(K(c)); l = l[0]
        if l[0] != 'Init' or name(K(x)) != 'Bin' or args(K(x))[0] != 'Ne' or name(K(l[1][1])) != 'Cast' or name(T(l[1][1])) not in ('Ref', 'Fn', 'Lent') or name(K(args(K(x))[2])) != 'Int': return None
        e = args(K(l[1][1]))[0]
        return (int(args(K(l[1][0]))[0]), e) if name(T(e)) == 'Enum' else None
    def some(s, v, e, env, yes, no):
        return s.place(e, env, lambda p, env: ('case', p, 1, 'none', s.sub(yes, env.new(v)), no(env)))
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
            m = int(s.texts[int(a[0])]); g = s.c.glob((s.i, 'str', int(a[0])), ('arr', m, ('int', 0, 8)), int(m == 0))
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
        if want is not None and want[0] == 'slice' and n == 'Replace' and s.ety(e) != want:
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
            s.writing = bool(m)
            def done(p, env): s.writing = False; return s.tmp(env, t, ('lend', m, p), k)
            return s.place(a[0], env, done)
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
            if tx[0] == 'node' and name(K(y)) != 'Int' and o in ('Eq', 'Ne'):
                def no(x, env): return k(x, env) if o == 'Eq' else s.lit(env, BOOL, 0, lambda z, env: s.tmp(env, BOOL, ('op', 0, 1, 'eq', x, z), k))
                return s.val(x, env, lambda l, env: s.val(y, env, lambda r, env: s.tmp(env, BOOL, ('same', l, r), no)))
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
            # The tree has the type that is wanted already.
            if ret[0] in ('ref', 'slice') and not (w := want or t)[1] and ret[1]:
                k0 = k; k = lambda x, env: s.reborrow(('var', x), ret, w, env, k0)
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
            if t[0] == 'own':
                u = t[2]; k1 = k
                k = lambda x, env: s.tmp(env, t, ('own', t[1], x), k1)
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
        if n == 'Closure': return s.closure(int(a[0]), t, env, k)
        if n == 'CallP':
            sig = s.c.shapes[s.ety(a[0])[2]]
            def more(f, i, xs, env):
                if i == len(a[1]): return s.tmp(env, sig[2], ('via', f, xs), k)
                return s.val(a[1][i], env, lambda x, env: more(f, i + 1, xs + [x], env), want=sig[1][i], lend=True)
            return s.val(a[0], env, lambda f, env: more(f, 0, [], env))
        if n in ('Func', 'Plain'):
            _, ps, ret, src = s.c.shapes[t[2]]; h = int(n == 'Plain'); d = len(ps) + h; xs = list(range(h, d))
            inner = lambda e, has: lambda: ('fn', has + ps, ret, inside(src, h), ('decl', ret, ('seq', ('set', ('var', d), e()), ('ret', d))))
            if n == 'Func':
                f = int(a[0]); g = s.c.made(('named', f, t[2]), inner(lambda: ('call', s.c.fn(f), xs), []))
                return s.tmp(env, UNIT, ('unit',), lambda x, env: s.tmp(env, t, ('fun', t[1], t[2], g, UNIT, x), k))
            u = ('fun', 0, t[2]); g = s.c.made(('plain', t[2]), inner(lambda: ('via', 0, xs), [u]))
            return s.val(a[0], env, lambda x, env: s.row([u], [x], env, lambda x, env: s.tmp(env, t, ('fun', t[1], t[2], g, row([u]), x), k)))
        raise Out(n)
    # owners
    def mentions(s, x, v):
        if isinstance(x, tuple):
            if x[0] == 'Local' and isinstance(x[1], list) and int(x[1][0]) == v: return True
            if x[0] == 'Point': return any(int(args(a)[-1 if name(a) != 'Flag' else 1]) == v for a in s.c.acts.get(s.i, {}).get(int(x[1][0]), []))
            return s.mentions(x[1], v)
        if isinstance(x, dict): return any(s.mentions(y, v) for y in x.values())
        return isinstance(x, list) and any(s.mentions(y, v) for y in x)
    def behind(s, x, a, v, n=0):
        """2 if `v` is named somewhere behind the statement with the parts `a`, 1 if that statement was there, otherwise 0."""
        if isinstance(x, tuple):
            if x[1] is a: return 1
            if n: return 2 if s.mentions(x, v) else 1
            return s.behind(x[1], a, v)
        for y in x.values() if isinstance(x, dict) else x if isinstance(x, list) else []:
            n = s.behind(y, a, v, n)
            if n == 2: return 2
        return n
    def unpack(s, y, t, m, env, k):
        """The `m` values that variable `y` has, each in a variable of its own."""
        def go(y, j, xs, env):
            if j == m - 1: return k(xs + [y], env)
            e2 = env.new().new()
            return ('split', y, go(env.d + 1, j + 1, xs + [env.d], e2))
        return go(y, 0, [], env)
    def count(s, t):
        n, a = name(t), args(t)
        return len(s.c.structs[int(a[0])]['fields'])
    def drop(s, x, tt, env, k):
        """Cleans up what variable `x` has, of this type of the compiler."""
        t = s.c.ty(tt)
        if not owns(t): return k(env)
        n, a = name(tt), args(tt)
        if t[0] == 'own':
            f = int(s.c.structs[int(a[0])]['drop'][1][0]); ret = s.c.sig(f)[1]
            return s.tmp(env, ret, ('call', s.c.fn(f), [x]), lambda _, env: k(env))
        if n == 'Struct':
            fs = [f[1] for f in s.c.structs[int(a[0])]['fields']]
            if a[1]: raise Out('type with parameters and an owner')
            def each(l, env): return s.drop(l[0][0], l[0][1], env, lambda env: each(l[1:], env)) if l else k(env)
            return s.unpack(x, t, len(fs), env, lambda xs, env: each(list(zip(xs, fs)), env))
        if n == 'Enum':
            vs = s.c.enums[int(a[0])]['variants']
            def sub(t): return a[1][int(args(t)[0])] if name(t) == 'Param' else t
            def arm(j):
                if j == len(vs): return ('stop',)
                fs = [sub(f) for f in vs[j][1]]; y = env.d; e2 = env.new()
                def each(l, env): return s.drop(l[0][0], l[0][1], env, lambda env: each(l[1:], env)) if l else ('skip',)
                body = s.unpack(y, variant(t, j), len(fs), e2, lambda xs, env: each(list(zip(xs, fs)), env)) if owns(variant(t, j)) else ('skip',)
                return ('case', ('var', x), j, 'none', body, arm(j + 1))
            return seq(arm(0), k(env))
        raise Out('array of owners')
    def drops(s, acts, env, k):
        if not acts: return k(env)
        a = acts[0]
        if name(a) != 'Drop': raise Out('cleaned up by a flag')
        v = int(args(a)[0])
        if v not in env.m: raise Out('a variable from elsewhere')
        return s.drop(env.m[v], s.vars[v][2], env, lambda env: s.drops(acts[1:], env, k))
    def early(s, x, rest):
        """Variables with an owner that get their value inside of an expression of `x` and are still there behind that."""
        out = []
        def go(y):
            if isinstance(y, tuple):
                if y[0] == 'Do':
                    for z in y[1][0]:
                        if name(z) == 'Init' and name(K(args(z)[0])) == 'Local':
                            v = int(args(K(args(z)[0]))[0])
                            if v not in s.early_ and owns(s.vty(v)) and s.times([x] + rest, v) > s.times(y, v): out.append(v)
                go(y[1])
            elif isinstance(y, dict):
                for z in y.values(): go(z)
            elif isinstance(y, list):
                for z in y: go(z)
        b = args(x); go(b[:1] if name(x) in ('If', 'While', 'Match', 'MatchE') else [b] if name(x) not in ('Loop', 'For', 'Each') else [])
        return out
    def times(s, x, v):
        if isinstance(x, tuple):
            if x[0] == 'Local' and isinstance(x[1], list) and int(x[1][0]) == v: return 1
            if x[0] == 'Point': return int(s.mentions(x, v))
            return s.times(x[1], v)
        if isinstance(x, dict): return sum(s.times(y, v) for y in x.values())
        return sum(s.times(y, v) for y in x) if isinstance(x, list) else 0
    # statements
    def block(s, l, env, k):
        """`k` is what comes behind the last one, with its variables."""
        if not l: return k(env)
        x, rest = l[0], l[1:]; n, a = name(x), args(x)
        if n in ('Expr', 'Init', 'Set', 'Update', 'Return', 'If', 'Match', 'MatchE', 'Take') and (vs := s.early(x, rest)):
            s.early_ |= set(vs); v = vs[0]
            def all_(vs, env): return ('decl', s.vty(vs[0]), all_(vs[1:], env.new(vs[0]))) if vs else s.block(l, env, k)
            return all_(vs, env)
        if n == 'Point':
            acts = s.c.acts.get(s.i, {}).get(int(a[0]), [])
            if acts and rest and name(rest[0]) == 'Return' and args(rest[0])[0] != 'None':
                # The value is worked out before anything is cleaned up.
                return s.val(args(rest[0])[0][1][0], env, lambda x, env: s.drops(acts, env, lambda env: ('ret', x)), want=s.ret)
            if acts and rest and name(rest[0]) == 'Set':
                b = args(rest[0]); t = s.ety(b[0])
                return s.val(b[1], env, lambda x, env: s.drops(acts, env, lambda env: seq(s.place(b[0], env, lambda p, env: ('set', p, ('get', ('var', x)))), s.block(rest[1:], env, k))), want=t)
            return s.drops(acts, env, lambda env: s.block(rest, env, k))
        if n in ('Decl', 'Init', 'Take'):
            # Where a block inside of this list ends, its variables do.
            v = a[0] if n == 'Decl' else a[1][0][0] if n == 'Take' and a[1] else args(K(a[0]))[0] if n == 'Init' and name(K(a[0])) == 'Local' else None
            for j, y in enumerate(rest):
                if name(y) == 'End' and v in args(y)[0]:
                    if any(s.mentions(z, int(v)) for z in rest[j + 1:]): continue
                    if j + 1 < len(rest): return seq(s.block([x] + rest[:j], env, lambda env: ('skip',)), s.block(rest[j + 1:], env, k))
                    break
        more = lambda env: s.block(rest, env, k)
        if n == 'Decl':
            v = int(a[0]); t = s.vty(v)
            first = ('set', ('var', env.d), ('start', t)) if has_arr(t) and starts(t) else ('skip',)
            return ('decl', t, seq(first, more(env.new(v))))
        if n == 'Init':
            if name(K(a[0])) != 'Local': raise Out('node as a value')
            v = int(args(K(a[0]))[0]); t = s.vty(v); d = env.d
            if v in s.early_: return seq(s.val(a[1], env, lambda y, env: ('set', ('var', env.m[v]), ('get', ('var', y))), want=t), more(env))
            if t[0] == 'node' and name(K(a[1])) == 'Cast' and name(T(args(K(a[1]))[0])) == 'Ptr':
                y = rest[0]; rest = rest[1:]
                return ('decl', t, seq(s.new_node(T(y[1][0]), y[1][1], env.new(), lambda e, env: ('set', ('var', d), e)), s.block(rest, env.new(v), k)))
            # Its value may use another variable of the same number in the tree: that is never so there.
            return ('decl', t, seq(s.val(a[1], env.new(), lambda y, env: ('set', ('var', d), ('get', ('var', y))), want=t, lend=s.vars[v][1] == 'Made'), more(env.new(v))))
        if n == 'Take':
            tt = T(a[0]); m = s.c.fields(tt); t = s.ety(a[0])
            a = [a[0], sorted(a[1], key=lambda b: 1 if "('slice', 1" in str(s.vty(int(b[0]))) or "('ref', 1" in str(s.vty(int(b[0]))) else 0)]
            def apart(y, env2):
                if t[0] == 'own': return s.tmp(env2, t[2], ('apart', t[1], y), lambda y, env2: fields(y, t[2], env2))
                return fields(y, t, env2)
            def fields(y, t, env2):
                if owns(t) or not copies(t):
                    def have(xs, env2):
                        for v, i in a[1]: env2 = env2.also(int(v), xs[int(i)])
                        return s.block(rest, env2, k)
                    return s.unpack(y, t, m, env2, have)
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
        if n in ('If', 'While') and (z := s.maybe(a[0])):
            return s.some(z[0], z[1], env, a[1], lambda env: s.sub(a[2], env)) if n == 'If' else ('loop', s.some(z[0], z[1], env, a[1], lambda env: ('brk',)))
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
            nt = T(a[0]) if s.c.is_node(T(a[0])) else None
            t = None if nt else s.ety(a[0])
            # If a way takes what is in a variable with an owner, the variable is over in the other ways too, where nothing is to be cleaned up.
            gone = t is not None and owns(t) and (name(K(a[0])) == 'Local' or not s.is_place(a[0])) and any(owns(s.vty(int(v))) for z in a[1] for v, _ in z[1])
            me = int(args(K(a[0]))[0]) if gone and name(K(a[0])) == 'Local' else None
            # Unless it is used behind this: then whatever way takes it puts another one there.
            if me is not None and s.behind(s.body, a, me) == 2: gone = False
            def arms(p, env):
                def rest(env):
                    if not gone or s.mentions(a[2], me): return s.sub(a[2], env)
                    b = s.sub(a[2], env); taken = {int(x) for z in a[1] for x in z[0]}
                    def over(j):
                        if j == len(s.c.enums[int(args(T(a[0]))[0])]['variants']): return ('stop',)
                        return over(j + 1) if j in taken or owns(variant(t, j)) else ('case', p, j, 'none', ('skip',), over(j + 1))
                    return seq(over(0), b)
                def go(l, env):
                    if not l: return ('stop',) if a[3] == 'true' else rest(env)
                    def keys(ks, env):
                        if not ks: return go(l[1:], env)
                        j = int(ks[0])
                        if t is not None and l[0][1] and any(variant(t, int(x)) != variant(t, j) for x in ks): raise Out('ways with other fields')
                        if nt:
                            fs = s.c.only(nt, j); c = len(s.c.common(nt))
                            how, body = s.named(product(fs), [(v, int(i) - c) for v, i in l[0][1]], l[0][2], env, len(fs))
                            return ('look', p, j, how, body, keys(ks[1:], env))
                        if not l[0][1] and not (gone and not s.mentions(l[0][2], me)): return s.tmp(env, BOOL, ('is', p, j), lambda c, env: ('ite', c, s.sub(l[0][2], env), keys(ks[1:], env)))
                        u = variant(t, j); how, body = s.named(u, l[0][1], l[0][2], env, len(s.c.enums[int(args(T(a[0]))[0])]['variants'][j][1]), p[0] == 'var' and owns(t) and not (gone and not s.mentions(l[0][2], me)))
                        return ('case', p, j, how, body, keys(ks[1:], env))
                    return keys(l[0][0], env)
                return go(a[1], env)
            return s.shared(a[0], env, arms) if nt else s.place(a[0], env, arms)
        raise Out({'Steps': 'chain'}.get(n, n))
    def named(s, u, binds, body, env, fs, whole=False):
        """How a variant of `fs` values is looked at, and the arm with its names; the new variable has what it holds, or where that is."""
        y = env.d; env = env.new(); bs = [(int(v), int(i)) for v, i in binds]
        by = [s.vty(v) for v, _ in bs]; lent = [name(s.vars[v][4]) != 'No' for v, _ in bs]
        # A variable with an owner that gives none of it away keeps it.
        ref = any(lent) or not bs and not copies(u) or whole and not any(owns(t) for t in by)
        if owns(u) and not ref:
            def have(xs, env):
                for v, i in bs: env = env.also(v, xs[i])
                return s.sub(body, env)
            return 'none', s.unpack(y, u, fs, env, have)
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
def inside(src, m):
    """Where a result may look, by the parameters of the function that a closure of `m` variables is."""
    return [p for x in src for p in (range(m) if x == 0 else [x - 1 + m])]
class Inner(Fn):
    """The function that a closure is: first it is given what the closure has, each variable by itself."""
    def __init__(s, up, n, t, vs, caps, has):
        s.__dict__.update(up.__dict__); s.caps = caps; s.early_ = set(); s.writing = False
        s.vs, s.has, s.body, s.params = vs, has, up.clos[n][2], [int(v) for v in up.clos[n][1]]
        _, s.ps, s.ret, s.src = s.c.shapes[t[2]]
    def go(s):
        m = len(s.vs); env = Env({v: i for i, v in enumerate(s.vs + s.params)}, m + len(s.ps))
        return ('fn', s.has + s.ps, s.ret, inside(s.src, m), s.block(s.body, env, lambda env: ('skip',)))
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
            except RecursionError: p = 'outside: a type that leads to itself'
            o.write(f'{name_}\t{said}\t{p}\n')
