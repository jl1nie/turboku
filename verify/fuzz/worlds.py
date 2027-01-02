"""The examples, in order. One is a point in a table of six columns, and its name says which:

    SPINE LEAF ROOT / HOW PLACE / WHAT PLACE / USE / FLOW        SRu-l / addr x.f.* / set b1 / look / line

- SPINE, LEAF: the type of the variable `x`, from the outside in. S struct, A array, L list, E enum, P Option, R `&`, M `&mut`, V slice, W `[]mut`,
  O `own struct`, N node (struct), K node (enum). LEAF: u `u8`, b `bool`, s a text, f a function.
- ROOT: l a variable of the function, p a parameter, g a global variable.
- HOW: how a view `y` of a place in `x` is made, or a copy of it. WHAT: what is done then, to any place in `x` or in what it was made of.
- USE: what is done with `y` after that. FLOW: how the two stand to each other.
Of each column there is the entry `none`, so what is refused can be compared with the same program without one of its parts."""
from lang import *
import itertools, random

SPINES = 'SAELPRMVWONK'; LEAVES = 'ubsf'; ROOTS = 'lpg'
USES = ('ringset', 'ringtake', 'ringnew', 'ringread', 'none', 'look', 'write', 'pass', 'self', 'again', 'apart')
FLOWS = ('line', 'late', 'early', 'keepc', 'givew', 'fnval', 'clo2', 'actbrk', 'actcont', 'if', 'else', 'esle', 'back', 'brk', 'ret', 'cont', 'clo', 'cloall', 'both', 'twice', 'out', 'give', 'keepg', 'keepp', 'keepl', 'loop', 'while', 'end')
V = lambda n: ('v', n)
get = lambda p: ('get', p)
obs = lambda e: ('do', ('call', 'obs', [e]))
num = lambda n: ('num', U8, n)
idx = lambda p, i: ('i', p, ('num', SIZE, i))

class World:
    def __init__(s, spine, leaf, root):
        s.spine, s.leaf, s.root = spine, leaf, root; s.P = Prog(); s.P.globs.append(('yes', BOOL)); s.n = 0; s.stays = False; s.k = 0; s.origins = []; s.known = {}
        s.T = [None] * (len(spine) + 1); s.T[-1] = {'u': U8, 'b': BOOL, 's': TEXT, 'f': ('fn', 0, (U8,), U8)}[leaf]
        for i in reversed(range(len(spine))):
            c, t = spine[i], s.T[i + 1]; n = f'{c}{i}'
            s.T[i] = (s.P.struct(n, [('f', t), ('g', U8)]) if c == 'S' else ('arr', 2, t) if c == 'A' else ('list', 3, t) if c == 'L' else s.P.enum(n, [('No', []), ('On', [t])] if i == 0 else [(f'No{i}', []), (f'On{i}', [t])]) if c == 'E'
                else ('opt', t) if c == 'P' else ('ref', int(c == 'M'), t) if c in 'RM' else ('slice', int(c == 'W'), t) if c in 'VW' else s.own(n, t) if c == 'O'
                else s.P.struct(n, [('f', t), ('g', U8)], node=True) if c == 'N' else s.P.enum(n, [(f'Nu{i}', [U8]), (f'In{i}', [t])], node=True))
        s.check(); s.glob = root == 'g'
        s.x = ('g', 'Gx') if s.glob else V('x')
        s.pre = s.build(s.T[0], 'bx' if root in 'pg' else 'x')
        if s.glob: s.P.globs.append(('Gx', s.T[0])); s.P.globs.sort(key=lambda g: g[0] != 'yes'); s.pre.append(('set', s.x, get(V('bx'))))
        s.known['x'] = s.known['Gx'] = s.T[0]
        for v, i, arr in s.origins: s.known[v[1]] = ('arr', 2, s.T[i]) if arr == 'arr' else ('list', 3, s.T[i]) if arr else s.T[i]
        s.spots = list(s.places(s.x, 0, 'x'))
        s.more = s.spots + ([y for v, i, arr in s.origins for y in s.origin(v, i, arr)] if root != 'p' else [])
    def check(s):
        """What ku has no such type or value of."""
        for i, c in enumerate(s.spine):
            t = s.T[i + 1]; P = s.P
            if c in 'AVWLNK' and P.owns(t) and c != 'A': raise Skip('an owner in there')
            if c == 'A' and (not P.starts(t) or P.owns(t)): raise Skip('array without first values')
            if c in 'RM' and t[0] == 'sh' and False: raise Skip('')
            if c in 'NK' and not s.static(i + 1): pass
    def static(s, i): return True
    def own(s, n, t):
        r = s.P.struct(n, [('f', t), ('g', U8)], drop='close' + n)
        s.P.fn('close' + n, [('o', r)], None, [('take', r, [None if not s.P.owns(t) else 'f', 'g'], get(V('o'))), obs(get(V('g')))]); return r
    def number(s): s.n += 1; return num(s.n % 200 + 11)
    def name(s, p='b'): s.k += 1; return f'{p}{s.k}'
    def level(s, t): return s.T.index(t)
    # values
    def simple(s, t):
        """It can be written as one value."""
        return t[0] in ('u8', 'bool', 'fn') or t == TEXT or t[0] in ('st', 'en', 'opt') and all(map(s.simple, s.P.parts(t))) or t[0] == 'sh' and all(map(s.simple, s.inside(t)))
    def inside(s, t): d = s.P.types[t[1]]; return [f[1] for f in d['fields']] if d['kind'] == 'struct' else d['variants'][1][1]
    def value(s, t, inner=None):
        """`inner`: the value of the part of it that the spine goes on with."""
        k = t[0]
        if k == 'u8': return s.number()
        if k == 'bool': s.n += 1; return ('bool', s.n % 2)
        if k == 'fn': s.n += 1; n = s.n % 7 + 1; return ('fname', s.P.fn(f'plus{n}', [('a', U8)], U8, [('ret', ('bin', '+', get(V('a')), num(n)))]))
        if t == TEXT: s.n += 1; return ('text', chr(97 + s.n % 26) * (s.n % 3 + 1))
        if k == 'opt': return ('make', t, 'Some', [inner or s.value(t[1])])
        if k == 'en': v = s.P.types[t[1]]['variants'][1]; return ('make', t, v[0], [inner or s.value(v[1][0])])
        d = s.P.types[t[1]]; ts = s.inside(t)
        es = [inner or s.value(ts[0])] + [s.value(x) for x in ts[1:]]
        return ('make', t, None, es) if k == 'st' else ('new', t[1], None if d['kind'] == 'struct' else d['variants'][1][0], es)
    def build(s, t, v, origin=True):
        """Statements that make variable `v` of type `t`; what it looks at is in variables of its own, or global ones."""
        if s.simple(t): return [('let', v, t, s.value(t))]
        k = t[0]; w = s.name('i')
        if k in ('ref', 'slice'):
            el = t[2]; arr = k == 'slice'; ot = (('arr', 2, el) if s.P.starts(el) else ('list', 3, el)) if arr else el; b = s.name()
            stays = s.glob or s.stays
            if stays and ot[0] == 'list' and not s.P.nums(el): raise Skip('a view of a list that stays')
            out = s.build(ot, b, origin)
            if stays: s.P.globs.append(('G' + b, ot)); out.append(('set', ('g', 'G' + b), get(V(b)))); p = ('g', 'G' + b)
            else: p = V(b)
            if origin: s.origins.append((p, s.level(el), ot[0] if arr else ''))
            return out + [('let', v, t, ('cut', t[1], p, None, None) if arr else ('addr', t[1], p))]
        if k == 'arr':
            out = [('var', v, t)]
            for i in range(2): w = s.name('i'); out += s.build(t[2], w, origin and i == 0) + [('set', idx(V(v), i), get(V(w)))]
            return out
        if k == 'list':
            out = [('var', v, t)]
            for i in range(2): w = s.name('i'); out += s.build(t[2], w, origin and i == 0) + [('do', ('push', V(v), get(V(w))))]
            return out
        ts = s.P.parts(t) if k != 'sh' else s.inside(t)
        # What a node looks at has to stay.
        was = s.stays; s.stays |= k == 'sh'; b = s.build(ts[0], w, origin); s.stays = was
        return b + [('let', v, t, s.value(t, get(V(w))))]
    def fresh(s, t):
        """Another value: what has to stand before, and the value."""
        if s.simple(t): return [], s.value(t)
        v = s.name('n'); return s.build(t, v, False), get(V(v))
    # places
    def places(s, p, i, n):
        """(what is opened on the way, the place, its type, its name), along the spine from level `i`."""
        t = s.T[i]; yield ([], p, t, n)
        if i == len(s.spine): return
        c = s.spine[i]; rest = lambda q, m: s.places(q, i + 1, n + m)
        if c in 'SON': yield from rest(('f', p, 'f'), '.f'); yield ([], ('f', p, 'g'), U8, n + '.g')
        elif c in 'ALVW': yield from rest(idx(p, 0), '[0]'); yield ([], idx(p, 1), s.T[i + 1], n + '[1]')
        elif c in 'RM': yield from rest(('*', p), '.*')
        else:
            v = {'E': 'On' + str(i) * (i > 0), 'P': 'Some', 'K': f'In{i}'}[c]
            for h, m in (('ref', '?'), ('mut', '!')):
                z = s.name('z'); s.known[z] = ('ref', int(h == 'mut'), s.T[i + 1])
                for w, q, u, k in s.places(('*', V(z)), i + 1, n + m): yield ([(p, v, [(z, h)])] + w, q, u, k)

    def origin(s, v, i, arr):
        n = v[1]; t = s.T[i]
        if arr:
            yield ([], v, ('arr', 2, t) if arr == 'arr' else ('list', 3, t), n)
            yield from s.places(idx(v, 0), i, n + '[0]'); yield ([], idx(v, 1), t, n + '[1]')
        else: yield from s.places(v, i, n)
    def type_of(s, p):
        if p[0] in 'vg': return s.known[p[1]]
        t = s.type_of(p[1])
        if p[0] == 'f': return dict(s.P.types[t[1]]['fields'])[p[2]]
        return t[2]
    # looking at a value
    def look(s, p, t, d=0):
        k = t[0]
        if k == 'u8': return [obs(get(p))]
        if k == 'bool': return [('if', get(p), [obs(num(1))], [obs(num(2))])]
        if k == 'fn': return [obs(('via', p, [num(1)]))]
        if t == TEXT: return [obs(('conv', U8, ('len', p))), obs(get(idx(p, 0)))]
        if k == 'st': return [y for f, u in s.P.types[t[1]]['fields'] for y in s.look(('f', p, f), u, d + 1)]
        if k == 'ref': return s.look(('*', p), t[2], d + 1)
        if k == 'arr': return s.look(idx(p, 0), t[2], d + 1) + s.look(idx(p, 1), t[2], d + 1)
        if k in ('list', 'slice'): return [obs(('conv', U8, ('len', p))), ('if', ('bin', '>', ('len', p), ('num', SIZE, 0)), s.look(idx(p, 0), t[2], d + 1), [])]
        if k == 'sh' and s.P.types[t[1]]['kind'] == 'struct': return s.look(('f', p, 'f'), s.inside(t)[0], d + 1) + [obs(get(('f', p, 'g')))]
        vs = s.P.types[t[1]]['variants'] if k == 'sh' else s.P.variants(t); v, ts = vs[1]; z = s.name('z')
        if k == 'sh' or s.P.copies(ts[0]): return [('iflet', p, v, [(z, '')], s.look(V(z), ts[0], d + 1), [obs(num(0))])]
        if not s.P.copies(t): return [('iflet', p, v, [(None, '')], [obs(num(7))], [obs(num(0))])]
    # helpers
    def helper(s, what, t):
        n = f'{what}{len(s.P.fns)}'
        for m, f in s.P.fns.items():
            if f.get('key') == (what, t): return m
        y = V('a'); R = ('ref', 0, t); M = ('ref', 1, t)
        ps, ret, b, src = {'see': ([('a', R)], None, lambda: s.look(('*', y), t), None), 'eat': ([('a', t)], None, lambda: s.look(y, t), None),
            'id': ([('a', R)], R, lambda: [('ret', get(y))], None), 'idm': ([('a', M)], M, lambda: [('ret', get(y))], None),
            'pick': ([('a', R), ('b', R)], R, lambda: [('if', get(('g', 'yes')), [('ret', get(y))], []), ('ret', get(y))], [0]),
            'chg': ([('a', M)], None, lambda: s.change(('*', y), t), None), 'put': ([('a', M), ('b', t)], None, lambda: [('set', ('*', y), get(V('b')))], None),
            'two': ([('a', R), ('b', R)], None, lambda: s.look(('*', y), t) + s.look(('*', V('b')), t), None), 'twom': ([('a', M), ('b', M)], None, lambda: s.change(('*', y), t) + s.look(('*', V('b')), t), None),
            'mix': ([('a', R), ('b', U8)], None, lambda: s.look(('*', y), t) + [obs(get(V('b')))], None), 'num': ([('a', M)], U8, lambda: s.change(('*', y), t) + [('ret', num(9))], None),
            'beside': ([('a', ('ref', 0, U8)), ('b', t)], None, lambda: s.look(V('b'), t) + [obs(get(('*', y)))], None), 'plain': ([('f', ('fn', 0, (), None))], None, lambda: [('do', ('via', V('f'), []))], None),
            'both': ([('a', t), ('f', ('fn', 1, (), None))], None, lambda: [('do', ('via', V('f'), []))] + s.look(y, t), None),
            'run': ([('f', ('fn', 1, (), None))], None, lambda: [('do', ('via', V('f'), []))], None),
            'twice': ([('f', ('fn', 1, (), None))], None, lambda: [('do', ('via', V('f'), [])), ('do', ('via', V('f'), []))], None)}[what]
        s.P.fn(n, ps, ret, b(), src); s.P.fns[n]['key'] = (what, t); return n
    def change(s, p, t):
        """Changes it as a whole, as far as that goes without another value from elsewhere."""
        if s.simple(t) and not s.P.owns(t): return [('set', p, s.value(t))]
        if t[0] == 'list': return [('clear', p)]
        if t[0] in ('en', 'opt') and not s.P.owns(t): return [('set', p, ('make', t, s.P.variants(t)[0][0], []))]
        if t[0] == 'arr': return s.change(idx(p, 0), t[2])
        if t[0] == 'ref' and t[1]: return s.change(('*', p), t[2])
        if t[0] == 'slice' and t[1]: return s.change(idx(p, 0), t[2])
        if t[0] == 'sh' and s.P.types[t[1]]['kind'] == 'struct' or t[0] == 'st': return [('set', ('f', p, 'g'), s.number())]
        return []

def wrap(ws, l):
    """`l` inside of what is opened on the way."""
    for p, v, b in reversed(ws): l = [('iflet', p, v, b, l, [])]
    return l

def small(t): return t[0] in ('u8', 'bool', 'ref', 'slice', 'sh', 'fn')  # `for v in` gives no copy of others
def hows(w, spot):
    """(name, type of y, statements with a hole for what comes then, whether what y leads to can be written by it)."""
    ws, p, t, n = spot; P = w.P; y = lambda T, e: (T, lambda r: [('let', 'y', T, e)] + r)
    R, M = ('ref', 0, t), ('ref', 1, t); out = []
    def add(k, v): out.append((k, v[0], v[1]))
    add('addr', y(R, ('addr', 0, p))); add('addrm', y(M, ('addr', 1, p))); add('val', y(t, get(p)))
    add('id', y(R, ('call', w.helper('id', t), [('addr', 0, p)]))); add('idm', y(M, ('call', w.helper('idm', t), [('addr', 1, p)])))
    o = w.name('o'); pre, e = w.fresh(t); pick = y(R, ('call', w.helper('pick', t), [('addr', 0, p), ('addr', 0, V(o))])); add('pick', (R, lambda r: pre + [('let', o, t, e)] + pick[1](r)))
    n_ = len(P.types); H = P.struct(f'H{n_}', [('h', R), ('n', U8)]); add('hold', y(H, ('make', H, None, [('addr', 0, p), w.number()]))); I = P.struct(f'I{n_}', [('h', M), ('n', U8)]); add('holdm', y(I, ('make', I, None, [('addr', 1, p), w.number()])))
    add('some', y(('opt', R), ('make', ('opt', R), 'Some', [('addr', 0, p)])))
    if P.copies(t) and t[0] != 'fn':
        Q = P.struct(f'Q{len(P.types)}', [('a', t), ('r', ('opt', R))]); y_ = V('y')
        add('ring', (Q, lambda r: [('let', 'y', Q, ('make', Q, None, [get(p), ('make', ('opt', R), 'None', [])])), ('set', ('f', y_, 'r'), ('make', ('opt', R), 'Some', [('addr', 0, ('f', y_, 'a'))]))] + r))
    if t[0] in ('arr', 'list', 'slice') and t != TEXT:
        S, Z = ('slice', 0, t[2]), ('slice', 1, t[2]); one = ('num', SIZE, 1)
        add('cut', y(S, ('cut', 0, p, None, None))); add('cutm', y(Z, ('cut', 1, p, None, None))); add('part', y(S, ('cut', 0, p, one, None))); add('partm', y(Z, ('cut', 1, p, None, one)))
        for h, T in (('', t[2]), ('ref', ('ref', 0, t[2])), ('mut', ('ref', 1, t[2]))):
            if h or small(t[2]): add('each' + h, (T, lambda r, h=h: [('each', h, 'y', p, r)]))
    if t[0] == 'slice': add('cut' if t == TEXT else 'as', y(('slice', 0, t[2]), get(p) if t != TEXT else ('cut', 0, p, None, None)))
    if t[0] == 'ref': add('as', y(('ref', 0, t[2]), get(p))); 
    if t[0] == 'ref' and not (not t[1] and t[2][0] in ('ref', 'slice') and t[2][1]): add('on', y(('ref', t[1], t[2]), ('addr', t[1], ('*', p))))
    if t[0] in ('en', 'opt') or t[0] == 'sh' and P.types[t[1]]['kind'] == 'enum':
        vs = P.types[t[1]]['variants'] if t[0] == 'sh' else P.variants(t); v, ts = vs[1]
        for h, T in (('', ts[0]), ('ref', ('ref', 0, ts[0])), ('mut', ('ref', 1, ts[0]))): add('case' + h, (T, lambda r, h=h: [('iflet', p, v, [('y', h)], r, [])]))
    if t[0] in ('st', 'sh') and P.types[t[1]]['kind'] == 'struct':
        u = P.types[t[1]]['fields'][0][1]; f = f'in{w.level(t)}'
        if not (u[0] in ('ref', 'slice') and u[1]): P.fn(f, [('a', R)], ('ref', 0, u), [('ret', ('addr', 0, ('f', ('*', V('a')), 'f')))]); add('inner', y(('ref', 0, u), ('call', f, [('addr', 0, p)])))
    return out
def acts(w, spot):
    """(name, what stands before all, statements)."""
    ws, p, t, n = spot; P = w.P; out = [('read', [], w.look(p, t)), ('see', [], [('do', ('call', w.helper('see', t), [('addr', 0, p)]))]), ('chg', [], [('do', ('call', w.helper('chg', t), [('addr', 1, p)]))]), ('change', [], w.change(p, t))]
    z = lambda: w.name('v')
    a, e = w.fresh(t); out.append(('set', a, [('set', p, e)]))
    a, e = w.fresh(t); v = z(); out.append(('swap', a, [('let', v, t, ('replace', p, e))] + w.look(V(v), t)))
    v = z(); out.append(('val', [], [('let', v, t, get(p))] + w.look(V(v), t)))
    v = z(); out.append(('addr', [], [('let', v, ('ref', 0, t), ('addr', 0, p))] + w.look(V(v), ('ref', 0, t)))); v = z(); out.append(('addrm', [], [('let', v, ('ref', 1, t), ('addr', 1, p))] + w.change(('*', V(v)), t)))
    a, e = w.fresh(t); out.append(('put', a, [('do', ('call', w.helper('put', t), [('addr', 1, p), e]))]))
    out.append(('give', [], [('do', ('call', w.helper('eat', t), [get(p)]))]))
    if t[0] in ('arr', 'list', 'slice'):
        if small(t[2]): v = z(); out.append(('each', [], [('each', '', v, p, w.look(V(v), t[2]))]))
        if t[0] != 'arr': out.append(('len', [], [obs(('conv', U8, ('len', p)))]))
        if t != TEXT: v = z(); out.append(('eachm', [], [('each', 'mut', v, p, w.change(('*', V(v)), t[2]))]))
    if t[0] == 'list':
        a, e = w.fresh(t[2]); out.append(('push', a, [('do', ('push', p, e))])); v = z(); out.append(('pop', [], [('iflet', ('pop', p), 'Some', [(v, '')], w.look(V(v), t[2]), [])])); out.append(('clear', [], [('clear', p)]))
        v, u = z(), z(); out[-2] = ('pop', [], [('let', v, ('opt', t[2]), ('pop', p))] + w.look(V(v), ('opt', t[2])))
    if t[0] in ('en', 'opt'):
        out.append(('none', [], [('set', p, ('make', t, P.variants(t)[0][0], []))])); v, ts = P.variants(t)[1]
        for h in ('', 'ref', 'mut'): q = z(); out.append(('case' + h, [], [('iflet', p, v, [(q, h)], w.look(V(q), ('ref', 0, ts[0]) if h else ts[0]) if h != 'mut' else w.change(('*', V(q)), ts[0]), [])]))
    a, e = w.fresh(t); R, M = ('ref', 0, t), ('ref', 1, t)
    out.append(('two', [], [('do', ('call', w.helper('two', t), [('addr', 0, p), ('addr', 0, p)]))])); out.append(('twom', [], [('do', ('call', w.helper('twom', t), [('addr', 1, p), ('addr', 1, p)]))]))
    out.append(('mix', [], [('do', ('call', w.helper('mix', t), [('addr', 0, p), ('call', w.helper('num', t), [('addr', 1, p)])]))]))
    if t[0] in ('ref', 'slice') and t[1]: a, e = w.fresh(t); out.append(('renew', a, [('set', p, e)] + w.change(p, t)))
    if t[0] in ('ref', 'slice') and t != TEXT:
        # Another value goes in there, by a call or not, and then what that looks at changes.
        for k in ('feed', 'fed'):
            a, e = w.fresh(t); o = a[-1][3][2]; into = [('do', ('call', w.helper('put', t), [('addr', 1, p), e]))] if k == 'feed' else [('set', p, e)]
            c = w.change(o if t[0] == 'ref' else idx(o, 0), t[2])
            if c: out.append((k, a, into + c + w.look(p, t)))
    if t[0] == 'ref': out.append(('step', [], [('set', p, ('addr', t[1], ('*', p)))]))
    if t[0] == 'slice': out.append(('step', [], [('set', p, ('cut', t[1], p, ('num', SIZE, 0), ('num', SIZE, 1)))]))
    if t[0] in ('en', 'opt'): v, _ = P.variants(t)[1]; out.append(('is', [], [('iflet', p, v, [(None, '')], [obs(num(6))], [])]))
    if t[0] == 'bool': out.append(('same', [], [('if', ('bin', '==', get(p), get(p)), [obs(num(3))], [])]))
    if t[0] == 'sh': out.append(('same', [], [('if', ('bin', '==', get(p), get(p)), [obs(num(3))], [])]))
    if t[0] == 'arr': v = z(); out.append(('at', [], [('var', v, SIZE)] + w.look(('i', p, get(V(v))), t[2])))
    if t[0] == 'st':
        q, v = z(), z(); f = P.types[t[1]]['fields'][0][1]
        out.append(('apart', [], [('take', t, [q, v], get(p))] + w.look(V(q), f) + [obs(get(V(v)))]))
        out.append(('beside', [], [('do', ('call', w.helper('beside', t), [('addr', 0, ('f', p, 'g')), get(p)]))]))
    if t[0] == 'st' and P.types[t[1]]['drop']: out.append(('close', [], [('do', ('call', P.types[t[1]]['drop'], [get(p)]))]))
    return [o for o in out if o[2]]
def uses(w, Y):
    """(name, statements)."""
    y = V('y'); out = [('none', []), ('look', w.look(y, Y)), ('pass', [('do', ('call', w.helper('eat', Y), [get(y)]))])]
    t = Y
    if Y[0] in ('ref', 'slice') and Y[1]: out.append(('write', w.change(('*', y) if Y[0] == 'ref' else idx(y, 0), Y[2])))
    if Y[0] == 'st' and Y[1][0] == 'I': out.append(('write', w.change(('*', ('f', y, 'h')), w.P.types[Y[1]]['fields'][0][1][2])))
    if Y[0] == 'st' and Y[1][0] == 'Q':
        t, o = (f[1] for f in w.P.types[Y[1]]['fields']); ya, yr = ('f', y, 'a'), ('f', y, 'r'); no = ('make', o, 'None', []); v = w.name('v')
        if w.simple(t): out.append(('ringset', [('set', ya, w.value(t))] + w.look(yr, o))); out.append(('ringnew', [('let', v, Y, ('replace', y, ('make', Y, None, [w.value(t), no])))] + w.look(V(v), Y)))
        out.append(('ringtake', [('let', v, o, ('replace', yr, no))] + w.look(V(v), o))); out.append(('ringread', w.look(ya, t) + w.look(yr, o)))
    if Y[0] == 'st' and Y[1][0] == 'H' and w.P.types[Y[1]]['fields'][0][1] == ('ref', 0, U8): out.append(('self', [('set', y, ('make', Y, None, [('addr', 0, ('f', y, 'n')), w.number()]))] + w.look(y, Y)))
    if Y[0] == 'st': fs = w.P.types[Y[1]]['fields']; q, v = w.name('v'), w.name('v'); out.append(('apart', [('take', Y, [q, v], get(y))] + ([] if w.P.owns(fs[0][1]) else [obs(get(V(v)))])))
    if Y[0] in ('ref', 'slice') and Y[1]: q = w.name('v'); out.append(('again', [('let', q, Y, get(y))] + w.look(V(q), Y)))
    return [o for o in out if o[1] or o[0] == 'none']

def read_only(w, p, t):
    """Lent with `&`, it is not of type `&t` any more: a `&mut` or `[]mut` behind an `&` is one to read (LANGUAGE.md 26)."""
    if t[0] not in ('ref', 'slice') or not t[1]: return False
    while p[0] in ('f', 'i', '*'):
        p = p[1]; u = w.type_of(p)
        if u[0] in ('ref', 'slice') and not u[1]: return True
    return False
def key(w, h, a, u, f): return f'{w.spine}{w.leaf}-{w.root}/{h}/{a}/{u}/{f}'
class Table:
    """All that can be chosen for one world."""
    def __init__(s, spine, leaf, root):
        s.w = w = World(spine, leaf, root)
        s.how = {'none': None}; s.what = {'none': ([], [])}; s.at = {}
        for sp in w.spots:
            no = read_only(w, sp[1], sp[2])
            for k, T, f in hows(w, sp):
                if no and k in ('addr', 'id', 'pick', 'hold', 'some', 'addrm', 'idm', 'holdm', 'val', 'inner'): continue
                s.how[f'{k} {sp[3]}'] = (sp, T, f)
        for sp in w.more:
            no = read_only(w, sp[1], sp[2])
            for k, a, l in acts(w, sp):
                if no and k in ('see', 'chg', 'put', 'addr', 'addrm', 'val', 'swap', 'set', 'two', 'twom', 'mix', 'beside', 'apart', 'step', 'renew', 'feed', 'fed'): continue
                s.what[f'{k} {sp[3]}'] = (a, wrap(sp[0], l)); s.at[f'{k} {sp[3]}'] = sp
        s.hows, s.whats = list(s.how), list(s.what)
    def uses(s, h): return uses(s.w, s.how[h][1]) if s.how[h] else [('none', [])]
    def make(s, h, a, u, f):
        """The program, or None: the columns do not go together."""
        w = s.w; P = Prog(); P.types, P.nodes = w.P.types, w.P.nodes; P.globs = list(w.P.globs); P.fns = {n: dict(x) for n, x in w.P.fns.items()}
        before, act = s.what[a]; H = s.how[h]; Y = H[1] if H else None; use = dict(s.uses(h)).get(u)
        if use is None: return None
        y = V('y'); params = [('x', w.T[0])] if w.root == 'p' else []; ret = None; args = [get(V('bx'))] if params else []; after = []; extra = []
        ends = f in ('out', 'give', 'givew', 'keepg', 'keepp', 'keepl', 'keepc')
        if ends and (not H or u != 'look' or w.look(y, Y) is None): return None
        k = V('k'); O = ('opt', Y)
        def seen(p): return [('iflet', p, 'Some', [('r', '')], w.look(V('r'), Y), [obs(num(0))])] if P.copies(Y) else [('iflet', p, 'Some', [('r', 'ref')], w.look(V('r'), ('ref', 0, Y)), [obs(num(0))])]
        keep = [('set', k, ('make', O, 'Some', [get(y)]))]
        if f == 'line': b = act + use
        elif f == 'if': b = [('if', get(('g', 'yes')), act, [])] + use
        elif f == 'else': b = [('if', get(('g', 'yes')), act, use)]
        elif f == 'esle': b = [('if', get(('g', 'yes')), use, act)]
        elif f == 'back': b = [('for', 'i', num(0), num(2), use + act)]
        elif f == 'brk': b = [('loop', act + [('if', get(('g', 'yes')), [('break',)], [])])] + use
        elif f == 'actbrk': b = [('loop', [('if', ('not', get(('g', 'yes'))), [('break',)], []), ('if', get(('g', 'yes')), act + [('break',)], [])])] + use
        elif f == 'actcont': b = [('for', 'i', num(0), num(2), use + [('if', get(('g', 'yes')), act + [('continue',)], [])])]
        elif f == 'loop': b = [('loop', use + [('if', get(('g', 'yes')), [('break',)], [])] + act)]
        elif f == 'while': b = [('let', 'c', U8, num(0)), ('while', ('bin', '<', get(V('c')), num(2)), use + [('set', V('c'), ('bin', '+', get(V('c')), num(1)))] + act)]
        elif f == 'ret': b = [('if', get(('g', 'yes')), act + [('ret', None)], [])] + use
        elif f == 'cont': b = [('for', 'i', num(0), num(2), [('if', get(('g', 'yes')), [('continue',)], [])] + act)] + use
        elif f == 'clo': b = [('do', ('call', w.helper('run', None), [('clo', [], None, act)]))] + use
        elif f == 'clo2': r = w.helper('run', None); b = [('do', ('call', r, [('clo', [], None, [('do', ('call', r, [('clo', [], None, act)]))])]))] + use
        elif f == 'cloall': b = [('do', ('call', w.helper('run', None), [('clo', [], None, act + use)]))]
        elif f == 'twice': b = [('do', ('call', w.helper('twice', None), [('clo', [], None, use + act)]))]
        elif f in ('late', 'early'):
            # The variable gets its value later: on one way only, or on both.
            if not H or H[0][0] or not P.starts(Y) and Y[0] != 'st': return None
            if any(x[0] in ('ref', 'sh', 'fn') for x in P.within(Y)): return None
            l = H[2]([]); i = next((i for i, x in enumerate(l) if x[0] == 'let' and x[1] == 'y'), None)
            if i is None or i != len(l) - 1: return None
            put = l[:i] + [('set', y, l[i][3])]; b = [('var', 'y', Y), ('if', get(('g', 'yes')), put, [] if f == 'late' else put)] + act + use; H = None
        elif f == 'fnval': b = [('do', ('call', w.helper('plain', None), [('clo0', [], None, act)]))] + use
        elif f == 'keepc': b = [('do', ('call', w.helper('run', None), [('clo', [], None, keep)]))] + act
        elif f == 'both':
            if not H or u != 'look': return None
            b = [('do', ('call', w.helper('both', Y), [get(y), ('clo', [], None, act)]))]
        elif f == 'end':
            # What is used is used in a block that ends, and then something happens.
            b = [('block', use)] + act
        elif f == 'givew':
            if w.root != 'p' or P.plain(Y): return None
            b = act + [('ret', get(y))]; ret = Y; after = [('let', 'r', Y, None)] + w.look(V('r'), Y)
        elif f == 'give':
            b = act + [('ret', get(y))]; ret = Y; after = [('let', 'r', Y, None)] + w.look(V('r'), Y)
        elif f == 'keepg':
            b = [('set', ('g', 'Gk'), ('make', O, 'Some', [get(y)]))] + act; P.globs.append(('Gk', O)); after = seen(('g', 'Gk'))
        elif f == 'keepp':
            params = params + [('k', ('ref', 1, O))]; args = args + [('addr', 1, k)]; b = [('set', ('*', k), ('make', O, 'Some', [get(y)]))] + act; extra = [('let', 'k', O, ('make', O, 'None', []))]; after = seen(k)
        elif f in ('keepl', 'out'): b = keep + act
        for n in w.P.fns: P.fns.setdefault(n, w.P.fns[n])
        b = wrap(H[0][0], H[2](b)) if H else b
        if ret and w_falls(b): b = b + [('panic',)]
        if f == 'givew': params = params + [('w', ('ref', 0, U8))]; args = args + [('addr', 0, V('wu'))]; extra = [('let', 'wu', U8, num(5))]
        none = [('let', 'k', O, ('make', O, 'None', []))] if f in ('keepl', 'keepc', 'out') else []
        if params or f == 'give':
            build = [] if params and w.root == 'p' else w.pre
            if w.root == 'p': inner = before + none + b; outer = w.pre
            else: inner = w.pre + before + none + b; outer = []
            if f in ('keepl', 'keepc'): inner += seen(k)
            if f == 'out': return None
            P.fns['test'] = dict(params=params, ret=ret, src=[i for i, x in enumerate(params) if x[0] == ('w' if f == 'givew' else 'x') and not P.plain(x[1])] if ret and not P.plain(ret) else None, body=inner)
            call = ('call', 'test', args)
            main = outer + extra + ([('let', 'r', Y, call)] + after[1:] if ret else [('do', call)] + after)
        else:
            main = w.pre + before + none + b + (seen(k) if f in ('keepl', 'keepc') else after)
            if f == 'out': main = none + [('block', w.pre + before + b)] + seen(k)
        P.fns['main'] = dict(params=[], ret=None, src=None, body=main)
        prune(P); return P
def w_falls(b):
    """The end of it can be reached."""
    if not b: return True
    x = b[-1]
    if x[0] in ('ret', 'panic', 'break', 'continue'): return False
    return True
def prune(P):
    """Only the functions and types that are used."""
    need, todo = {'main'}, ['main']; types = set()
    def see(t):
        if t[1:] and t[0] in ('st', 'en', 'sh') and t[1] not in types:
            types.add(t[1]); d = P.types[t[1]]
            for x in ([f[1] for f in d['fields']] if d['kind'] == 'struct' else [x for v in d['variants'] for x in v[1]]): deep(x)
            if d['drop'] and d['drop'] not in need: need.add(d['drop']); todo.append(d['drop'])
    def deep(x):
        for t in walk(x):
            if t and isinstance(t[0], str):
                if t[0] in ('st', 'en', 'sh') and len(t) == 2 and isinstance(t[1], str): see(t)
                elif t[0] == 'new': see(('sh', t[1]))
                elif t[0] in ('call', 'fname') and t[1] in P.fns and t[1] not in need: need.add(t[1]); todo.append(t[1])
    for g in P.globs: deep(g[1])
    while todo:
        f = P.fns[todo.pop()]; deep(f['params']); deep(f['body'])
        if f['ret']: deep(f['ret'])
    used = {t[1] for f in need for t in walk(P.fns[f]['body']) if t and t[0] == 'g'}; P.globs = [g for g in P.globs if g[0] in used or g[0] == 'yes']
    P.fns = {n: f for n, f in P.fns.items() if n in need}; P.types = {n: t for n, t in P.types.items() if n in types}
    P.nodes = any(t['node'] for t in P.types.values())
def worlds(n):
    """All of at most `n` steps, the short ones first."""
    for d in range(n + 1):
        for c in itertools.product(SPINES, repeat=d):
            for l in LEAVES:
                for r in ROOTS: yield ''.join(c), l, r
