"""Examples that do not fit into the table of worlds.py, each with all that can be put into its holes."""
from worlds import *
def pair_of_views():
    """A struct with two views: who gets it by `&mut` can put one where the other leads. Then one of the two sources changes."""
    for t, mk in ((U8, lambda n: num(n)), (TEXT, lambda n: ('text', 'abc'[n % 3])), (('arr', 2, U8), None)):
        R = ('ref', 0, t)
        for way in ('call', 'here', 'none'):
            for lent in (0, 1):
                for ch in ('a', 'b', 'p', 'none'):
                    for look in ('p', 's', 'none'):
                        P = Prog(); P.globs.append(('yes', BOOL)); W = World('', 'u', 'l'); W.P = P
                        S = P.struct('S', [('p', ('ref', 1, R)), ('q', R)]); M = ('ref', lent, S); y = V('a')
                        move = lambda s: [('set', ('*', ('f', s, 'p')), get(('f', s, 'q')))]
                        P.fn('mix', [('a', M)], None, move(('*', y)) if lent else W.look(('*', ('*', ('f', ('*', y), 'p'))), t))
                        val = (lambda n: [('let', n, t, mk(ord(n)))]) if mk else (lambda n: [('var', n, t), ('set', idx(V(n), 0), num(ord(n))), ('set', idx(V(n), 1), num(ord(n) - 50))])
                        b = val('a') + val('b') + [('let', 'p', R, ('addr', 0, V('a'))), ('let', 's', S, ('make', S, None, [('addr', 1, V('p')), ('addr', 0, V('b'))]))]
                        b += {'call': [('do', ('call', 'mix', [('addr', lent, V('s'))]))], 'here': move(V('s')), 'none': []}[way]
                        b += {'a': W.change(V('a'), t), 'b': W.change(V('b'), t), 'p': [('set', V('p'), ('addr', 0, V('a')))], 'none': []}[ch]
                        b += {'p': W.look(('*', V('p')), t), 's': W.look(('*', ('f', V('s'), 'q')), t), 'none': []}[look]
                        P.fn('main', [], None, b); prune(P); yield f'two-{t[0]}/{way}{lent}/{ch}/{look}', P
def owners():
    """What an owner looks at, two steps away, changes before it is cleaned up."""
    for kind in 'own', 'plain':
        for deep in (0, 1, 2):
            for src in ('enum', 'list', 'var'):
                for ch in ('first', 'late', 'none', 'inner'):
                    for end in ('end', 'call', 'ret', 'loop', 'set', 'apart'):
                        P = Prog(); P.globs.append(('yes', BOOL)); W = World('', 'u', 'l'); W.P = P
                        v = TEXT; E = P.enum('E', [('No', [U8]), ('On', [v])]); T = ('ref', 0, v); F = T
                        for _ in range(deep): F = ('ref', 1, F)
                        O = P.struct('O', [('f', F), ('g', U8)], drop='done' if kind == 'own' else None); q = ('f', V('o'), 'f')
                        for _ in range(deep): q = ('*', q)
                        P.fn('done', [('o', O)], None, W.look(('*', q), v) + [('take', O, [None, 'g'], get(V('o'))), obs(get(V('g')))])
                        e = {'enum': ('make', E, 'On', [('text', 'abc')]), 'var': ('text', 'abc')}.get(src); change = {'enum': [('set', V('e'), ('make', E, 'No', [num(3)]))], 'list': [('clear', V('e'))], 'var': [('set', V('e'), ('text', 'z'))]}[src]
                        b = [('let', 's0', T, get(V('t')))] + [('let', f's{i + 1}', ('ref', 1, x), ('addr', 1, V(f's{i}'))) for i, x in enumerate([T, ('ref', 1, T)][:deep])] + [('let', 'o', O, ('make', O, None, [get(V(f's{deep}')), num(5)]))]
                        use = [('do', ('call', 'done', [get(V('o'))]))] if end == 'call' else [('ret', None)] if end == 'ret' else [('take', O, [None, 'g'], get(V('o'))), obs(get(V('g')))] if end == 'apart' else []
                        if end == 'set':
                            b = [('let', 'n0', v, ('text', 'new')), ('let', 'm0', T, ('addr', 0, V('n0')))] + [('let', f'm{i + 1}', ('ref', 1, x), ('addr', 1, V(f'm{i}'))) for i, x in enumerate([T, ('ref', 1, T)][:deep])] + b
                            use = [('set', V('o'), ('make', O, None, [get(V(f'm{deep}')), num(6)]))]
                        if end == 'loop': b = [('for', 'i', num(0), num(2), b + (change if ch == 'first' else []))] + (change if ch == 'late' else [])
                        else: b = b + (change if ch == 'first' else [('set', V('s0'), get(V('s0')))] if ch == 'inner' else []) + use
                        if ch == 'late' and end != 'loop': b = [('block', b)] + change if end != 'ret' else b
                        if src == 'enum': b = [('let', 'e', E, e), ('iflet', V('e'), 'On', [('t', 'ref')], b, [])]
                        elif src == 'list': b = [('var', 'e', ('list', 3, v)), ('do', ('push', V('e'), ('text', 'abc'))), ('let', 't', T, ('addr', 0, idx(V('e'), 0)))] + b
                        else: b = [('let', 'e', v, e), ('let', 't', T, ('addr', 0, V('e')))] + b
                        P.fn('main', [], None, b); prune(P); yield f'owner-{kind}{deep}/{src}/{ch}/{end}', P
def stored():
    """A view that came as an argument, one of a variable of the function, or one of what stays, goes through a reference to where it may or may not be kept."""
    for spine in ('A', 'L', 'S', 'N', 'MA', 'ML', 'MS', 'W', 'WA', 'RW', 'RM', 'NA', 'NL', 'NS', 'SN', 'SNA', 'RN', 'RNA', 'RSN', 'RSNA', 'RSNL', 'MSNA', 'MSW', 'SMA', 'VNA', 'K', 'RK', 'P', 'MP', 'E', 'ME'):
        for leaf in 's', 'u':
            for root in 'p', 'l', 'g':
                try: W = World(spine if leaf == 's' else spine + 'R', leaf, root)
                except Skip: continue
                V1 = TEXT if leaf == 's' else ('ref', 0, U8)
                for (w, p, t, n) in W.spots:
                    if t != V1 and not (t[0] in ('arr', 'list') and t[2] == V1) and not (t[0] == 'slice' and t[2] == V1 and t[1]): continue
                    if '?' in n: continue
                    ways = [('set', lambda v: [('set', p, v)]), ('mut', lambda v: [('let', 'y', ('ref', 1, t), ('addr', 1, p)), ('set', ('*', V('y')), v)]), ('swap', lambda v: [('do', ('replace', p, v))])] if t == V1 else \
                        [('cut', lambda v: [('let', 'y', ('slice', 1, V1), ('cut', 1, p, None, None)), ('set', idx(V('y'), 0), v)]), ('part', lambda v: [('let', 'y', ('slice', 1, V1), ('cut', 1, p, None, num(1))), ('set', idx(V('y'), 0), v)])]
                    for how, make in ways:
                        for src in 'arg', 'own', 'text':
                            yield from stored1(W, spine, leaf, root, w, n, how, make, src, V1)
def stored1(W, spine, leaf, root, w, n, how, make, src, V1):
    P = Prog(); P.types, P.nodes = W.P.types, W.P.nodes; P.globs = list(W.P.globs); P.fns = {k: dict(x) for k, x in W.P.fns.items()}
    v = get(V('s')) if src == 'arg' else get(V('q')) if src == 'own' else ('text', 'kk') if leaf == 's' else None
    if v is None: return
    mine = [] if src != 'own' else [('let', 'q0', U8, num(7)), ('let', 'q', V1, ('addr', 0, V('q0')))] if leaf == 'u' else [('var', 'q0', ('arr', 2, U8)), ('set', idx(V('q0'), 0), num(7)), ('let', 'q', V1, ('cut', 0, V('q0'), None, None))]
    try: b = mine + wrap(w, make(v))
    except (Skip, KeyError): return
    P.fns['test'] = dict(params=([('x', W.T[0])] if root == 'p' else []) + [('s', V1)], ret=None, src=None, body=(W.pre if root == 'l' else []) + b)
    a = [('let', 'a0', U8, num(9)), ('let', 'a', V1, ('addr', 0, V('a0')))] if leaf == 'u' else [('let', 'a', V1, ('text', 'aa'))]
    P.fns['main'] = dict(params=[], ret=None, src=None, body=(W.pre if root != 'l' else []) + a + [('do', ('call', 'test', ([get(V('bx'))] if root == 'p' else []) + [get(V('a'))]))])
    prune(P); yield f'stored-{spine}{leaf}{root}/{how}/{n.replace(".", "_")}/{src}', P
def two_steps():
    """One of some references becomes another one, and then something changes by way of one of them, while who looks by way of one is there."""
    for c in ('arr', 2), ('list', 3), ('slice', 1), ('st', None):
        for lent in (0, 1):
            for at in (0, 1):
                for new in (0, 1, None):
                    for ch in (0, 1, 'a', 'b', 'c', None):
                        P = Prog(); R = ('ref', 1, U8); put = lambda p, n: ('set', p, num(n))
                        b = [('let', v, U8, num(i + 1)) for i, v in enumerate('abc')]
                        if c[0] == 'st': T = P.struct('S', [('f', R), ('g', R)]); b += [('let', 'x', T, ('make', T, None, [('addr', 1, V('a')), ('addr', 1, V('b'))]))]; part = lambda i: ('f', V('x'), 'fg'[i])
                        else:
                            part = lambda i: idx(V('x'), i); T = (c[0], c[1], R)
                            if c[0] == 'arr': continue  # references have no first value
                            b += [('var', 'x0' if c[0] == 'slice' else 'x', ('list', 3, R))] + [('do', ('push', V('x0' if c[0] == 'slice' else 'x'), ('addr', 1, V(v)))) for v in 'ab'] + ([('let', 'x', T, ('cut', 1, V('x0'), None, None))] if c[0] == 'slice' else [])
                        b += [('let', 'y', ('ref', lent, U8), ('addr', lent, ('*', part(at))))] + ([('set', part(new), ('addr', 1, V('c')))] if new is not None else [])
                        b += [put(V(ch), 50) if isinstance(ch, str) else put(('*', part(ch)), 60)] if ch is not None else []
                        P.fn('main', [], None, b + [obs(get(('*', V('y'))))]); prune(P); yield f'steps-{c[0]}{lent}/{at}/{new}/{ch}', P
def deep_result():
    """What a function gives lies two steps behind its argument, and the last one ends before."""
    for t, mk, look in (U8, num, lambda p: [obs(get(p))]), (TEXT, lambda n: ('text', 'abc'[n % 3]), lambda p: [obs(get(idx(p, 0)))]):
        for shape in 'ref', 'mut', 'st', 'opt', 'list':
            for end in 'block', 'change', 'none':
                P = Prog(); R = ('ref', 0, t); S = P.struct('S', [('p', R)]) if shape == 'st' else ('opt', R) if shape == 'opt' else ('list', 2, R) if shape == 'list' else R; A = ('ref', int(shape == 'mut'), S)
                a = ('*', V('a')); mk1 = lambda v: ('make', S, None, [v]) if shape == 'st' else ('make', S, 'Some', [v]) if shape == 'opt' else v
                P.fn('deep', [('a', A)], R, [('iflet', a, 'Some', [('z', '')], [('ret', get(V('z')))], []), ('panic',)] if shape == 'opt' else [('ret', get(('f', a, 'p') if shape == 'st' else idx(a, 0) if shape == 'list' else a))], [0])
                inner = [('let', 'v', t, mk(7))] + ([('do', ('push', V('p'), ('addr', 0, V('v'))))] if shape == 'list' else [('set', V('p'), mk1(('addr', 0, V('v'))))]) + [('set', V('r'), ('call', 'deep', [('addr', A[1], V('p'))]))]
                b = [('let', 'k', t, mk(3)), ('let', 'r', R, ('addr', 0, V('k')))] + ([('var', 'p', S)] if shape == 'list' else [('let', 'p', S, mk1(('addr', 0, V('k'))))])
                b += [('block', inner)] if end == 'block' else inner + ([('set', V('v'), mk(8))] if end == 'change' else [])
                P.fn('main', [], None, b + look(('*', V('r')))); prune(P); yield f'deep-{t[0]}/{shape}/{end}', P
def other_ref():
    """`replace` takes a reference out, by way of which somebody looks already; then something changes by way of it, or by the new one."""
    R = ('ref', 1, U8)
    for where in 'var', 'st', 'opt':
        for lent in (0, 1):
            for ch in 'old', 'new', 'a', 'c', 'none':
                for first in (0, 1):
                    P = Prog(); S = P.struct('S', [('f', R), ('g', U8)]); x = V('x'); p = {'var': x, 'st': ('f', x, 'f'), 'opt': ('*', V('z'))}[where]
                    b = [('let', 'a', U8, num(1)), ('let', 'c', U8, num(3)), {'var': ('let', 'x', R, ('addr', 1, V('a'))), 'st': ('let', 'x', S, ('make', S, None, [('addr', 1, V('a')), num(5)])), 'opt': ('let', 'x', ('opt', R), ('make', ('opt', R), 'Some', [('addr', 1, V('a'))]))}[where]]
                    c = [('let', 'y', ('ref', lent, U8), ('addr', lent, ('*', p))), ('let', 'old', R, ('replace', p, ('addr', 1, V('c'))))]
                    do = {'old': [('set', ('*', V('old')), num(9))], 'new': [('set', ('*', p), num(9))], 'a': [('set', V('a'), num(9))], 'c': [('set', V('c'), num(9))], 'none': []}[ch]
                    use = [obs(get(('*', V('y'))))]; c += do + use if first else use + do
                    P.fn('main', [], None, b + ([('iflet', x, 'Some', [('z', 'mut')], c, [])] if where == 'opt' else c)); prune(P); yield f'other-{where}{lent}/{ch}/{"late" if first else "early"}', P
    # The one that came out is used, and what it leads to has changed.
    for t, R, mk in (U8, ('ref', 0, U8), lambda a: ('addr', 0, a)), (U8, R, lambda a: ('addr', 1, a)), (('arr', 2, U8), TEXT, lambda a: ('cut', 0, a, None, None)):
        for ch in 'a', 'c', 'x', 'none':
            for use in 'old', 'x', 'none':
                P = Prog(); W = World('', 'u', 'l'); W.P = P; n = lambda a, i: ('set', V(a) if t == U8 else idx(V(a), 0), num(i)); tell = lambda v: [obs(get(('*', V(v)) if R[0] == 'ref' else idx(V(v), 0)))]
                b = [y for i, a in enumerate('ac') for y in ([('let', a, U8, num(i))] if t == U8 else [('var', a, t), n(a, i)])] + [('let', 'x', R, mk(V('a'))), ('let', 'old', R, ('replace', V('x'), mk(V('c'))))]
                b += [n(ch, 9)] if ch in 'ac' else [('set', V('x'), mk(V('a')))] if ch == 'x' else []
                P.fn('main', [], None, b + (tell(use) if use != 'none' else [])); prune(P); yield f'taken-{R[0]}{R[1]}/{ch}/{use}', P
def in_a_list():
    """Somebody looks by way of a reference in a list, and how many it has changes."""
    for R, mk, at in (('ref', 1, U8), lambda a: ('addr', 1, V(a)), lambda p: ('*', p)), (('ref', 0, U8), lambda a: ('addr', 0, V(a)), lambda p: ('*', p)):
        for lent in range(R[1] + 1):
            for ch in 'clear', 'pop', 'push', 'set', 'none':
                for use in 'look', 'none':
                    P = Prog(); L = ('list', 3, R); l = V('l')
                    b = [('let', a, U8, num(i)) for i, a in enumerate('abc')] + [('var', 'l', L), ('do', ('push', l, mk('a'))), ('do', ('push', l, mk('b'))), ('let', 'y', ('ref', lent, U8), ('addr', lent, at(idx(l, 0))))]
                    b += {'clear': [('clear', l)], 'pop': [('let', 'v', ('opt', R), ('pop', l))], 'push': [('do', ('push', l, mk('c')))], 'set': [('set', idx(l, 0), mk('c'))], 'none': []}[ch]
                    P.fn('main', [], None, b + ([obs(get(('*', V('y'))))] if use == 'look' else [])); prune(P); yield f'inlist-{R[1]}{lent}/{ch}/{use}', P
def first_what():
    """The value is worked out before the place, the arguments from the left to the right."""
    for place in 'var', 'call', 'index':
        for val in 'num', 'chg', 'look':
            for how in 'set', 'replace', 'put':
                P = Prog(); R, M = ('ref', 0, U8), ('ref', 1, U8); x = V('x')
                P.fn('idm', [('a', M)], M, [('ret', get(V('a')))]); P.fn('chg', [('a', M)], U8, [('set', ('*', V('a')), num(1)), ('ret', num(0))]); P.fn('see', [('a', R)], U8, [('ret', get(('*', V('a'))))]); P.fn('put', [('a', M), ('b', U8)], None, [('set', ('*', V('a')), get(V('b')))])
                p = {'var': x, 'call': ('*', ('made', M, ('call', 'idm', [('addr', 1, x)]))), 'index': ('i', V('t'), get(x))}[place]; v = {'num': num(7), 'chg': ('call', 'chg', [('addr', 1, x)]), 'look': ('call', 'see', [('addr', 0, x)])}[val]
                b = [('let', 'x', U8, num(1)), ('var', 't', ('arr', 2, U8)), ('set', idx(V('t'), 0), num(20)), ('set', idx(V('t'), 1), num(30))]
                b += {'set': [('set', p, v)], 'replace': [('let', 'o', U8, ('replace', p, v)), obs(get(V('o')))], 'put': [('do', ('call', 'put', [('addr', 1, p), v]))]}[how]
                P.fn('main', [], None, b + [obs(get(x)), obs(get(idx(V('t'), 0))), obs(get(idx(V('t'), 1)))]); prune(P); yield f'order-{place}/{val}/{how}', P
def owner_ends():
    """Somebody looks by way of what an owner looks at, and the owner ends first: who cleans it up may change that."""
    for kind in 'own', 'plain':
        for F, put, at in (('ref', 1, U8), lambda a: ('addr', 1, a), lambda f: ('*', f)), (('slice', 1, U8), lambda a: ('cut', 1, a, None, None), lambda f: idx(f, 0)):
            for lent in (0, 1):
                for end in 'block', 'if', 'loop', 'over', 'call', 'ret', 'apart':
                    for use in 'after', 'none':
                        P = Prog(); P.globs.append(('yes', BOOL)); W = World('', 'u', 'l'); W.P = P; O = P.struct('O', [('f', F), ('g', U8)], drop='done' if kind == 'own' else None); f = ('f', V('o'), 'f'); Y = ('ref', lent, U8)
                        P.fn('done', [('o', O)], None, [('set', at(f), num(77)), ('take', O, [None, 'g'], get(V('o'))), obs(get(V('g')))])
                        src = [('let', 'a', U8, num(1))] if F[0] == 'ref' else [('var', 'a', ('arr', 2, U8)), ('set', idx(V('a'), 0), num(1))]; other = [('let', 'c', U8, num(4))]; o = ('let', 'o', O, ('make', O, None, [put(V('a')), num(5)])); take = ('addr', lent, at(f)); tell = [obs(get(('*', V('k'))))] if use == 'after' else []
                        if end == 'ret':
                            P.fn('test', [('x', O)], Y, [('ret', ('addr', lent, at(('f', V('x'), 'f'))))], [0]); b = src + [('let', 'k', Y, ('call', 'test', [o[3]]))] + tell
                        else:
                            b = src + other + [('let', 'k', Y, ('addr', lent, V('c')))]; i = [o, ('set', V('k'), take)]
                            b += {'block': [('block', i)], 'if': [('if', get(('g', 'yes')), i, [])], 'loop': [('for', 'i', num(0), num(2), i)], 'over': ([('var', 'n', ('arr', 2, U8))] if F[0] == 'slice' else [('let', 'n', U8, num(6))]) + i + [('set', V('o'), ('make', O, None, [put(V('n')), num(8)]))],
                                'call': i + [('do', ('call', 'done', [get(V('o'))]))], 'apart': i + [('take', O, [None, 'g'], get(V('o')))]}[end] + tell
                        P.fn('main', [], None, b); prune(P); yield f'ends-{kind}{F[0]}{lent}/{end}/{use}', P
def new_node():
    """What a new node gets has to stay: a view that came as an argument, of a variable of the function, of a global variable, of a parameter."""
    for leaf, R in ('u', ('ref', 0, U8)), ('s', TEXT):
        for src in 'arg', 'own', 'glob', 'param', 'node':
            for shape in 'plain', 'struct', 'opt', 'enum':
                for then in 'look', 'none':
                    W = World('', 'u', 'l'); P = Prog(); P.globs = [('yes', BOOL)]; W.P = P; T = U8 if leaf == 'u' else ('arr', 2, U8); P.globs.append(('Ga', T))
                    F = {'plain': R, 'struct': P.struct('S', [('f', R)]), 'opt': ('opt', R), 'enum': R}[shape]; view = lambda p: ('addr', 0, p) if leaf == 'u' else ('cut', 0, p, None, None)
                    N = P.struct('N', [('f', F), ('g', U8)], node=True) if shape != 'enum' else P.enum('N', [('Nu', [U8]), ('In', [F])], node=True); M = P.struct('M', [('f', T), ('g', U8)], node=True)
                    mk = lambda e: ('new', 'N', 'In' if shape == 'enum' else None, [('make', F, None, [e]) if shape == 'struct' else ('make', F, 'Some', [e]) if shape == 'opt' else e] + ([num(4)] if shape != 'enum' else []))
                    def var(n): return [('let', n, U8, num(7))] if leaf == 'u' else [('var', n, T), ('set', idx(V(n), 0), num(7)), ('set', idx(V(n), 1), num(8))]
                    e = {'arg': get(V('s')), 'own': view(V('q')), 'glob': view(('g', 'Ga')), 'param': view(('*', V('p'))), 'node': view(('f', V('m'), 'f'))}[src]
                    b = (var('q') if src == 'own' else []) + ([*var('q'), ('let', 'm', M, ('new', 'M', None, [get(V('q')), num(1)]))] if src == 'node' else []) + [('let', 'n', N, mk(e))] + (W.look(V('n'), N) or [] if then == 'look' else [])
                    P.fn('test', [('s', R), ('p', ('ref', 0, T))], None, b); P.fn('main', [], None, var('a') + [('do', ('call', 'test', [view(V('a')), ('addr', 0, V('a'))]))]); prune(P); yield f'new-{leaf}/{src}/{shape}/{then}', P
def behind_read():
    """Who is called gets a `&mut` of a reference to read, or a closure uses variables that it only reads: nothing can be put where such a reference leads."""
    for kind in 'own', 'st', 'list', 'opt':
        for call in 'mut', 'read', 'clo', 'two':
            for then in 'end', 'look', 'src', 'ret':
                P = Prog(); P.globs.append(('yes', BOOL)); W = World('', 'u', 'l'); W.P = P; b = V('b'); r = V('r'); F = ('ref', 0, U8)
                T = P.struct('O', [('f', F), ('g', U8)], drop='done' if kind == 'own' else None) if kind in ('own', 'st') else ('list', 2, F) if kind == 'list' else ('opt', F); R = ('ref', 0, T)
                if kind == 'own': P.fn('done', [('o', T)], None, [obs(get(('*', ('f', V('o'), 'f')))), ('take', T, [None, 'g'], get(V('o'))), obs(get(V('g')))])
                mk = [('let', 'b', T, ('make', T, None, [('addr', 0, V('s')), num(4)]))] if kind in ('own', 'st') else [('var', 'b', T), ('do', ('push', b, ('addr', 0, V('s'))))] if kind == 'list' else [('let', 'b', T, ('make', T, 'Some', [('addr', 0, V('s'))]))]
                P.fn('g', [('a', ('ref', 1, R))], None, []); P.fn('h', [('a', ('ref', 0, R))], None, []); P.fn('run', [('f', ('fn', 1, (), None))], None, [('do', ('via', V('f'), []))]); P.fn('k', [('a', ('ref', 1, R)), ('c', F)], None, [])
                see = W.look(('*', r), T) or [obs(num(1))]
                act = {'mut': [('do', ('call', 'g', [('addr', 1, r)]))], 'read': [('do', ('call', 'h', [('addr', 0, r)]))], 'clo': [('do', ('call', 'run', [('clo', [], None, see + W.look(('*', V('q')), R) if W.look(('*', V('q')), R) else see)]))], 'two': [('do', ('call', 'k', [('addr', 1, r), ('addr', 0, V('t'))]))]}[call]
                use = {'end': [], 'look': see, 'src': [('set', V('s'), num(6))], 'ret': [('if', get(('g', 'yes')), [('ret', None)], [])] + see}[then]
                P.fn('main', [], None, [('let', 's', U8, num(2)), ('let', 't', U8, num(3))] + mk + [('let', 'r', R, ('addr', 0, b)), ('let', 'q', ('ref', 0, R), ('addr', 0, r))] * 1 + act + use); prune(P); yield f'read-{kind}/{call}/{then}', P
def set_again():
    """A variable that has an owner in it gets another value: what was there is cleaned up then, and what is there now at the end."""
    for kind in 'own', 'st', 'stst', 'pair', 'ownst', 'opt', 'enum', 'arr':
        for src in 'new', 'var', 'call', 'param':
            for flow in 'line', 'if', 'loop', 'twice', 'taken', 'param', 'early':
                for use in 'none', 'before', 'after':
                    P = Prog(); P.globs.append(('yes', BOOL)); W = World('', 'u', 'l'); W.P = P; x = V('x'); O = P.struct('O', [('g', U8)], drop='done')
                    P.fn('done', [('o', O)], None, [('take', O, ['g'], get(V('o'))), obs(get(V('g')))])
                    S = P.struct('S', [('f', O), ('g', U8)]) if kind in ('st', 'stst', 'ownst') else None; o = lambda n: ('make', O, None, [num(n)]); st = lambda n: ('make', S, None, [o(n), num(n + 1)])
                    if kind == 'own': T, mk, see = O, o, obs(get(('f', x, 'g')))
                    elif kind == 'st': T, mk, see = S, st, obs(get(('f', x, 'g')))
                    elif kind == 'stst': T = P.struct('T', [('f', S), ('g', U8)]); mk = lambda n: ('make', T, None, [st(n), num(n + 2)]); see = obs(get(('f', ('f', x, 'f'), 'g')))
                    elif kind == 'pair': T = P.struct('T', [('f', O), ('g', O)]); mk = lambda n: ('make', T, None, [o(n), o(n + 1)]); see = obs(get(('f', ('f', x, 'g'), 'g')))
                    elif kind == 'ownst': T = P.struct('T', [('f', S), ('g', U8)], drop='done2'); mk = lambda n: ('make', T, None, [st(n), num(n + 2)]); see = obs(get(('f', ('f', x, 'f'), 'g'))); P.fn('done2', [('o', T)], None, [('take', T, ['s', 'g'], get(V('o'))), obs(get(V('g')))])
                    elif kind == 'opt': T = ('opt', O); mk = lambda n: ('make', T, 'Some', [o(n)]); see = None
                    elif kind == 'enum': T = P.enum('E', [('A', [O]), ('B', [])]); mk = lambda n: ('make', T, 'A', [o(n)]); see = None
                    else: T = ('arr', 2, O); mk = None; see = obs(get(('f', idx(x, 0), 'g')))
                    if see is None and use != 'none' or kind == 'arr' and (src != 'new' or flow in ('taken', 'param')): continue
                    if src == 'param' and flow in ('loop', 'twice', 'param'): continue
                    k = [10]
                    def value():
                        k[0] += 10; n = k[0]
                        if src == 'new': return [], mk and mk(n)
                        if src == 'var': return [('let', f'z{n}', T, mk(n))], get(V(f'z{n}'))
                        if src == 'call': return [], ('call', 'again', [num(n)])
                        return [], get(V('p'))
                    if src == 'call': P.fn('again', [('n', U8)], T, [('ret', mk(7))])
                    def put(): l, e = value(); return l + [('set', x if kind != 'arr' else idx(x, 0), e if kind != 'arr' else o(k[0]))]
                    first = [('let', 'x', T, mk(1))] if kind != 'arr' else [('var', 'x', T), ('set', idx(x, 0), o(1)), ('set', idx(x, 1), o(2))]; say = [see] if see else []
                    b = {'line': put, 'if': lambda: [('if', get(('g', 'yes')), put(), [])], 'loop': lambda: [('for', 'i', num(0), num(2), put())], 'twice': lambda: put() + put(), 'param': put,
                         'taken': lambda: [('let', 'w', T, get(x))] + put(), 'early': lambda: put() + [('if', get(('g', 'yes')), [('ret', None)], [])]}[flow]()
                    b = (say if use == 'before' else []) + b + (say if use == 'after' else [])
                    if flow == 'param' or src == 'param':
                        ps = ([('x', T)] if flow == 'param' else []) + ([('p', T)] if src == 'param' else []); P.fn('test', ps, None, (first if flow != 'param' else []) + b); P.fn('main', [], None, [('do', ('call', 'test', [mk(3 + 5 * i) for i in range(len(ps))]))])
                    else: P.fn('main', [], None, first + b)
                    prune(P); yield f'again-{kind}/{src}/{flow}/{use}', P
ALL = (set_again, behind_read, new_node, in_a_list, first_what, owner_ends, other_ref, pair_of_views, owners, stored, two_steps, deep_result)
def every():
    for f in ALL: yield from f()
