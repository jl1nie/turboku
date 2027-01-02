"""The short ways to write something. Each class writes the same example in another way; what it means is known from the basic way,
so the rules, the machine and the compiler have to say the same as before. LANGUAGE.md has them in 5 to 7, 9 and 18."""
import lang
from lang import *
class Form:
    def __init__(s): s.n = 0          # how often it was used
    def hit(s, t): s.n += 1; return t
    def stmt(s, x): return None
    def val(s, e): return None
    def last(s, l): return None       # the body of a function without a result
    def stars(s): return False
def pat(x): return x[2] + ('(' + ', '.join({'': '', 'ref': 'ref ', 'mut': 'ref mut '}[h] + n if n else '_' for n, h in x[3]) + ')' if x[3] else '')
def leaves(l): return any(x[0] in ('ret', 'break', 'continue', 'panic') for x in l)
class Match(Form):
    """`match` for `if let`."""
    def stmt(s, x):
        if x[0] == 'iflet': return s.hit(f'match {place(x[1])} {{\n {indent(pat(x))} => {blk(x[4])}\n _ => {blk(x[5])}\n}}')
class Turned(Form):
    """`match` with `_` first."""
    def stmt(s, x):
        if x[0] == 'iflet': return s.hit(f'match {place(x[1])} {{\n _ => {blk(x[5])}\n {pat(x)} => {blk(x[4])}\n}}')
class LetElse(Form):
    """`let .. else` at the end of a function."""
    def last(s, l):
        if l and l[-1][0] == 'iflet' and not leaves(l[-1][5][-1:]):
            x = l[-1]; return s.hit(body(l[:-1], 1) + f' let {pat(x)} = {place(x[1])} else {blk(x[5] + [("ret", None)])}\n' + (FORMS_LAST(s, x[4])))
def FORMS_LAST(s, l): t = s.last(l); return t if t is not None else body(l, 1)
class And(Form):
    """Conditions and patterns joined with `&&`."""
    def cond(s, x): return val(x[1]) if x[0] == 'if' else f'let {pat(x)} = {place(x[1])}'
    def stmt(s, x):
        cs = []; y = x
        while y[0] in ('if', 'iflet'):
            a, b = (y[2], y[3]) if y[0] == 'if' else (y[4], y[5])
            if b and not (len(cs) == 0 and False): break
            cs.append(s.cond(y))
            if len(a) == 1 and a[0][0] in ('if', 'iflet') and not (a[0][3] if a[0][0] == 'if' else a[0][5]): y = a[0]; continue
            return s.hit(f'if {" && ".join(cs)} {blk(a)}') if len(cs) > 1 else None
class IfValue(Form):
    """`if` as a value."""
    def stmt(s, x):
        if x[0] == 'if' and len(x[2]) == len(x[3]) == 1:
            a, b = x[2][0], x[3][0]
            if a[0] == b[0] == 'set' and a[1] == b[1]: return s.hit(f'{place(a[1])} = if {val(x[1])} {{ {val(a[2])} }} else {{ {val(b[2])} }}')
            if a[0] == b[0] == 'do' and a[1][:2] == b[1][:2] == ('call', 'obs'): return s.hit(f'obs(if {val(x[1])} {{ {val(a[1][2][0])} }} else {{ {val(b[1][2][0])} }})')
class Update(Form):
    """`+=`."""
    def stmt(s, x):
        if x[0] == 'set' and x[2][0] == 'bin' and x[2][1] in '+-*' and x[2][2] == ('get', x[1]): return s.hit(f'{place(x[1])} {x[2][1]}= {val(x[2][3])}')
class Chain(Form):
    """A chain in front of `for`."""
    what = '.filter(|q| true)'
    def stmt(s, x):
        if x[0] == 'each' and not ends_turn(x[4]):
            return s.hit(f'for {x[2]} in {"(" * (x[1] != "")}{ {"": "", "ref": "&", "mut": "&mut "}[x[1]]}{place(x[3])}{")" * (x[1] != "")}{s.what} {blk(x[4])}')
class Map(Chain):
    what = '.map(|q| q)'
class Count(Chain):
    what = '.enumerate()'
    def stmt(s, x):
        t = Chain.stmt(s, x); return t and t.replace(f'for {x[2]} in', f'for (n_, {x[2]}) in', 1)
def ends_turn(l): return any(x[0] in ('break', 'continue') for x in l)
class Whole(Form):
    """`&a` where a slice is wanted, for `a[..]`."""
    def val(s, e):
        if e[0] == 'cut' and not e[3] and not e[4] and e[2][0] in 'vgf': return s.hit('&' + 'mut ' * e[1] + place(e[2])) if s.ok(e) else None
    def ok(s, e): return e in s.fit
    def __init__(s, P): Form.__init__(s); s.fit = [x for x in walk([f['body'] for f in P.fns.values()]) if x and x[0] == 'cut' and len(x) == 5 and not x[3] and not x[4] and s.arr(P, x[2])]
    def arr(s, P, p):
        t = {n: t for n, t in P.globs}.get(p[1]) if p[0] == 'g' else next((x[2] for x in walk([f['body'] for f in P.fns.values()]) if x and x[0] in ('let', 'var') and x[1] == p[1]), None) if p[0] == 'v' else None
        return t and t[0] in ('arr', 'list')
class NoType(Form):
    """Without the type of a variable, where its value says it."""
    def stmt(s, x):
        if x[0] == 'let' and x[3][0] in ('call', 'addr', 'make', 'new', 'replace', 'pop') and not (x[3][0] in ('make',) and x[2][0] == 'opt') and not (x[3][0] == 'call' and False): return s.hit(f'var {x[1]} = {val(x[3])}')
class Block(Form):
    """The value of a block, and of a loop."""
    def stmt(s, x):
        if x[0] == 'let' and x[3][0] not in ('clo',): s.n += 1; return f'var {x[1]}: {tname(x[2])} = ' + (f'{{\n {val(x[3])}\n}}' if s.n % 2 else f'loop {{ break {val(x[3])} }}')
class Same(Form):
    """Both ways of an `if` give the same value."""
    def stmt(s, x):
        if x[0] == 'let' and x[3][0] not in ('clo', 'new') and x[1] == 'y': return s.hit(f'var {x[1]}: {tname(x[2])} = if yes {{ {val(x[3])} }} else {{ {val(x[3])} }}')
class Stars(Form):
    """`p.*.f` for `p.f`."""
    def stars(s): s.n += 1; return True
class Turn(Form):
    """`while` for `for`, and `loop` for `while`."""
    def stmt(s, x):
        if x[0] == 'for' and not any(y and y[0] == 'continue' for y in walk(x[4])): return s.hit(f'var {x[1]}_: u8 = {val(x[2])}\nwhile {x[1]}_ < {val(x[3])} {{\n {x[1]}_ += 1\n{body(x[4], 1)}}}')
        if x[0] == 'while': return s.hit(f'loop {{\n if !({val(x[1])}) {{ break }}\n{body(x[2], 1)}}}')
def indent(t): return t
ALL = {f.__name__: f for f in (Match, Turned, LetElse, And, IfValue, Update, Chain, Map, Count, Whole, NoType, Block, Same, Stars, Turn)}
def ways(P, which=None):
    """(name, text) for each short form that the example has a place for."""
    for n, F in ALL.items():
        if which and n not in which or F is Same and all(g[0] != 'yes' for g in P.globs): continue
        f = F(P) if F is Whole else F(); lang.FORM = f
        try: t = text(P)
        finally: lang.FORM = None
        if f.n: yield n, t
