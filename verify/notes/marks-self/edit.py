import re,sys
which=set(sys.argv[1].split(','))
def ed(p,*rs):
    s=open(p).read()
    for a,b in rs:
        assert s.count(a)>=1,(p,a)
        s=s.replace(a,b,1)
    open(p,'w').write(s)
FUN=("// Behind its name. The body is what this gives.\n","// Nobody asks for it any more: what it is made of may go.\npub fn over() {\n    vars = None\n    params = None\n    span = None\n    marks = None\n    life = lives.room(0)\n}\n// Behind its name. The body is what this gives.\n")
if 'fun' in which:
    ed('common/src/fun.ku',FUN)
    ed('list/src/syms.ku',("                fun.function()\n","                fun.function()\n                fun.over()\n"))
    ed('pack/src/code.ku',("                fun.function()\n","                fun.function()\n                fun.over()\n"))
if 'opt' in which:
    ed('opt/src/main.ku',("                lines += u32(fun.extra)\n","                lines += u32(fun.extra)\n                fun.over()\n"),
       ("            store.function(fun.ret, fun.vars, fun.params, b)\n","            store.function(fun.ret, fun.vars, fun.params, b)\n            fun.over()\n            inline.over()\n            loops.over()\n"))
    ed('opt/src/inline.ku',("\nfn fits(e: Shared<tree.Ex>) -> bool {","pub fn over() {\n    out = opt.Lst(None, None)\n    res = None\n    res2 = None\n}\n\nfn fits(e: Shared<tree.Ex>) -> bool {"))
    ed('opt/src/loops.ku',("\npub fn better(","pub fn over() {\n    list = None\n    top = None\n    found = None\n    base = None\n    pointer = None\n    index = None\n    kept = None\n}\n\npub fn better("))
if 'gen' in which:
    ed('gen/src/main.ku',("                gen.function(sym, body)\n","                gen.function(sym, body)\n                fun.over()\n"))
    ed('gen/src/gen.ku',("pub fn function(sym: u16,","fn over() {\n    held = None\n    written = None\n    out.leave = None\n    out.on_break = None\n    out.on_continue = None\n}\npub fn function(sym: u16,"))
if 'gen2' in which:
    ed('gen2/src/main.ku',("fun.ret & 32 != 0) << 1 }\n","fun.ret & 32 != 0) << 1 }\n                fun.over()\n                place.over()\n                gen.over()\n"))
    ed('gen2/src/place.ku',("pub fn function(sym: u16,","pub fn over() {\n    body = None\n    best_u = None\n    best_y = None\n    fixed = None\n    out = None\n    peep.over()\n    for v in &mut c { v.* = None }\n}\npub fn function(sym: u16,"))
    ed('gen2/src/gen.ku',("// The code for the variables' registers as they are now, from `head` on.\n","pub fn over() {\n    known.none(&mut f)\n    known.none(&mut known.there)\n    target = None\n    begin = None\n    loops = Out(None, None)\n    tables = None\n}\n// The code for the variables' registers as they are now, from `head` on.\n"))
    ed('gen2/src/known.ku',("// What one label has in `s`","pub fn none(f: &mut Facts) {\n    for i in 0..MANY {\n        f.d[i] = None\n        f.b[i] = None\n        f.x[i] = None\n    }\n    f.z = None\n}\n// What one label has in `s`"))
    ed('gen2/src/peep.ku',("struct Placed {","pub fn over() {\n    above = None\n    below = None\n    placed = None\n    begin = None\n}\nstruct Placed {"))
if 'best' in which:
    ed('gen2/src/gen.ku',("                snap(e)\n                arena.stay(m)\n            }\n","                snap(e)\n                arena.stay(m)\n                back(s)\n                continue\n            }\n"))
if 'decl' in which:
    ed('decl/src/heads.ku',("                let nodes = mem.mark()\n                let was = lex.here()\n","                let nodes = mem.mark()\n                let mine = fr.fun\n                let was = lex.here()\n"),
      ("                    s.ty = if sy.k(e.ty) == sy.INT { sy.sure(e.ty) } else { make.typed(e) }\n                }\n","                    s.ty = if sy.k(e.ty) == sy.INT { sy.sure(e.ty) } else { make.typed(e) }\n                }\n                fr.fun = mine\n"),
      ("            let nodes = mem.mark()\n            let n = make.exact(t)\n            lex.over()\n","            let nodes = mem.mark()\n            let mine = fr.fun\n            let n = make.exact(t)\n            fr.fun = mine\n            lex.over()\n"))
    ed('decl/src/value.ku',("        let nodes = mem.mark()\n        data(sy.to(t))\n","        let nodes = mem.mark()\n        let mine = fr.fun\n        data(sy.to(t))\n        fr.fun = mine\n"))
if 'cases' in which:
    ed('parse/src/stmt.ku',("                let nodes = mem.mark()\n                let v = take.found","                let v = take.found"),("                    if let Some(l) = first.last { l.next = None }\n                    arena.back(nodes)\n                } else { arena.stay(nodes) }\n","                    if let Some(l) = first.last { l.next = None }\n                }\n"))
if 'way' in which or 'waymark' in which:
    ed('lower/src/check.ku',("            let v = there_is(j)\n","            let v = there_is(j)\n")) if False else None
if 'glob' in which:   # lower: what stays in globals
    ed('lower/src/bounds.ku',("    block(body)\n}\nfn gets(","    block(body)\n    facts = room.facts(0)\n    only = None\n}\nfn gets("))
    ed('lower/src/check.ku',("    return !quiet\n}\n","    failed = None\n    fails = None\n    exits = None\n    back = None\n    starts = None\n    calls = None\n    return !quiet\n}\n"))
    ed('lower/src/fr.ku',("\npub fn un(op: u8, ty: u8,","pub fn over() {\n    all = None\n    newest = None\n    result = None\n}\n\npub fn un(op: u8, ty: u8,"))
    ed('lower/src/moves.ku',("// All of a function: itself, then its closures.","pub fn forget() {\n    here = None\n    funs = None\n    last_point = None\n    turns = None\n    variant = None\n    pointer = None\n    flags = None\n    for q in &mut queue { q.* = None }\n}\n// All of a function: itself, then its closures."))
    ed('lower/src/sy.ku',("// Types whose values have an owner,","pub fn over() { for s in &mut shape { s.* = None } }\n// Types whose values have an owner,"))
    ed('lower/src/reach.ku',("    for i in 0..ends.len { f.spans[i] = ends[i] }\n    stops = None\n","    for i in 0..ends.len { f.spans[i] = ends[i] }\n    stops = None\n"))
    s=open('lower/src/main.ku').read()
    i=s.index("// One of the file: a function, a variable, a text.\nfn record()")
    r=s[i:]
    r=r.replace("fn record() -> bool {\n    let k = load.byte()\n    if k == 0 { return false }\n    let nodes = mem.mark()\n","fn record() -> bool {\n    let k = load.byte()\n    if k == 0 { return false }\n    let nodes = mem.mark()\n    one(k)\n    fr.over()\n    moves.forget()\n    sy.over()\n    table = room.vars(0)\n    return true\n}\nfn one(k: u8) {\n",1)
    r=r.replace('        say.where = ""\n        return true\n','        say.where = ""\n        return\n').replace('        save.wanted(false)\n        return true\n','        save.wanted(false)\n        return\n').replace('    say.where = ""\n    return true\n}','    say.where = ""\n}')
    open('lower/src/main.ku','w').write(s[:i]+r)
if 'marks' in which:  # lower/check without marks inside of a function
    s=open('lower/src/check.ku').read()
    for f in ['fn turns(zero: bool, closure: bool) {\n','fn arms(k: u8) {\n','fn maybe() {\n']:
        assert f+"    let nodes = mem.mark()\n" in s; s=s.replace(f+"    let nodes = mem.mark()\n",f)
    open('lower/src/check.ku','w').write(s)
if 'ends' in which:
    ed('common/src/mem.ku',("    fits(k)\n    pool.high -= k\n    return pool.high as *u8\n","    fits(k)\n    return arena.take(&mut pool, k)\n"),("    let p = pool.low as *u8\n    pool.low += k\n    if n != 0 {","    let p = arena.keep(&mut pool, k)\n    if n != 0 {"))

if 'eager' in which:
    ed('common/src/tree.ku',("pub fn var_(w: u8, flags: u8, size: u16) -> Shared<Var> { return new Var(w, None, None, flags, 0, size, 0, 0, 0, 0, 0, nothing) }","// Its Local is made with it: later no old variable gets a new node.\npub fn var_(w: u8, flags: u8, size: u16) -> Shared<Var> {\n    let v = new Var(w, None, None, flags, 0, size, 0, 0, 0, 0, 0, nothing)\n    v.node = Some(new Local(w, v))\n    return v\n}"),
       ("    let n = new Local(v.w, v)\n    v.node = Some(n)\n    return n\n","    return new Local(v.w, v)\n"))
    ed('gen2/src/place.ku',("    // What is made from here on goes again after each build, but not what stands for a variable.\n    for v in tree.vars(fun.vars) { tree.use_of(v) }\n","    // What is made from here on goes again after each build.\n"))
    ed('gen2/src/gen.ku',("        tree.use_of(t)\n        temps = Some(t)\n","        temps = Some(t)\n"))
if 'head' in which:
    ed('gen2/src/ins.ku',("pub fn starts(i: Shared<Ins>)","// One like it, from which a list of its own goes on.\npub fn like(to: Shared<Ins>, i: Shared<Ins>) {\n    to.op = i.op\n    to.mode = i.mode\n    to.r = i.r\n    to.push = i.push\n    to.w = i.w\n}\npub fn starts(i: Shared<Ins>)"))
    ed('gen2/src/gen.ku',("        let m = mem.mark()\n        if try_(site, k, o, a, b) {\n            let c = cost_since(s.last)\n","        let m = mem.mark()\n        // It has a list of its own until it is the best: nothing old leads to it.\n        let h = one(7)\n        h.next = None\n        ins.like(h, s.last)\n        ins.ends(h)\n        if try_(site, k, o, a, b) {\n            let c = cost_since(h)\n"),
       ("                first = s.last.next\n                snap(e)\n","                first = h.next\n                snap(e)\n                if first == None { e.last = s.last }\n"))
if 'vars' in which:
    ed('gen2/src/gen.ku',("    ahead: Option<Shared<tree.Ex>>\n    comes: Option<Shared<tree.Ex>>","    ahead: Option<Shared<tree.Var>>\n    comes: Option<Shared<tree.Var>>"),
      ("            ev(v)\n            snap(at)\n","            ev(tree.use_of(v))\n            snap(at)\n"),
      ("        if let Some(v) = t.ahead { compare(tree.NE, v, piece.int(v.w, 0)) }","        if let Some(v) = t.ahead { compare(tree.NE, tree.use_of(v), piece.int(v.w, 0)) }"),
      ("        var v: Option<Shared<tree.Ex>> = None\n        if pass == 0 && live","        var v: Option<Shared<tree.Var>> = None\n        if pass == 0 && live"),
      ("        if let Some(x) = v && !told(x) { t.ahead = v }","        if let Some(x) = v && !told(tree.use_of(x)) { t.ahead = v }"),
      ("fn counter(e: Shared<tree.Ex>) -> Option<Shared<tree.Ex>> {","fn counter(e: Shared<tree.Ex>) -> Option<Shared<tree.Var>> {"),
      ("if op == tree.NE && let Local(_) = a && let Int(c) = b && c == 0 && told(a) { return Some(a) }","if op == tree.NE && let Local(v) = a && let Int(c) = b && c == 0 && told(a) { return Some(v) }"),
      ("fn early(top: Shared<ins.Ins>) -> Option<Shared<tree.Ex>> {","fn early(top: Shared<ins.Ins>) -> Option<Shared<tree.Var>> {"),
      ("            let e = tree.use_of(ins.variable(i))\n            if e.w == 2 && in_(o.d[..usize(o.nd)], e) || e.w == 1 && in_(o.b[..usize(o.nb)], e) { return Some(e) }","            let v = ins.variable(i)\n            let e = tree.use_of(v)\n            if e.w == 2 && in_(o.d[..usize(o.nd)], e) || e.w == 1 && in_(o.b[..usize(o.nb)], e) { return Some(v) }"))

if 'ends2' in which:   # what the arena asks need not be asked again
    ed('common/src/mem.ku',
      ("pub fn room() { fits(0) }\n// k bytes more, and still room for the stack and the code at hand. After this nobody has to ask the\n// arena again.\nfn fits(k: usize) {\n","// Whether there still is room for the stack and the code at hand.\npub fn room() {\n"),
      ("    let free = pool.high - pool.low\n    if k > free { less(0) }\n    let r = free - k - n\n","    let r = pool.high - pool.low - n\n"),
      ("    fits(k)\n    let p = pool.low as *u8\n    pool.low += k\n","    let p = arena.keep(&mut pool, k)\n    room()\n"),
      ("    fits(k)\n    pool.high -= k\n    return pool.high as *u8\n","    let p = arena.take(&mut pool, k)\n    room()\n    return p\n"))

if 'ownm' in which:   # the marks of mem are of its own: only where the end was
    ed('common/src/mem.ku',
      ("pub fn mark() -> arena.Mark { return unsafe { arena.mark(&mut pool) } }\n","""pub own struct Mark { was: usize } drop back from unsafe take
pub fn mark() -> Mark { return Mark(pool.high) }
pub fn back(m: Mark) {
    let Mark(h) = m
    pool.high = h
}
pub fn stay(m: Mark) { let Mark(_) = m }
"""),
      ("pub own struct Kept { of: arena.Kept } drop forget from unsafe keep\npub fn kept() -> Kept { return unsafe { Kept(arena.kept(&mut pool)) } }","pub own struct Kept { was: usize } drop forget from unsafe keep\npub fn kept() -> Kept { return Kept(pool.low) }"),
      ("    let Kept(a) = k\n    let was = pool.low\n    arena.forget(a)\n    down(was - pool.low)\n","    let Kept(l) = k\n    let was = pool.low\n    pool.low = l\n    down(was - l)\n"),
      ("    arena.back(m)\n","    back(m)\n"))
    import glob
    for f in glob.glob('*/src/*.ku'):
        if f.endswith('common/src/mem.ku'): continue
        s=open(f).read(); t=re.sub(r'\barena\.(back|stay|Mark)\b',r'mem.\1',s)
        if t!=s:
            if not re.search(r'\barena\.',t): t=re.sub(r'(?m)^use arena\n','',t)
            open(f,'w').write(t); print(f)

if 'nums' in which:   # lower/bounds: what is known is of numbers, not of nodes: no state leads to a variable
    f='lower/src/bounds.ku'; s=open(f).read(); T='Option<Shared<fr.Var>>'
    def r(a,b,n=1):
        global s
        assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
    s=s.replace('fn forget(v: '+T,'fn forget(v: u16').replace('a: %s, b: %s'%(T,T),'a: u16, b: u16').replace('v: '+T,'v: u16')
    r('direct(None, v)','direct(0, v)'); r('direct(v, None)','direct(v, 0)')
    r('add(None, f.b,','add(0, f.b,'); r('add(f.a, None,','add(f.a, 0,')
    s=s.replace('r.v = None','r.v = 0').replace('r.v = Some(v)','r.v = nr(v)').replace('x.v = None','x.v = 0')
    r('direct(None, Some(v))','direct(0, r.v)'); r('direct(Some(v), None)','direct(r.v, 0)')
    s=re.sub(r'\b([xyntf])\.(v|b|a) (!=|==) None',r'\1.\2 \3 0',s)
    s=s.replace(', None, sum(',', 0, sum(').replace('add(None, ','add(0, ').replace(', None, 0 - ',', 0, 0 - ')
    r('Value(0, 0, None, 0)','Value(0, 0, 0, 0)')
    r('&& let Some(b) = f.b { if ty == sy.U16 || b.ty == ty { return true } }','&& f.b != 0 && (ty == sy.U16 || var_(f.b).ty == ty) { return true }')
    r('drops(Some(w), side)','drops(nr(w), side)')
    r('let v = Some(w)','let v = nr(w)'); r('var above: '+T+' = None','var above: u16 = 0'); r('above != None','above != 0')
    s=s.replace('add(0, Some(v),','add(0, nr(v),').replace('add(Some(v), 0,','add(nr(v), 0,')
    r('fn mine(v:','''// A variable as a number, 0 when there is none: what is known keeps no variable from going.
fn nr(v: Shared<fr.Var>) -> u16 { return unsafe { ((&v) as *u16).* } }
fn var_(k: u16) -> Shared<fr.Var> { return unsafe { ((&k) as *Shared<fr.Var>).* } }
fn mine(v:''')
    open(f,'w').write(s)
    ed('lower/src/room.ku',('pub struct Fact { a: %s, b: %s, d: i16 }'%(T,T),'pub struct Fact { a: u16, b: u16, d: i16 }'))
if 'nomarks' in which:
    ed('common/src/fun.ku',("    if !quiet { marks = None }\n","    marks = None\n"))
