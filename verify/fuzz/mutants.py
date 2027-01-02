"""mutants.py NAME..: how well these examples notice a mistake. The judge is broken in one place at a time (Why.lean, the copy that
tells why), and the examples are counted whose answer changes. The Rust compiler gets the same form as the judge, so this tells what
would be noticed there. A mistake that no example notices needs another example, or is none (said behind it).
  mutants.py NAME.. [only PATTERN]     with MUTANTS=keep the examples that noticed go to kept.txt"""
import sys, os, re, subprocess, shutil, concurrent.futures as cf
H = os.path.dirname(os.path.abspath(__file__)); W = H + '/.work'; SRC = open(H + '/Why.lean').read()
# (name, what stands there, what stands there instead)
M = [
 ('rule 1: changed while looked at', '(w || l.m) && meets deep l.way way with', '(w && l.m || !w && l.m) && meets deep l.way way with'),
 ('rule 1: looked at while lent to change', '(w || l.m) && meets deep l.way way with', 'w && meets deep l.way way with'),
 ('rule 1: only the variable itself', 'some l.x == x && (w || l.m) && meets deep l.way way with', 'some l.x == x && way.isEmpty && (w || l.m) && meets deep l.way way with'),
 ('rule 1: a field is the whole variable', ['x && meets deep l.way way with\n      | none', 'x && (w || l.m) && meets deep l.way way with'], ['x with\n      | none', 'x && (w || l.m) with']),
 ('rule 1: what an assignment to a reference ends', 'if more then A else forget A i.x i.way', 'A'),
 ('rule 1: an assignment to a reference ends nothing that was lent', 'let ls := if more then g.ls else over i.x i.way g.ls', 'let ls := g.ls'),
 ('rule 1: a value that looks at where it is put', 'must (!(!g.ty.plain && g.ls.any (fun l => some l.x == i.x && meets deep l.way i.way)))', 'must true'),
 ('rule 1: what `replace` gives looks at the place', 'must (!ls.any (fun l => some l.x == i.x && meets true l.way i.way)) "r1:what was there looks at the place"\n    let A ← put', 'let A ← put'),
 ('rule 1: an assignment changes only the top', '← touch A i.x i.way true deep', '← touch A i.x i.way true false'),
 ('rule 1: `replace` keeps what is behind', 'p.nums) i p g true false', 'p.nums) i p g false false'),
 ('rule 1: push changes nothing', '(.ent p x) g false true', '(.ent p x) g false true |>.map fun _ => A'),
 ('rule 1: pop changes nothing', '⟨.unit, [], [], A⟩ true true\n', '⟨.unit, [], [], A⟩ true true\n      let B := A\n'),
 ('rule 1: a reference from behind a reference has no loan', 'loanOf (i : PI) (m : Bool) : List Loan :=\n  (match i.x', 'loanOf (i : PI) (m : Bool) : List Loan :=\n  (match if i.way.contains .deref then none else i.x'),
 ('rule 1: the loans on the way are forgotten', '| none => []) ++ i.ls', '| none => [])'),
 ('rule 1: behind an `&` the variable is still needed', 'if i.free then [] else', ''),
 ('rule 1: lent to change, told as looked at', '[⟨x, i.way, m⟩]', '[⟨x, i.way, false⟩]'),
 ('rule 1: a copy of a view has no loans', 'if t.again then do mark "+take:stays"; pure ⟨t, ofVal t rs, ls,', 'if t.again then do mark "+take:stays"; pure ⟨t, ofVal t rs, [],'),
 ('rule 1: to read a variable uses nothing', '← touch A (some x) [] false true⟩\n    else', 'A⟩\n    else'),
 ('rule 1: to take from a place uses nothing', '← touch (← nums A p.nums) i.x i.way false true⟩ else', 'A⟩ else'),
 ('rule 1: the length of a list', 'pure ⟨.int false sizeBits, [], [], ← touch (← nums A p.nums) i.x i.way false false⟩\n    | _ => no "type:list"', 'pure ⟨.int false sizeBits, [], [], A⟩\n    | _ => no "type:list"'),
 ('rule 1: which variant it is', 'pure ⟨.bool, [], [], ← touch (← nums A p.nums) i.x i.way false false⟩', 'pure ⟨.bool, [], [], A⟩'),
 ('rule 1: a variable ends, who looks at it stays', 'if rs.any (·.at_ == .loc k) then .gone "life" else', ''),
 ('rule 1: an element is not the element beside it', '(w || l.m) && meets deep l.way way with', '(w || l.m) && meets deep l.way way && !(way.getLast? == some .elem && l.way.getLast? == some .elem) with'),
 ('rule 2: what an argument is lent', 'pure ⟨a.1, a.2.1, b, a.2.2 ++ ks, ks⟩', 'pure ⟨a.1, a.2.1, b, a.2.2, []⟩'),
 ('rule 2: what the called one puts behind `&mut`', 'if a.puts then addTo a.B a.ks (a.D ++ a.B) A else A', 'A'),
 ('rule 2: what the result looks at, its loans', 'from_.flatMap (·.ls), A', '[], A'),
 ('rule 2: what the result looks at', '(⟨.stat, true, true⟩ :: from_.flatMap fun a => a.D ++ a.B)', '[⟨.stat, true, true⟩]'),
 ('rule 2: arguments are not used beside each other', 'let g ← take A x\n    must (!xs.any', 'let g ← take A x\n    let g := { g with A := A }\n    must (!xs.any'),
 ('rule 3: a list', 'shut := i.shut || !t.nums }\n    | _ => no "type:list"\n  | .com', 'shut := i.shut }\n    | _ => no "type:list"\n  | .com'),
 ('rule 3: a part of a list', '{ i with shut := i.shut || !t.nums : PI }.lends', 'i.lends'),
 ('rule 3: an enum', 'if !(i.ty.loose && !i.shut) then must i.own "r3:inside"', 'if false then must i.own "r3:inside"'),
 ('rule 3: an enum of integers, too', 'if !(i.ty.loose && !i.shut) then must i.own "r3:inside"', 'if true then must i.own "r3:inside"'),
 ('rule 3: own is also what a reference of it leads to', 'i.x.isSome && !i.way.contains .deref', 'i.x.isSome'),
 ('rule 3: a list of integers, too', 'shut := i.shut || !t.nums : PI', 'shut := true : PI'),
 ('rule 4: a global variable cannot be read on its way', '| .stat => do mark "+conts:stat"; pure [⟨.stat, r.deep, r.w⟩]', '| .stat => no "conts:stat"'),
 ('rule 5: own into what a parameter leads to', 's.at_ == .past p || s == ⟨.stat, false, false⟩)', 's.at_ == .past p || s == ⟨.stat, false, false⟩ || match s.at_ with | .loc _ => true | _ => false)'),
 ('rule 5: a parameter into what another leads to', 's.at_ == .past p || s == ⟨.stat, false, false⟩)', 's.at_ == .past p || s == ⟨.stat, false, false⟩ || match s.at_ with | .par _ | .past _ => true | _ => false)'),
 ('rule 5: a parameter into a global variable', 'must (rs.all (·.at_ == .stat)) (if', 'must (rs.all fun r => match r.at_ with | .loc _ => false | _ => true) (if'),
 ('rule 5: own into a global variable', 'must (rs.all (·.at_ == .stat)) (if', 'must (rs.all fun r => match r.at_ with | .loc _ => true | a => a == .stat) (if'),
 ('rule 5: into a node', 'must (g.rs.all (·.at_ == .stat)) "r5:into a node"', 'must true "r5:into a node"'),
 ('rule 5: a result that looks at own', '| .loc _ => no "life:result looks at own"', '| .loc _ => pure ()'),
 ('rule 5: a result that looks at another parameter', 'must (F.src.contains p) "r5', 'must true "r5'),
 ('rule 5: what is kept behind a reference is forgotten', 'pure (addTo g.rs ls i.rs A)', 'pure A'),
 ('rule 6: a closure is one argument', 'let more ← (each l).mapM (argOf A)', 'let more : List Arg := []'),
 ('rule 7: a `&mut` is copied', 'if t.again then do mark "+take:stays"', 'if t.again || !t.owns then do mark "+take:stays"'),
 ('rule 7: out of an element', 'must (i.way.all Step.isFld) "r7:moved out of an element or from behind a reference"\n        mark', 'mark'),
 ('rule 7: out from behind an `&`', 'must i.w "r7:moved out from behind &"\n        must (i.way.all', 'must (i.way.all'),
 ('rule 7: what a pattern moves stays', 'if u.copy && !(whole && i.ty.owns) then', 'if !u.owns && !(whole && i.ty.owns) then'),
 ('only to read: assigned', 'must i.w "type:only to read"\n  must (!(!g', 'must (!(!g'),
 ('only to read: lent to change', 'if m then must i.w "type:only to read"\n    i.lends\n    let _', 'i.lends\n    let _'),
 ('only to read: a part, lent to change', 'if m then must i.w "type:only to read"\n    isInt A lo; isInt A hi\n    mark "+cut:slice"', 'mark "+cut:slice"'),
 ('only to read: `ref mut`', 'if m then must i.w "type:only to read"\n    if !(i', 'if !(i'),
 ('only to read: what lies behind an `&`', 'i.w && m, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩\n    | _ => no "type:deref"', 'm, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩\n    | _ => no "type:deref"'),
 ('only to read: pop', 'must i.w "type:only to read"\n    filled A i.rs', 'filled A i.rs'),
 ('no value: what is looked at', '| some (_, .empty w) => no ("filled:" ++ w)', '| some (_, .empty _) => pure ()'),
 ('owner: nobody cleans up', 'must (o.next.all ends && o.brk.all ends && o.cont.all ends) "own:not cleaned up"', ''),
 ('owner: given away, and stays', 'pure ⟨t, ofVal t rs, ls, setSt (← touch A (some x) [] true true) x (.empty "moved")⟩', 'pure ⟨t, ofVal t rs, ls, setSt A x (.empty "moved")⟩'),
 ('owner: put over another', 'if i.ty.owns then must (vacant g.A p) "own:put over another"', ''),
 ('ways: after an `if` only what the first way knows', 'let n := joinO o.next q.next\n    must (covers o.next n && covers q.next n) "own:on one way only, where ways meet"', 'let n := o.next <|> q.next'),
 ('ways: a loop is walked once', 'if leO o.next I && leO o.cont I then', 'if true then'),
 ('ways: what `continue` knows is forgotten', 'match joinO (some I) (joinO o.next o.cont) with', 'match joinO (some I) o.next with'),
 ('ways: what `break` knows is forgotten', 'let r : Out := ⟨next, joinO a.brk b.brk, joinO a.cont b.cont⟩\n  must (covers a.brk r.brk && covers b.brk r.brk && ', 'let r : Out := ⟨next, a.brk <|> b.brk, joinO a.cont b.cont⟩\n  must ('),
 ('ways: who is gone on one way is there', "| .gone w, _ | _, .gone w => .gone w\n  | .has a k", "| .gone _, s | s, .gone _ => s\n  | .has a k"),
 ('ways: the loans of one way', '(k ++ l.filter (!k.contains ·))\ndef joinCtx', 'k\ndef joinCtx'),
 ('ways: where one way leads', '.has (union b a) (k ++', '.has a (k ++'),
]
KNOWN = {'owner: nobody cleans up': 'the examples always clean up: it is asked of who writes the form of the core', 'owner: put over another': 'the same', 'only to read: pop': 'the list is put back, where the same is asked', 'rule 7: out from behind an `&`': 'then there is a reference on the way, which is asked next'}   # name -> why nothing can notice it
def make(i):
    """Builds the judge with mistake `i`; None: it is none that can be built."""
    n, a, b = M[i]
    a, b = ([x] if isinstance(x, str) else x for x in (a, b)); t = SRC
    for x, y in zip(a, b):
        if x not in t: return None, 'what stands there has changed'
        t = t.replace(x, y, 1)
    d = f'{W}/mut/{i}'; shutil.rmtree(d, True); os.makedirs(d); open(d + '/Why.lean', 'w').write(t)
    E = dict(os.environ, LEAN_PATH=f'{d}:{W}/nat'); P = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True).stdout.strip()
    r = subprocess.run(['lean', '-o', d + '/Why.olean', '-c', d + '/Why.c', d + '/Why.lean'], env=E, cwd=d, capture_output=True, text=True)
    if r.returncode: return None, r.stdout[:300]
    c = f'cc -O1 -w -c -I{P}/include -o {d}/Why.o {d}/Why.c && cc -o {d}/judge {W}/nat/KuCore/*.o {d}/Why.o {W}/nat/Fuzz.o -L{P}/lib/lean -lleanshared -Wl,-rpath,{P}/lib/lean'
    r = subprocess.run(c, shell=True, capture_output=True, text=True)
    return (d + '/judge', '') if r.returncode == 0 else (None, r.stderr[:300])
def answers(judge, fs): return {(f, l.split('\t')[0]): l.split('\t')[1:3] for f in fs for l in subprocess.run([judge, f + '.core', 'rules'], capture_output=True, text=True).stdout.splitlines() if '\t' in l}
from rustmut import keep
if __name__ == '__main__':
    a = sys.argv[1:]; pat = a[a.index('only') + 1] if 'only' in a else ''; fs = a[:a.index('only')] if 'only' in a else a
    base = answers(W + '/judge', fs)
    def go(i):
        j, e = make(i)
        if not j: return i, None, e
        r = answers(j, fs); shutil.rmtree(f'{W}/mut/{i}')
        ok = lambda v: v[0] == 'takes'
        more = [n for n in base if ok(r.get(n, ['?'])) and not ok(base[n])]; less = [n for n in base if ok(base[n]) and not ok(r.get(n, ['?']))]
        return i, more, less
    missed = 0; kept = []
    with cf.ThreadPoolExecutor(4) as x:
        for i, more, less in x.map(go, [i for i, m in enumerate(M) if re.search(pat, m[0])]):
            if more is None: print(f'   ?   {M[i][0]}: does not build: {less}'); continue
            kept += [(M[i][0], n[0], n[1]) for n in more[:3] + less[:3]]
            n = len(more) + len(less); missed += not n and M[i][0] not in KNOWN
            ex = (more or less or [('', '')])[0][1]
            print(f'{len(more):6} taken, {len(less):5} refused  {M[i][0]}   {ex}' + ('' if n else '   nothing can: ' + KNOWN[M[i][0]] if M[i][0] in KNOWN else '   NOBODY NOTICES'), flush=True)
    if 'keep' in os.environ.get('MUTANTS', ''): keep({n for _, _, n in kept})
    print(f'{missed} of {len(M)} that nobody notices, among {len(base)} examples')
