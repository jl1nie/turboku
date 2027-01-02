import KuCore.Judge
import Std.Data.HashSet
/-! # The judge once more, telling why

`Judge.lean` says yes or no. This says the same, and which question was answered how: of a program that is refused the rule
(`rule:what`), and of every program all questions that came up, with `+` for yes and `-` for no. So one sees which of them no example
has asked yet. It is a copy by hand, in the same order and with the same names; no proof knows it. That it says the same as
`Judge.lean` is asked again for each program (`Fuzz.lean`). -/
namespace KuWhy
open KuCore (Ty Val Op Place Exp Stmt Fn Glob Node Sig Prog At Root Step Loan sizeBits InRange)

abbrev W := ExceptT String (StateM (Std.HashSet String))
def mark (l : String) : W Unit := modify (·.insert l)
def no (l : String) : W α := do mark ("-" ++ l); throw l
def must (c : Bool) (l : String) : W Unit := if c then mark ("+" ++ l) else no l
def opt (o : Option α) (l : String) : W α := match o with | some a => do mark ("+" ++ l); pure a | none => no l
/-- A question without a refusal. -/
def ask (l : String) (c : Bool) : W Bool := do mark ((if c then "+" else "-") ++ l); pure c

inductive St
  | empty (w : String)
  | gone (w : String)
  | has (rs : List Root) (ls : List Loan)
  deriving Repr, Inhabited
def St.isEmpty : St → Bool | .empty _ => true | _ => false
abbrev Ctx := List (Ty × St)

def flat (rs : List Root) : List Root := rs.map fun r => { r with deep := false, w := false }
def ofVal (t : Ty) (rs : List Root) : List Root :=
  if t.plain then [] else if !t.deep then flat rs else if t.stores then rs else rs.map KuCore.Root.calm
def ofPlace (t : Ty) (rs : List Root) : List Root := if t.plain then flat rs else rs.filter fun r => r.deep || r.at_ == .stat

def conts1 (A : Ctx) (r : Root) : W (List Root) :=
  match r.at_ with
  | .loc y => match A[y]? with
    | some (_, .has rs _) => do mark "+conts:loc"; pure rs
    | some (_, .gone w) => no ("gone-behind:" ++ w)
    | some (_, .empty w) => no ("empty-behind:" ++ w)
    | none => no "type:variable"
  | .par p => do mark "+conts:par"; pure [⟨.past p, true, true⟩, ⟨.stat, false, false⟩]
  | .past p => do mark "+conts:past"; pure [⟨.past p, true, true⟩, ⟨.stat, false, false⟩]
  | .stat => do mark "+conts:stat"; pure [⟨.stat, r.deep, r.w⟩]
def conts (A : Ctx) : List Root → W (List Root)
  | [] => pure []
  | r :: rs => if r.deep || r.at_ == .stat then do
      let a ← conts1 A r
      pure ((if ← ask "conts:by &mut" r.w then a else a.map KuCore.Root.calm) ++ (← conts A rs)) else conts A rs

def St.loans : St → List Loan
  | .has _ ls => ls
  | _ => []
def loansAt (A : Ctx) (rs : List Root) : List Loan :=
  rs.flatMap fun r => match r.at_ with
    | .loc y => ((A[y]?).map (·.2.loans)).getD []
    | _ => []
def filled (A : Ctx) (rs : List Root) : W Unit := do
  for r in rs do
    match r.at_ with
    | .loc y => match A[y]? with
      | some (_, .empty w) => no ("filled:" ++ w)
      | none => no "type:variable"
      | _ => mark "+filled"
    | _ => pure ()

structure PI where
  ty : Ty
  rs : List Root
  w : Bool
  x : Option Nat
  way : List Step
  ls : List Loan
  free : Bool
  shut : Bool
  deriving Repr, Inhabited
def PI.own (i : PI) : Bool := i.x.isSome && !i.way.contains .deref
def PI.lends (i : PI) : W Unit := do
  if i.shut then must i.own "r3:inside" else mark "+r3:open"
def statPI (t : Ty) (w : Bool) : PI := ⟨t, ofPlace t [⟨.stat, true, true⟩], w, none, [], [], true, false⟩

def isInt (A : Ctx) (x : Nat) : W Unit :=
  match A[x]? with
  | some (.int .., .has ..) => mark "+index"
  | some (.int .., _) => no "index:no value"
  | _ => no "type:index"

def place (P : Prog) (A : Ctx) : Place → W PI
  | .var x => do
    let (t, _) ← opt A[x]? "type:variable"
    pure ⟨t, ofPlace t [⟨.loc x, true, true⟩], true, some x, [], [], false, false⟩
  | .glob g => do
    let G ← opt P.globs[g]? "type:global"
    let _ ← ask "global:mutable" G.mutable
    pure (statPI G.ty G.mutable)
  | .fld p b => do
    let i ← place P A p
    match i.ty with
    | .pair s t => do mark "+place:field"; let u := if b then t else s; pure { i with ty := u, rs := ofPlace u i.rs, way := i.way ++ [.fld b] }
    | .own _ t => if b then do mark "+place:field of own"; pure { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.fld b] } else no "type:field"
    | _ => no "type:field"
  | .idx p n x => do
    let i ← place P A p
    isInt A x
    match i.ty with
    | .arr k t => if k = n then do mark "+place:array"; pure { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.elem] } else no "type:array"
    | _ => no "type:array"
  | .ent p x => do
    let i ← place P A p
    isInt A x
    filled A i.rs
    match i.ty with
    | .list _ t => do let _ ← ask "place:list of numbers" t.nums; pure { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.elem], shut := i.shut || !t.nums }
    | _ => no "type:list"
  | .com p => do
    let i ← place P A p
    filled A i.rs
    match i.ty with
    | .node n => do
      let N ← opt P.nodes[n]? "type:node"
      mark "+place:node"
      pure (statPI N.common true)
    | _ => no "type:node"
  | .deref p => do
    let i ← place P A p
    match i.ty with
    | .ref m t => do
      let rs ← conts A i.rs
      let _ ← ask "place:deref mut" m
      pure ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
    | _ => no "type:deref"
  | .at p x => do
    let i ← place P A p
    isInt A x
    match i.ty with
    | .slice m t => do
      let rs ← conts A i.rs
      let _ ← ask "place:slice mut" m
      pure ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref, .elem], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
    | _ => no "type:slice"

def valueOf (A : Ctx) (i : PI) : W (List Root) :=
  if i.ty.plain then do filled A i.rs; pure [] else do pure (ofVal i.ty (← conts A i.rs))

open KuCore (meets over)
def touch (A : Ctx) (x : Option Nat) (way : List Step) (w deep : Bool) : W Ctx :=
  A.mapM fun (t, s) => do match s with
    | .has _ ls =>
      match ls.find? fun l => some l.x == x && meets deep l.way way with
      | none => pure (t, s)
      | some _ => match ls.find? fun l => some l.x == x && (w || l.m) && meets deep l.way way with
        | some l => do mark (if w then if l.m then "r1:changed while lent to change" else "r1:changed while looked at" else "r1:looked at while lent to change"); pure (t, .gone "r1")
        | none => do mark "r1:looked at while looked at"; pure (t, s)
    | _ => pure (t, s)
def forget (A : Ctx) (x : Option Nat) (way : List Step) : Ctx :=
  A.map fun (t, s) => (t, match s with
    | .has rs ls => .has rs (over x way ls)
    | _ => s)

structure Given where
  ty : Ty
  rs : List Root
  ls : List Loan
  A : Ctx
def setSt (A : Ctx) (x : Nat) (s : St) : Ctx :=
  match A[x]? with
  | some (t, _) => A.set x (t, s)
  | none => A
def done (p : Ty × St) : Bool := !p.1.owns || p.2.isEmpty
def owned (A : Ctx) (x : Nat) : Bool := (A[x]?).any (·.1.owns)
def lost (A : Ctx) (ls : List Loan) (x : Nat) : Bool := owned A x && ls.any fun l => l.x == x && !l.way.contains .deref

def take (A : Ctx) (x : Nat) : W Given := do
  let (t, s) ← opt A[x]? "type:variable"
  match s with
  | .has rs ls => do
    must (!lost A ls x) "own:looks into itself"
    if t.again then do mark "+take:stays"; pure ⟨t, ofVal t rs, ls, ← touch A (some x) [] false true⟩
    else do mark (if t.owns then "+take:moves own" else "+take:moves view"); pure ⟨t, ofVal t rs, ls, setSt (← touch A (some x) [] true true) x (.empty "moved")⟩
  | .gone w => no ("gone:" ++ w)
  | .empty w => no ("empty:" ++ w)

def St.part (t : Ty) : St → St
  | .has rs ls => if t.plain then .has [] [] else .has (ofVal t rs) ls
  | .gone w => if t.plain then .has [] [] else .gone w
  | .empty w => .empty w
def halve (A : Ctx) (x : Nat) (s t : Ty) : W (Ctx × St × St) := do
  let (_, q) ← opt A[x]? "type:variable"
  match q with
  | .has .. => do
    let g ← take A x
    mark "+split:has"
    pure (g.A, (St.has g.rs g.ls).part s, (St.has g.rs g.ls).part t)
  | .gone w => do mark "+split:gone"; pure (setSt (← touch A (some x) [] true true) x (.empty "moved"), (St.gone w).part s, (St.gone w).part t)
  | .empty w => no ("empty:" ++ w)
def takes (A : Ctx) : List Nat → W (List (Ty × List Root × List Loan) × Ctx)
  | [] => pure ([], A)
  | x :: xs => do
    let g ← take A x
    must (!xs.any (lost A g.ls)) "own:given away beside who looks at it"
    let (l, A) ← takes g.A xs
    pure ((g.ty, g.rs, g.ls) :: l, A)
def nums (A : Ctx) (xs : List Nat) : W Ctx := xs.foldlM (fun A x => touch A (some x) [] false true) A
def tyAt (A : Ctx) (x : Nat) : W Ty :=
  match A[x]? with
  | some (t, .has ..) => pure t
  | some (_, .gone w) => no ("gone:" ++ w)
  | some (_, .empty w) => no ("empty:" ++ w)
  | none => no "type:variable"

def canKeep (stores : Nat → Bool) (rs : List Root) (r : Root) : W Unit :=
  if !r.deep then mark "+r5:not deep" else if !r.w then mark "+r5:behind &" else match r.at_ with
    | .loc _ => mark "+r5:into own"
    | .par p | .past p => do
      must (stores p) "r6:into a variable of outside"
      must (rs.all fun s => s.at_ == .past p || s == ⟨.stat, false, false⟩) (if rs.any fun s => match s.at_ with | .loc _ => true | _ => false then "r5:own into parameter" else if rs.any fun s => s.at_ == .stat then "r5:deep static into parameter" else "r5:other into parameter")
    | .stat => must (rs.all (·.at_ == .stat)) (if rs.any fun s => match s.at_ with | .loc _ => true | _ => false then "r5:own into static" else "r5:parameter into static")
def addTo (rs : List Root) (ls : List Loan) (to : List Root) (A : Ctx) : Ctx :=
  A.mapIdx fun y (t, s) => (t, match s with
    | .has qs ks => if to.contains ⟨.loc y, true, true⟩ then .has (qs ++ rs.filter (!qs.contains ·)) (ks ++ ls.filter (!ks.contains ·)) else s
    | _ => s)
def put (stores : Nat → Bool) (A : Ctx) (i : PI) (p : Place) (g : Given) (deep more : Bool) : W Ctx := do
  must (g.ty = i.ty) "type:put"
  must i.w "type:only to read"
  must (!(!g.ty.plain && g.ls.any (fun l => some l.x == i.x && meets deep l.way i.way))) "r1:put looks at the place"
  let A ← touch A i.x i.way true deep
  let A := if more then A else forget A i.x i.way
  let ls := if more then g.ls else over i.x i.way g.ls
  match p with
  | .var x => do mark "+put:variable"; pure (setSt A x (.has g.rs ls))
  | _ =>
    if g.ty.plain then do mark "+put:plain"; pure A
    else do
      for r in i.rs do canKeep stores g.rs r
      mark "+put:view"
      pure (addTo g.rs ls i.rs A)

open KuCore (sub within union)
def behind (A : Ctx) : Nat → List Root → W (List Root)
  | 0, b => do mark "behind:too long"; pure b
  | n + 1, b => do
    let c ← conts A b
    if within c b then pure b else behind A n (union c b)
structure Arg where
  ty : Ty
  D : List Root
  B : List Root
  ls : List Loan
  ks : List Loan
def argOf (A : Ctx) (a : Ty × List Root × List Loan) : W Arg := do
  if !a.1.deep then do mark "+arg:flat"; pure ⟨a.1, a.2.1, [], a.2.2, []⟩ else
  let b ← conts A a.2.1
  let b ← behind A (A.length + 8) (union b [⟨.stat, false, false⟩])
  let ks := loansAt A (a.2.1 ++ b)
  mark "+arg:deep"
  pure ⟨a.1, a.2.1, b, a.2.2 ++ ks, ks⟩
def Arg.puts (a : Arg) : Bool := a.ty.stores && !a.ty.isFn
def each (l : List (Ty × List Root × List Loan)) : List (Ty × List Root × List Loan) := l.flatMap fun a =>
  if a.1.isFn then (a.2.1.filter fun r => r.deep && r.w && match r.at_ with | .loc _ | .past _ => true | _ => false).map fun r => (.ref true a.1, [r], a.2.2) else []
def after (args : List Arg) (A : Ctx) : Ctx :=
  args.foldl (fun A a => if a.puts then addTo a.B a.ks (a.D ++ a.B) A else A) A
def closed (A : Ctx) (a : Arg) : W Unit := do
  filled A (a.D ++ a.B)
  if a.ty.deep then
    must (a.B.contains ⟨.stat, false, false⟩) "call:static is behind"
    must ((loansAt A (a.D ++ a.B)).all (a.ks.contains ·)) "call:mixed loans"
    must (within (← conts A (a.D ++ a.B)) a.B) "call:mixed roots"
def callOf (stores : Nat → Bool) (A : Ctx) (F : Fn) (l : List (Ty × List Root × List Loan)) : W Given := do
  let args ← l.mapM (argOf A)
  let more ← (each l).mapM (argOf A)
  if !more.isEmpty then mark "+call:closure with views"
  let A' := after (args ++ more) A
  must (args.map (·.ty) = F.params) "type:arguments"
  for a in args ++ more do closed A' a
  for a in args ++ more do
    if a.puts then do
      mark "+call:puts"
      for r in a.D ++ a.B do canKeep stores a.B r
  let from_ := (args.zipIdx.filter fun a => F.src.contains a.2).map (·.1)
  pure ⟨F.ret, ofVal F.ret (⟨.stat, true, true⟩ :: from_.flatMap fun a => a.D ++ a.B), from_.flatMap (·.ls), A'⟩

def loanOf (i : PI) (m : Bool) : List Loan :=
  (match i.x with | some x => if i.free then [] else [⟨x, i.way, m⟩] | none => []) ++ i.ls
def sliceAt (P : Prog) (A : Ctx) (p : Place) : W PI := do
  let i ← place P A p
  match i.ty with
  | .slice m t => do
    let rs ← conts A i.rs
    pure ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
  | _ => no "type:slice"

def exp (stores : Nat → Bool) (P : Prog) (A : Ctx) : Exp → W Given
  | .lit t n => match t with
    | .int s b => do must (InRange s b n) "type:number"; pure ⟨t, [], [], A⟩
    | .bool => do must (n = 0 ∨ n = 1) "type:bool"; pure ⟨t, [], [], A⟩
    | _ => no "type:literal"
  | .unit => pure ⟨.unit, [], [], A⟩
  | .ask t => match t with
    | .int .. => do mark "+ask"; pure ⟨t, [], [], A⟩
    | _ => no "type:ask"
  | .start t => do must t.starts "type:start"; pure ⟨t, [], [], A⟩
  | .op s b o x y => do
    let t ← tyAt A x
    let u ← tyAt A y
    let A ← nums A [x, y]
    let r : Ty := if o.isCmp then .bool else .int s b
    if t = .int s b ∧ (u = t ∨ u = .int false 8 ∧ (o = .shl ∨ o = .shr)) then do mark "+op:int"; pure ⟨r, [], [], A⟩
    else if t = .bool ∧ u = .bool ∧ (o = .eq ∨ o = .ne) then do mark "+op:bool"; pure ⟨r, [], [], A⟩
    else no "type:operands"
  | .conv t x => do
    let u ← tyAt A x
    match u, t with
    | .int .., .int .. | .bool, .int .. => do mark "+conv"; pure ⟨t, [], [], ← nums A [x]⟩
    | _, _ => no "type:conv"
  | .get p => do
    match p with
    | .var x => take A x
    | _ => do
      let i ← place P A p
      let rs ← valueOf A i
      let ls := if i.ty.plain then [] else loansAt A i.rs
      if i.ty.copy then do mark (if i.ty.plain then "+get:plain" else "+get:view"); pure ⟨i.ty, rs, ls, ← touch (← nums A p.nums) i.x i.way false true⟩ else
      match i.x with
      | some x => do
        must (!i.ty.owns && !owned A x) "own:out of a place"
        must i.w "r7:moved out from behind &"
        must (i.way.all Step.isFld) "r7:moved out of an element or from behind a reference"
        mark "+get:moves field"
        pure ⟨i.ty, rs, ls, setSt (← touch A i.x i.way true true) x (.empty "moved")⟩
      | none => no (if i.ty.owns then "own:out of a place" else "r7:moved out of static")
  | .swap p x => do
    let g ← take A x
    let i ← place P g.A p
    let rs ← valueOf g.A i
    let ls := if i.ty.plain then [] else loansAt g.A i.rs
    must (!ls.any (fun l => some l.x == i.x && meets true l.way i.way)) "r1:what was there looks at the place"
    let A ← put stores (← nums g.A p.nums) i p g true false
    mark "+swap"
    pure ⟨i.ty, rs, ls, A⟩
  | .lend m p => do
    let i ← place P A p
    if m then must i.w "type:only to read"
    i.lends
    let _ ← ask "lend:mut" m
    pure ⟨.ref m i.ty, ofVal (.ref m i.ty) i.rs, loanOf i m, ← touch (← nums A p.nums) i.x i.way m true⟩
  | .cutA m p n lo hi => do
    let i ← place P A p
    if m then must i.w "type:only to read"
    i.lends; isInt A lo; isInt A hi
    match i.ty with
    | .arr k t => do
      must (k = n ∧ n < 2 ^ sizeBits) "type:array"
      mark "+cut:array"
      pure ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, ← touch (← nums A (p.nums ++ [lo, hi])) i.x i.way m true⟩
    | _ => no "type:array"
  | .cutS m p lo hi => do
    let i ← sliceAt P A p
    if m then must i.w "type:only to read"
    isInt A lo; isInt A hi
    mark "+cut:slice"
    pure ⟨.slice m i.ty, ofVal (.slice m i.ty) i.rs, loanOf i m, ← touch (← nums A (p.nums ++ [lo, hi])) i.x i.way m true⟩
  | .cutL m p lo hi => do
    let i ← place P A p
    if m then must i.w "type:only to read"
    isInt A lo; isInt A hi; filled A i.rs
    match i.ty with
    | .list n t => do
      must (n < 2 ^ sizeBits) "type:list"
      { i with shut := i.shut || !t.nums : PI }.lends
      mark "+cut:list"
      pure ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, ← touch (← nums A (p.nums ++ [lo, hi])) i.x i.way m true⟩
    | _ => no "type:list"
  | .count p => do
    let i ← place P A p
    match i.ty with
    | .list n _ => do
      filled A i.rs; must (n < 2 ^ sizeBits) "type:list"; mark "+count"
      pure ⟨.int false sizeBits, [], [], ← touch (← nums A p.nums) i.x i.way false false⟩
    | _ => no "type:list"
  | .push p x => do
    let g ← take A x
    let i ← place P g.A p
    filled g.A i.rs
    match i.ty with
    | .list _ t => do
      must (!t.owns) "own:in a list"
      let A ← put stores (← nums g.A p.nums) { i with ty := t } (.ent p x) g false true
      mark "+push"
      pure ⟨.bool, [], [], A⟩
    | _ => no "type:list"
  | .last p => do
    let i ← place P A p
    must i.w "type:only to read"
    filled A i.rs
    match i.ty with
    | .list _ t => do
      must (!t.owns) "own:in a list"
      let rs ← valueOf A { i with ty := t, rs := ofPlace t i.rs }
      let ls := if t.plain then [] else loansAt A (ofPlace t i.rs)
      must (!ls.any (fun l => some l.x == i.x && meets true l.way i.way)) "r1:what was there looks at the place"
      let B ← put stores (← nums A p.nums) { i with ty := .unit } (.ent p 0) ⟨.unit, [], [], A⟩ true true
      mark "+last"
      pure ⟨t, rs, ls, B⟩
    | _ => no "type:list"
  | .len p => do
    let i ← place P A p
    match i.ty with
    | .slice .. => do filled A i.rs; mark "+len"; pure ⟨.int false sizeBits, [], [], ← touch (← nums A p.nums) i.x i.way false false⟩
    | _ => no "type:slice"
  | .new n j x => do
    let g ← take A x
    let t ← opt (P.content n j) "type:node"
    must (g.ty = t) "type:node"
    if !t.plain then must (g.rs.all (·.at_ == .stat)) "r5:into a node" else mark "+new:plain"
    must (!t.owns) "own:in a node"
    pure ⟨.node n, [], [], g.A⟩
  | .same x y => do
    let t ← tyAt A x
    let u ← tyAt A y
    match t, u with
    | .node n, .node m => do must (n = m) "type:same"; pure ⟨.bool, [], [], ← nums A [x, y]⟩
    | _, _ => no "type:same"
  | .mk x y => do
    let a ← take A x
    let b ← take a.A y
    must (!lost A a.ls y) "own:given away beside who looks at it"
    mark "+mk"
    pure ⟨.pair a.ty b.ty, ofVal (.pair a.ty b.ty) (a.rs ++ b.rs), a.ls ++ b.ls, b.A⟩
  | .inj t j x => do
    let g ← take A x
    must (t.variant j = some g.ty) "type:variant"
    pure ⟨t, ofVal t g.rs, g.ls, g.A⟩
  | .is p j => do
    let i ← place P A p
    let _ ← opt (i.ty.variant j) "type:variant"
    filled A i.rs
    mark "+is"
    pure ⟨.bool, [], [], ← touch (← nums A p.nums) i.x i.way false false⟩
  | .own n x => do
    let g ← take A x
    mark "+own"
    pure ⟨.own n g.ty, g.rs, g.ls, g.A⟩
  | .apart n x => do
    let g ← take A x
    match g.ty with
    | .own m t => do must (m = n) "type:own"; pure ⟨t, g.rs, g.ls, g.A⟩
    | _ => no "type:own"
  | .call f xs => do
    let F ← opt P.fns[f]? "type:function"
    let (l, A) ← takes A xs
    callOf stores A F l
  | .fn k n f t x => do
    let g ← take A x
    must (g.ty = t ∧ P.fits f t n) "type:closure"
    must t.caught "type:caught"
    must (!t.owns) "own:in a closure"
    must (k ∨ t.plain) "r6:views in fn(..)"
    let _ ← ask "fn:closure" k
    pure ⟨.fn k n, ofVal (.fn k n) g.rs, g.ls, g.A⟩
  | .via x xs => do
    let (t, _) ← opt A[x]? "type:variable"
    match t with
    | .fn k n => do
      let S ← opt P.sigs[n]? "type:signature"
      let (l, A) ← takes A (x :: xs)
      let _ ← ask "via:closure" k
      callOf stores A ⟨.fn k n :: S.params, S.ret, S.src, .skip⟩ l
    | _ => no "type:call"

structure Out where
  next : Option Ctx
  brk : Option Ctx := none
  cont : Option Ctx := none
def popSt (k : Nat) : St → St
  | .has rs ls => if rs.any (·.at_ == .loc k) then .gone "life" else .has rs (ls.filter (·.x != k))
  | s => s
def pop (A : Ctx) : Ctx := (A.take (A.length - 1)).map fun p => (p.1, popSt (A.length - 1) p.2)
def ends (A : Ctx) : Bool := (A.drop (A.length - 1)).all done
def joinSt : St → St → St
  | .empty w, _ | _, .empty w => .empty w
  | .gone w, _ | _, .gone w => .gone w
  | .has a k, .has b l => .has (union b a) (k ++ l.filter (!k.contains ·))
def joinCtx (A B : Ctx) : Ctx := List.zipWith (fun a b => (a.1, joinSt a.2 b.2)) A B
def joinO : Option Ctx → Option Ctx → Option Ctx
  | none, b => b
  | a, none => a
  | some a, some b => some (joinCtx a b)
def leSt : St → St → Bool
  | _, .empty _ => true
  | .empty _, _ => false
  | _, .gone _ => true
  | .gone _, _ => false
  | .has a k, .has b l => sub a b && k.all (l.contains ·)
def leCtx : Ctx → Ctx → Bool
  | [], [] => true
  | a :: A, b :: B => a.1 == b.1 && leSt a.2 b.2 && (!b.2.isEmpty || done a) && leCtx A B
  | _, _ => false
def leO (a : Option Ctx) (B : Ctx) : Bool := match a with | none => true | some A => leCtx A B
def covers (a b : Option Ctx) : Bool :=
  match a, b with
  | none, _ => true
  | some A, some B => leCtx A B
  | some _, none => false
def Out.join (a b : Out) (next : Option Ctx) : W Out := do
  let r : Out := ⟨next, joinO a.brk b.brk, joinO a.cont b.cont⟩
  must (covers a.brk r.brk && covers b.brk r.brk && covers a.cont r.cont && covers b.cont r.cont) "own:on one way only, where ways meet"
  pure r
def Out.pop (o : Out) : W Out := do
  must (o.next.all ends && o.brk.all ends && o.cont.all ends) "own:not cleaned up"
  pure ⟨o.next.map KuWhy.pop, o.brk.map KuWhy.pop, o.cont.map KuWhy.pop⟩
def turns (body : Ctx → W Out) : Nat → Ctx → W (Ctx × Out)
  | 0, _ => no "loop:too long"
  | n + 1, I => do
    let o ← body I
    if leO o.next I && leO o.cont I then do mark (if n = 63 then "+loop:one turn" else "+loop:more turns"); pure (I, o) else
    match joinO (some I) (joinO o.next o.cont) with
    | some J => turns body n J
    | none => no "loop"
def vacant (A : Ctx) : Place → Bool
  | .var x => (A[x]?).any (·.2.isEmpty)
  | _ => false
def held (A : Ctx) (i : PI) (u : Ty) (how : Option Bool) (N B : Ctx) : W Given :=
  match how with
  | some m => do
    if m then must i.w "type:only to read"
    if !(i.ty.loose && !i.shut) then must i.own "r3:inside" else mark "+r3:numbers"
    let _ ← ask "case:ref mut" m
    pure ⟨.ref m u, ofVal (.ref m u) (ofPlace u i.rs), loanOf i m, ← touch N i.x i.way m true⟩
  | none => do
    if u.isSlot then no "type:slot" else
    let vs ← valueOf A { i with ty := u }
    let ls := if u.plain then [] else loansAt A i.rs
    let whole := i.w && i.way.isEmpty
    if u.copy && !(whole && i.ty.owns) then do mark "+case:copies"; pure ⟨u, vs, ls, B⟩ else
    match i.x with
    | some x => do
      must i.w "r7:moved out from behind &"
      must (i.way.all Step.isFld) "r7:moved out of an element or from behind a reference"
      must (i.way.isEmpty || !owned A x && !u.owns) "own:out of a place"
      must (!lost A ls x) "own:looks into itself"
      mark (if u.owns then "+case:moves own" else "+case:moves")
      pure ⟨u, vs, ls, setSt (← touch N i.x i.way true true) x (.empty "moved")⟩
    | none => no (if u.owns then "own:out of a place" else "r7:moved out of static")
def seen (A : Ctx) (u : Ty) (how : Option Bool) (B : Ctx) : W Given :=
  match how with
  | some m => do let _ ← ask "look:ref mut" m; pure ⟨.ref m u, ofVal (.ref m u) (statPI u true).rs, [], B⟩
  | none => do
    let vs ← valueOf A (statPI u true)
    must u.copy "r7:moved out of static"
    pure ⟨u, vs, [], B⟩

def stmt (P : Prog) (F : Fn) (A : Ctx) : Stmt → W Out
  | .skip => pure ⟨some A, none, none⟩
  | .seq a b => do
    let o ← stmt P F A a
    match o.next with
    | none => pure o
    | some B => do
      let q ← stmt P F B b
      o.join q q.next
  | .decl t b => do
    if t.isSlot then no "type:slot" else
    let o ← stmt P F (A ++ [(t, .empty "unset")]) b
    o.pop
  | .set p e => do
    let g ← exp F.stores P A e
    let i ← place P g.A p
    if i.ty.owns then must (vacant g.A p) "own:put over another"
    let A ← put F.stores (← nums g.A p.nums) i p g false false
    pure ⟨some A, none, none⟩
  | .ite x a b => do
    must ((← tyAt A x) = .bool) "type:bool"
    let A ← nums A [x]
    let o ← stmt P F A a
    let q ← stmt P F A b
    meet o q
  | .case p j how a b => do
    let i ← place P A p
    let u ← opt (i.ty.variant j) "type:variant"
    filled A i.rs
    let N ← nums A p.nums
    let B ← touch N i.x i.way false true
    let g ← held A i u how N B
    let o ← stmt P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a
    let o ← o.pop
    let q ← stmt P F B b
    meet o q
  | .look p j how a b => do
    let i ← place P A p
    match i.ty with
    | .node n => do
      let N ← opt P.nodes[n]? "type:node"
      let u ← opt N.variants[j]? "type:variant"
      filled A i.rs
      if u.isSlot then no "type:slot" else
      let B ← touch (← nums A p.nums) i.x i.way false true
      let g ← seen A u how B
      let o ← stmt P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a
      let o ← o.pop
      let q ← stmt P F B b
      meet o q
    | _ => no "type:node"
  | .split x b => do
    let (q, _) ← opt A[x]? "type:variable"
    match q with
    | .pair s t =>
      if s.isSlot || t.isSlot then no "type:slot" else do
      let (A, u, v) ← halve A x s t
      let o ← stmt P F (A ++ [(s, u)] ++ [(t, v)]) b
      (← o.pop).pop
    | _ => no "type:split"
  | .loop b => do
    let (I, o) ← turns (fun I => stmt P F I b) 64 A
    must (leCtx A I) "own:on one way only, where ways meet"
    pure ⟨o.brk, none, none⟩
  | .brk => pure ⟨none, some A, none⟩
  | .cont => pure ⟨none, none, some A⟩
  | .ret x => do
    let g ← take A x
    must (g.ty = F.ret) "type:result"
    for r in g.rs do
      match r.at_ with
      | .par p | .past p => must (F.src.contains p) "r5:result looks at another parameter"
      | .stat => mark "+ret:static"
      | .loc _ => no "life:result looks at own"
    must (g.A.all done) "own:not cleaned up"
    pure ⟨none, none, none⟩
  | .stop => do mark "+stop"; pure ⟨none, none, none⟩
where
  meet (o q : Out) : W Out := do
    let n := joinO o.next q.next
    must (covers o.next n && covers q.next n) "own:on one way only, where ways meet"
    o.join q n

def Fn.start (F : Fn) : Ctx := F.params.mapIdx fun i t => (t, .has (ofVal t [⟨.par i, true, true⟩]) [])
def fnWhy (P : Prog) (F : Fn) : W Unit := do
  must (F.params.all (!·.isSlot)) "type:slot"
  let o ← stmt P F (Fn.start F) F.body
  must (o.brk.isNone && o.cont.isNone) "type:break"
  must (o.next.all (·.all done)) "own:not cleaned up"
  must (o.next.isNone || F.ret == .unit) "type:no result"

/-- What the rules refuse (function, rule), and all questions that came up. -/
def why (P : Prog) : List (Nat × String) × Std.HashSet String :=
  P.fns.zipIdx.foldl (fun (l, h) (F, i) =>
    match (fnWhy P F).run h with
    | (.ok _, h) => (l, h)
    | (.error e, h) => (l ++ [(i, e)], h)) ([], {})
end KuWhy
