import KuCore.Lang
/-! # The rules: which programs are taken

Function by function. Of another function only its type is read: `&`, `&mut`, and `from`. What is known of a variable is one set of
places that it may look at (`St.has`). What ends that is the same everywhere: who looks at something that goes, changes, or is given
away is `gone`, and whoever is `gone` cannot be used. So nobody has to know who is used later.

`strict` are the rules that two ways to one thing do not meet (rule 1, first part), and that an `&mut` or `[]mut` moves (rule 7).
Without them the other rules are the same. Memory needs the first of them where there are enums: whoever has a reference into a variant
must not see another one put there (`Examples.lean` has programs that break). So the last theorem (`Safe.lean`) is about `strict`. -/
namespace KuCore

/-! ## What a type says -/

/-- There is no reference in it. -/
def Ty.plain : Ty → Bool
  | .int .. | .bool | .unit => true
  | .pair a b => a.plain && b.plain
  | .arr _ t => t.plain
  | .list _ t => t.plain
  | .alt a b => a.plain && b.plain
  | .node _ => true
  | .slot _ _ t | .own _ t => t.plain
  | .ref .. | .slice .. => false
  | .fn k _ => !k

/-- Behind a reference in it there are references. -/
def Ty.deep : Ty → Bool
  | .int .. | .bool | .unit => false
  | .pair a b => a.deep || b.deep
  | .arr _ t => t.deep
  | .list _ t => t.deep
  | .alt a b => a.deep || b.deep
  | .node _ => false
  | .slot _ _ t | .own _ t => t.deep
  | .ref _ t | .slice _ t => !t.plain
  | .fn k _ => k

/-- It can be copied: there is no `&mut` and no `[]mut` in it, and nothing with an owner. -/
def Ty.copy : Ty → Bool
  | .int .. | .bool | .unit => true
  | .pair a b => a.copy && b.copy
  | .arr _ t => t.copy
  | .list _ t => t.copy
  | .alt a b => a.copy && b.copy
  | .node _ => true
  | .slot _ _ t => t.copy
  | .own .. => false
  | .ref m _ | .slice m _ => !m
  | .fn k _ => !k

def Ty.isFn : Ty → Bool
  | .fn .. => true
  | _ => false

/-- It stays in a variable when it is taken from there: it can be copied, or it is a closure, which is lent again. -/
def Ty.again (t : Ty) : Bool := t.copy || t.isFn

/-- Whoever has it can put references where it leads. -/
def Ty.stores : Ty → Bool
  | .int .. | .bool | .unit => false
  | .pair a b => a.stores || b.stores
  | .arr _ t => t.stores
  | .list _ t => t.stores
  | .alt a b => a.stores || b.stores
  | .node _ => false
  | .slot _ _ t | .own _ t => t.stores
  | .ref m t | .slice m t => m && !t.plain
  | .fn k _ => k

def Ty.isView : Ty → Bool
  | .ref .. | .slice .. => true
  | _ => false

/-- What a closure may have of one variable of outside: a reference, a slice, what it was given to call, or something that nobody can put references
into. And all that it has is pairs of these, with `unit` behind. -/
def Ty.caught : Ty → Bool
  | .pair a b => (a.isFn || a.isView || !a.stores) && b.caught
  | .unit => true
  | _ => false

/-- A variable of this type may be without a first value. -/
def Ty.starts : Ty → Bool
  | .int .. | .bool | .unit | .slice .. => true
  | .pair a b => a.starts && b.starts
  | .arr _ t => t.starts
  | .list .. => true
  | .alt a _ => a.starts
  | .ref .. | .node _ | .slot .. | .own .. | .fn .. => false

/-! ## What is known -/

inductive At
  /-- variable `x` of this function -/
  | loc (x : Nat)
  /-- what parameter `p` leads to -/
  | par (p : Nat)
  /-- what lies behind that, however far -/
  | past (p : Nat)
  /-- the global variables and the nodes -/
  | stat
  deriving Repr, DecidableEq, Inhabited

/-- Where a reference may lead. `deep`: to something with references in it, or that is not known. Without `deep` it leads to something
without references; to a global variable it may lead to any thing then, but nobody writes references by way of it. `w`: references may be
written by way of it. Without `w` there is an `&` on the way, or it leads to something without references: what lies there is looked at, and stays. -/
structure Root where
  at_ : At
  deep : Bool
  w : Bool
  deriving Repr, DecidableEq, Inhabited

inductive Step
  | fld (b : Bool)
  | elem
  | deref
  deriving Repr, DecidableEq, Inhabited

def Step.isFld : Step → Bool
  | .fld _ => true
  | _ => false

/-- Variable `x`, from there on this way, is lent: to be changed, if `m`. Only the strict rules look at it. -/
structure Loan where
  x : Nat
  way : List Step
  m : Bool
  deriving Repr, DecidableEq, Inhabited

inductive St
  /-- no value yet, or given away -/
  | empty
  /-- what it looks at is not there any more, or has changed: only the numbers in it can be read -/
  | gone
  | has (rs : List Root) (ls : List Loan)
  deriving Repr, DecidableEq, Inhabited

abbrev Ctx := List (Ty × St)

/-- All of them leads to something without references. -/
def flat (rs : List Root) : List Root := rs.map fun r => { r with deep := false, w := false }

/-- It is only looked at by that way. -/
def Root.calm (r : Root) : Root := if r.at_ == .stat then ⟨.stat, false, false⟩ else { r with w := false }

/-- The roots of a value of this type. -/
def ofVal (t : Ty) (rs : List Root) : List Root :=
  if t.plain then [] else if !t.deep then flat rs else if t.stores then rs else rs.map Root.calm

/-- The roots of a place of this type. -/
def ofPlace (t : Ty) (rs : List Root) : List Root := if t.plain then flat rs else rs.filter fun r => r.deep || r.at_ == .stat

/-- What the references in such a place lead to. -/
def conts1 (A : Ctx) (r : Root) : Option (List Root) :=
  match r.at_ with
  | .loc y => match A[y]? with
    | some (_, .has rs _) => some rs
    | _ => none
  | .par p | .past p => some [⟨.past p, true, true⟩, ⟨.stat, false, false⟩]
  | .stat => some [⟨.stat, r.deep, r.w⟩]

def conts (A : Ctx) : List Root → Option (List Root)
  | [] => some []
  | r :: rs =>
    if r.deep || r.at_ == .stat then do
      let a ← conts1 A r
      let b ← conts A rs
      -- Behind an `&` nothing can be written.
      some ((if r.w then a else a.map Root.calm) ++ b)
    else conts A rs

def St.loans : St → List Loan
  | .has _ ls => ls
  | _ => []

def loansAt (A : Ctx) (rs : List Root) : List Loan :=
  rs.flatMap fun r => match r.at_ with
    | .loc y => ((A[y]?).map (·.2.loans)).getD []
    | _ => []

/-- Variable roots have a value, as far as numbers go. -/
def filled (A : Ctx) (rs : List Root) : Bool :=
  rs.all fun r => match r.at_ with
    | .loc y => match A[y]? with
      | some (_, .empty) | none => false
      | _ => true
    | _ => true

/-! ## Places -/

structure PI where
  ty : Ty
  rs : List Root
  /-- it can be written by this way -/
  w : Bool
  /-- the variable and the way to it, for the strict rules -/
  x : Option Nat
  way : List Step
  /-- the loans of the references on the way -/
  ls : List Loan
  /-- there is an `&` on the way: then the variable is not needed any more -/
  free : Bool
  /-- since the last reference the way goes into a list of more than integers -/
  shut : Bool
  deriving Repr, Inhabited

/-- The place is in a variable of this function: no reference is on the way. -/
def PI.own (i : PI) : Bool := i.x.isSome && !i.way.contains .deref

/-- Rule 3: a reference into an enum or a list is made only where nobody else can put another one: in an own variable. Where all is
integers it does not matter. -/
def PI.lends (i : PI) : Bool := !i.shut || i.own

/-- Any place in global variables or nodes. -/
def statPI (t : Ty) (w : Bool) : PI := ⟨t, ofPlace t [⟨.stat, true, true⟩], w, none, [], [], true, false⟩

def isInt (A : Ctx) (x : Nat) : Bool :=
  match A[x]? with
  | some (.int .., .has ..) => true
  | _ => false

def place (P : Prog) (A : Ctx) : Place → Option PI
  | .var x => do
    let (t, _) ← A[x]?
    some ⟨t, ofPlace t [⟨.loc x, true, true⟩], true, some x, [], [], false, false⟩
  | .glob g => do
    let G ← P.globs[g]?
    some (statPI G.ty G.mutable)
  | .fld p b => do
    let i ← place P A p
    match i.ty with
    | .pair s t => let u := if b then t else s; some { i with ty := u, rs := ofPlace u i.rs, way := i.way ++ [.fld b] }
    | .own _ t => if b then some { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.fld b] } else none
    | _ => none
  | .idx p n x => do
    let i ← place P A p
    if !isInt A x then none else
    match i.ty with
    | .arr k t => if k = n then some { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.elem] } else none
    | _ => none
  | .ent p x => do
    let i ← place P A p
    if !isInt A x || !filled A i.rs then none else
    match i.ty with
    | .list _ t => some { i with ty := t, rs := ofPlace t i.rs, way := i.way ++ [.elem], shut := i.shut || !t.nums }
    | _ => none
  | .com p => do
    let i ← place P A p
    if !filled A i.rs then none else
    match i.ty with
    | .node n => do
      let N ← P.nodes[n]?
      some (statPI N.common true)
    | _ => none
  | .deref p => do
    let i ← place P A p
    match i.ty with
    | .ref m t => do
      let rs ← conts A i.rs
      some ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
    | _ => none
  | .at p x => do
    let i ← place P A p
    if !isInt A x then none else
    match i.ty with
    | .slice m t => do
      let rs ← conts A i.rs
      some ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref, .elem], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
    | _ => none

/-- The variable where the way begins. -/
def Place.root : Place → List Nat
  | .var x => [x]
  | .glob _ | .com _ => []
  | .fld p _ | .idx p .. | .ent p _ | .deref p | .at p _ => p.root

/-- The variables that say which element, and which node. -/
def Place.nums : Place → List Nat
  | .var _ | .glob _ => []
  | .com p => p.nums ++ p.root
  | .fld p _ | .deref p => p.nums
  | .idx p _ x | .at p x | .ent p x => p.nums ++ [x]

/-- The roots of the value in a place. -/
def valueOf (A : Ctx) (i : PI) : Option (List Root) :=
  if i.ty.plain then (if filled A i.rs then some [] else none) else (conts A i.rs).map (ofVal i.ty)

/-! ## The strict rules -/

/-- Something of `way` is something of the lent part. What is put into a reference does not change what that led to: so without
`deep` a loan from behind a reference stays. -/
def meets (deep : Bool) : List Step → List Step → Bool
  | .fld b :: l, .fld c :: w => b == c && meets deep l w
  | _ :: l, _ :: w => meets deep l w
  | l, [] => deep || !l.contains .deref
  | [], _ => true

/-- Variable `x` is used from there on: to be changed, if `w`. Whoever looks there and may not is gone. -/
def touch (strict : Bool) (A : Ctx) (x : Option Nat) (way : List Step) (w deep : Bool) : Ctx :=
  A.map fun (t, s) => (t, match s with
    | .has _ ls => if strict && ls.any (fun l => some l.x == x && (w || l.m) && meets deep l.way way) then .gone else s
    | _ => s)

/-- The reference that was there is another one now: what was lent by way of it is not lent by this variable any more. -/
def over (x : Option Nat) (way : List Step) (ls : List Loan) : List Loan :=
  if way.contains .elem then ls else
  ls.filter fun l => !(some l.x == x && way.isPrefixOf l.way && (l.way.drop way.length).contains .deref)

def forget (A : Ctx) (x : Option Nat) (way : List Step) : Ctx :=
  A.map fun (t, s) => (t, match s with
    | .has rs ls => .has rs (over x way ls)
    | _ => s)

/-! ## What gives a value -/

structure Given where
  ty : Ty
  rs : List Root
  ls : List Loan
  A : Ctx

def setSt (A : Ctx) (x : Nat) (s : St) : Ctx :=
  match A[x]? with
  | some (t, _) => A.set x (t, s)
  | none => A

/-- Nobody has to clean up this variable when it ends. -/
def done (p : Ty × St) : Bool := !p.1.owns || p.2 == .empty

/-- The variable is of a type with an owner. -/
def owned (A : Ctx) (x : Nat) : Bool := (A[x]?).any (·.1.owns)

/-- It is given away, and one of these looks into it: that one would look where nothing is any more. -/
def lost (A : Ctx) (ls : List Loan) (x : Nat) : Bool := owned A x && ls.any fun l => l.x == x && !l.way.contains .deref

/-- The value of a variable: a copy, or the variable is gone. -/
def take (strict : Bool) (A : Ctx) (x : Nat) : Option Given := do
  let (t, s) ← A[x]?
  match s with
  | .has rs ls => if lost A ls x then none else some ⟨t, ofVal t rs, ls,
      if t.again then touch strict A (some x) [] false true
      else if strict then setSt (touch strict A (some x) [] true true) x .empty else A⟩
  | _ => none

/-- What is known of a part of type `t`, when that is known of the whole. A part with no references in it can be used in any case. -/
def St.part (t : Ty) : St → St
  | .has rs ls => if t.plain then .has [] [] else .has (ofVal t rs) ls
  | .gone => if t.plain then .has [] [] else .gone
  | .empty => .empty

/-- A variable is given away to be taken apart: that can be done also when what it looks at is gone. -/
def halve (strict : Bool) (A : Ctx) (x : Nat) (s t : Ty) : Option (Ctx × St × St) := do
  let (_, q) ← A[x]?
  match q with
  | .has .. => do
    let g ← take strict A x
    some (g.A, (St.has g.rs g.ls).part s, (St.has g.rs g.ls).part t)
  | .gone => some (setSt (touch strict A (some x) [] true true) x .empty, St.gone.part s, St.gone.part t)
  | .empty => none

def takes (strict : Bool) (A : Ctx) : List Nat → Option (List (Ty × List Root × List Loan) × Ctx)
  | [] => some ([], A)
  | x :: xs => do
    let g ← take strict A x
    if xs.any (lost A g.ls) then none else
    let (l, A) ← takes strict g.A xs
    some ((g.ty, g.rs, g.ls) :: l, A)

/-- Two numbers of a type. -/
def nums (strict : Bool) (A : Ctx) (xs : List Nat) : Ctx := xs.foldl (fun A x => touch strict A (some x) [] false true) A

def tyAt (A : Ctx) (x : Nat) : Option Ty :=
  match A[x]? with
  | some (t, .has ..) => some t
  | _ => none

/-- These roots can be kept in such a place: `par` and `past` only what was there already, and what stays anyway. -/
def canKeep (stores : Nat → Bool) (rs : List Root) (r : Root) : Bool :=
  !r.deep || !r.w || match r.at_ with
    | .loc _ => true
    | .par p | .past p => stores p && rs.all fun s => s.at_ == .past p || s == ⟨.stat, false, false⟩
    | .stat => rs.all (·.at_ == .stat)

def addTo (rs : List Root) (ls : List Loan) (to : List Root) (A : Ctx) : Ctx :=
  A.mapIdx fun y (t, s) => (t, match s with
    | .has qs ks => if to.contains ⟨.loc y, true, true⟩ then .has (qs ++ rs.filter (!qs.contains ·)) (ks ++ ls.filter (!ks.contains ·)) else s
    | _ => s)

/-- A value is put into a place. `more`: what was there stays, as with `push`. -/
def put (strict : Bool) (stores : Nat → Bool) (A : Ctx) (i : PI) (p : Place) (g : Given) (deep more : Bool) : Option Ctx :=
  if g.ty ≠ i.ty ∨ !i.w then none else
  -- What is put there must not look at what is there now.
  if strict && !g.ty.plain && g.ls.any (fun l => some l.x == i.x && meets deep l.way i.way) then none else
  let A := touch strict A i.x i.way true deep
  let A := if more then A else forget A i.x i.way
  let ls := if more then g.ls else over i.x i.way g.ls
  match p with
  | .var x => some (setSt A x (.has g.rs ls))
  | _ =>
    if g.ty.plain then some A
    else if i.rs.all (canKeep stores g.rs) then some (addTo g.rs ls i.rs A) else none

/-! ## Calls -/

def sub (a b : List Root) : Bool := a.all (b.contains ·)

/-- They lead nowhere that the second do not say. -/
def within (a b : List Root) : Bool := a.all fun r => b.any fun q => q.at_ == r.at_ && (q.deep || !r.deep) && (q.w || !r.w)

def union (a b : List Root) : List Root := b ++ a.filter (!b.contains ·)

/-- All that lies behind these roots, as long as it takes: that it is all is asked afterwards. -/
def behind (A : Ctx) : Nat → List Root → Option (List Root)
  | 0, b => some b
  | n + 1, b => do
    let c ← conts A b
    if within c b then some b else behind A n (union c b)

structure Arg where
  ty : Ty
  /-- where it leads -/
  D : List Root
  /-- what lies behind that -/
  B : List Root
  ls : List Loan
  /-- those of what can be found there -/
  ks : List Loan

def argOf (A : Ctx) (a : Ty × List Root × List Loan) : Option Arg := do
  if !a.1.deep then some ⟨a.1, a.2.1, [], a.2.2, []⟩ else
  let b ← conts A a.2.1
  let b ← behind A (A.length + 8) (union b [⟨.stat, false, false⟩])
  let ks := loansAt A (a.2.1 ++ b)
  some ⟨a.1, a.2.1, b, a.2.2 ++ ks, ks⟩

/-- Who is called can put what lies behind this argument where it leads. A closure does not do that with all that it has, but with
each of the variables by itself: so for each of them there is an argument more (`each`). -/
def Arg.puts (a : Arg) : Bool := a.ty.stores && !a.ty.isFn

/-- What `par` and the global variables lead to was seen to when that was given. -/
def each (l : List (Ty × List Root × List Loan)) : List (Ty × List Root × List Loan) := l.flatMap fun a =>
  if a.1.isFn then (a.2.1.filter fun r => r.deep && r.w && match r.at_ with | .loc _ | .past _ => true | _ => false).map fun r => (.ref true a.1, [r], a.2.2) else []

/-- What the function that is called may have put there. -/
def after (args : List Arg) (A : Ctx) : Ctx :=
  args.foldl (fun A a => if a.puts then addTo a.B a.ks (a.D ++ a.B) A else A) A

/-- Where an argument leads there are values, and a deep root of it leads only to what the argument says. -/
def closed (A : Ctx) (a : Arg) : Bool :=
  filled A (a.D ++ a.B) && (!a.ty.deep || a.B.contains ⟨.stat, false, false⟩ && (loansAt A (a.D ++ a.B)).all (a.ks.contains ·) && match conts A (a.D ++ a.B) with
    | some c => within c a.B
    | none => false)

def argsOf (A : Ctx) : List (Ty × List Root × List Loan) → Option (List Arg)
  | [] => some []
  | a :: l => do
    let x ← argOf A a
    let xs ← argsOf A l
    some (x :: xs)

def callOf (stores : Nat → Bool) (A : Ctx) (F : Fn) (l : List (Ty × List Root × List Loan)) : Option Given := do
  let args ← argsOf A l
  let more ← argsOf A (each l)
  let A' := after (args ++ more) A
  if args.map (·.ty) = F.params
    ∧ (args ++ more).all (closed A')
    ∧ (args ++ more).all (fun a => !a.puts || (a.D ++ a.B).all (canKeep stores a.B))
  then
    let from_ := (args.zipIdx.filter fun a => F.src.contains a.2).map (·.1)
    some ⟨F.ret, ofVal F.ret (⟨.stat, true, true⟩ :: from_.flatMap fun a => a.D ++ a.B), from_.flatMap (·.ls), A'⟩
  else none

/-! ## Expressions -/

/-- The loans of who looks at the place. -/
def loanOf (i : PI) (m : Bool) : List Loan :=
  (match i.x with | some x => if i.free then [] else [⟨x, i.way, m⟩] | none => []) ++ i.ls

def exp (strict : Bool) (stores : Nat → Bool) (P : Prog) (A : Ctx) : Exp → Option Given
  | .lit t n => match t with
    | .int s b => if InRange s b n then some ⟨t, [], [], A⟩ else none
    | .bool => if n = 0 ∨ n = 1 then some ⟨t, [], [], A⟩ else none
    | _ => none
  | .unit => some ⟨.unit, [], [], A⟩
  | .ask t => match t with
    | .int .. => some ⟨t, [], [], A⟩
    | _ => none
  | .start t => if t.starts then some ⟨t, [], [], A⟩ else none
  | .op s b o x y => do
    let t ← tyAt A x
    let u ← tyAt A y
    let A := nums strict A [x, y]
    let r : Ty := if o.isCmp then .bool else .int s b
    if t = .int s b ∧ (u = t ∨ u = .int false 8 ∧ (o = .shl ∨ o = .shr)) then some ⟨r, [], [], A⟩
    else if t = .bool ∧ u = .bool ∧ (o = .eq ∨ o = .ne) then some ⟨r, [], [], A⟩
    else none
  | .conv t x => do
    let u ← tyAt A x
    match u, t with
    | .int .., .int .. | .bool, .int .. => some ⟨t, [], [], nums strict A [x]⟩
    | _, _ => none
  | .get p => do
    match p with
    | .var x => take strict A x
    | _ => do
      let i ← place P A p
      let rs ← valueOf A i
      let ls := if i.ty.plain then [] else loansAt A i.rs
      if i.ty.copy || i.w && !strict && !i.ty.owns then some ⟨i.ty, rs, ls, touch strict (nums strict A p.nums) i.x i.way false true⟩ else
      -- A field of a variable: then the rest of it is gone too.
      match i.x with
      | some x => if i.w && i.way.all Step.isFld && !owned A x && !i.ty.owns then some ⟨i.ty, rs, ls, setSt (touch strict A i.x i.way true true) x .empty⟩ else none
      | none => none
  | .swap p x => do
    let g ← take strict A x
    let i ← place P g.A p
    let rs ← valueOf g.A i
    let ls := if i.ty.plain then [] else loansAt g.A i.rs
    if strict && ls.any (fun l => some l.x == i.x && meets true l.way i.way) then none else
    let A ← put strict stores (nums strict g.A p.nums) i p g true false
    some ⟨i.ty, rs, ls, A⟩
  | .lend m p => do
    let i ← place P A p
    if m && !i.w || !i.lends then none else
    some ⟨.ref m i.ty, ofVal (.ref m i.ty) i.rs, loanOf i m, touch strict (nums strict A p.nums) i.x i.way m true⟩
  | .cutA m p n lo hi => do
    let i ← place P A p
    if m && !i.w || !i.lends || !isInt A lo || !isInt A hi then none else
    match i.ty with
    | .arr k t => if k = n ∧ n < 2 ^ sizeBits then some ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, touch strict (nums strict A (p.nums ++ [lo, hi])) i.x i.way m true⟩ else none
    | _ => none
  | .cutS m p lo hi => do
    let i ← sliceAt P A p
    if m && !i.w || !isInt A lo || !isInt A hi then none else
    some ⟨.slice m i.ty, ofVal (.slice m i.ty) i.rs, loanOf i m, touch strict (nums strict A (p.nums ++ [lo, hi])) i.x i.way m true⟩
  | .cutL m p lo hi => do
    let i ← place P A p
    if m && !i.w || !isInt A lo || !isInt A hi || !filled A i.rs then none else
    match i.ty with
    | .list n t => if n < 2 ^ sizeBits ∧ { i with shut := i.shut || !t.nums }.lends then some ⟨.slice m t, ofVal (.slice m t) i.rs, loanOf i m, touch strict (nums strict A (p.nums ++ [lo, hi])) i.x i.way m true⟩ else none
    | _ => none
  | .count p => do
    let i ← place P A p
    match i.ty with
    | .list n _ => if filled A i.rs ∧ n < 2 ^ sizeBits then some ⟨.int false sizeBits, [], [], touch strict (nums strict A p.nums) i.x i.way false false⟩ else none
    | _ => none
  | .push p x => do
    let g ← take strict A x
    let i ← place P g.A p
    if !filled g.A i.rs then none else
    match i.ty with
    | .list _ t => if t.owns then none else do
      let A ← put strict stores (nums strict g.A p.nums) { i with ty := t } (.ent p x) g false true
      some ⟨.bool, [], [], A⟩
    | _ => none
  | .last p => do
    let i ← place P A p
    if !i.w || !filled A i.rs then none else
    match i.ty with
    | .list _ t => if t.owns then none else do
      let rs ← valueOf A { i with ty := t, rs := ofPlace t i.rs }
      let ls := if t.plain then [] else loansAt A (ofPlace t i.rs)
      if strict && ls.any (fun l => some l.x == i.x && meets true l.way i.way) then none else
      let B ← put strict stores (nums strict A p.nums) { i with ty := .unit } (.ent p 0) ⟨.unit, [], [], A⟩ true true
      some ⟨t, rs, ls, B⟩
    | _ => none
  | .len p => do
    let i ← place P A p
    match i.ty with
    | .slice .. => if filled A i.rs then some ⟨.int false sizeBits, [], [], touch strict (nums strict A p.nums) i.x i.way false false⟩ else none
    | _ => none
  | .new n j x => do
    let g ← take strict A x
    let t ← P.content n j
    -- Nodes stay: so what is kept there has to. And nobody cleans them up.
    if g.ty = t ∧ (t.plain ∨ g.rs.all (·.at_ == .stat)) ∧ !t.owns then some ⟨.node n, [], [], g.A⟩ else none
  | .same x y => do
    let t ← tyAt A x
    let u ← tyAt A y
    match t, u with
    | .node n, .node m => if n = m then some ⟨.bool, [], [], nums strict A [x, y]⟩ else none
    | _, _ => none
  | .mk x y => do
    let a ← take strict A x
    let b ← take strict a.A y
    if lost A a.ls y then none else
    some ⟨.pair a.ty b.ty, ofVal (.pair a.ty b.ty) (a.rs ++ b.rs), a.ls ++ b.ls, b.A⟩
  | .inj t j x => do
    let g ← take strict A x
    if t.variant j = some g.ty then some ⟨t, ofVal t g.rs, g.ls, g.A⟩ else none
  | .is p j => do
    let i ← place P A p
    let _ ← i.ty.variant j
    if filled A i.rs then some ⟨.bool, [], [], touch strict (nums strict A p.nums) i.x i.way false false⟩ else none
  | .own n x => do
    let g ← take strict A x
    some ⟨.own n g.ty, g.rs, g.ls, g.A⟩
  | .apart n x => do
    let g ← take strict A x
    match g.ty with
    | .own m t => if m = n then some ⟨t, g.rs, g.ls, g.A⟩ else none
    | _ => none
  | .call f xs => do
    let F ← P.fns[f]?
    let (l, A) ← takes strict A xs
    callOf stores A F l
  | .fn k n f t x => do
    let g ← take strict A x
    if g.ty = t ∧ P.fits f t n ∧ t.caught ∧ !t.owns ∧ (k ∨ t.plain) then some ⟨.fn k n, ofVal (.fn k n) g.rs, g.ls, g.A⟩ else none
  | .via x xs => do
    -- Nothing is read but the type: whoever is called has what the closure has, and may be called again and again.
    let (t, _) ← A[x]?
    match t with
    | .fn k n => do
      let S ← P.sigs[n]?
      let (l, A) ← takes strict A (x :: xs)
      callOf stores A ⟨.fn k n :: S.params, S.ret, S.src, .skip⟩ l
    | _ => none
where
  sliceAt (P : Prog) (A : Ctx) (p : Place) : Option PI := do
    let i ← place P A p
    match i.ty with
    | .slice m t => do
      let rs ← conts A i.rs
      some ⟨t, ofPlace t rs, i.w && m, i.x, i.way ++ [.deref], i.ls ++ loansAt A i.rs, i.free || !m, false⟩
    | _ => none

/-! ## Statements -/

/-- What is known at each way out; `none`: nothing gets there. -/
structure Out where
  next : Option Ctx
  brk : Option Ctx := none
  cont : Option Ctx := none

def popSt (k : Nat) : St → St
  | .has rs ls => if rs.any (·.at_ == .loc k) then .gone else .has rs (ls.filter (·.x != k))
  | s => s

/-- The last variable ends: who looks at it is gone. What has an owner was given away before, as cleaning it up is a use of it. -/
def pop (A : Ctx) : Ctx := (A.take (A.length - 1)).map fun p => (p.1, popSt (A.length - 1) p.2)

/-- Nobody has to clean up the last variable. -/
def ends (A : Ctx) : Bool := (A.drop (A.length - 1)).all done

def joinSt : St → St → St
  | .empty, _ | _, .empty => .empty
  | .gone, _ | _, .gone => .gone
  | .has a k, .has b l => .has (union b a) (k ++ l.filter (!k.contains ·))

def joinCtx (A B : Ctx) : Ctx := List.zipWith (fun a b => (a.1, joinSt a.2 b.2)) A B

def joinO : Option Ctx → Option Ctx → Option Ctx
  | none, b => b
  | a, none => a
  | some a, some b => some (joinCtx a b)

/-- What the second knows is right wherever the first is. (`leCtx`: what has an owner is not forgotten.) -/
def leSt : St → St → Bool
  | _, .empty => true
  | .empty, _ => false
  | _, .gone => true
  | .gone, _ => false
  | .has a k, .has b l => sub a b && k.all (l.contains ·)

def leCtx : Ctx → Ctx → Bool
  | [], [] => true
  | a :: A, b :: B => a.1 == b.1 && leSt a.2 b.2 && (b.2 != .empty || done a) && leCtx A B
  | _, _ => false

def leO (a : Option Ctx) (B : Ctx) : Bool := match a with | none => true | some A => leCtx A B

/-- Whoever comes by the first way finds right what the second says. -/
def covers (a b : Option Ctx) : Bool :=
  match a, b with
  | none, _ => true
  | some A, some B => leCtx A B
  | some _, none => false

/-- Two ways that meet. That what comes out is right for both is asked, not taken from how it is made. -/
def Out.join (a b : Out) (next : Option Ctx) : Option Out :=
  let r : Out := ⟨next, joinO a.brk b.brk, joinO a.cont b.cont⟩
  if covers a.brk r.brk && covers b.brk r.brk && covers a.cont r.cont && covers b.cont r.cont then some r else none

/-- The last variable ends, on every way out. -/
def Out.pop (o : Out) : Option Out :=
  if o.next.all ends && o.brk.all ends && o.cont.all ends then some ⟨o.next.map KuCore.pop, o.brk.map KuCore.pop, o.cont.map KuCore.pop⟩ else none

/-- What holds at the head of a loop in every turn. -/
def turns (body : Ctx → Option Out) : Nat → Ctx → Option (Ctx × Out)
  | 0, _ => none
  | n + 1, I => do
    let o ← body I
    if leO o.next I && leO o.cont I then some (I, o) else
    match joinO (some I) (joinO o.next o.cont) with
    | some J => turns body n J
    | none => none

/-- What lies behind parameter `p` can be put where that leads, if anything can. Of a closure nobody knows which of its variables that is. -/
def Fn.stores (F : Fn) (p : Nat) : Bool := !(F.params[p]?).any Ty.isFn

/-- It is a variable, and nothing is there. -/
def vacant (A : Ctx) : Place → Bool
  | .var x => (A[x]?).any (·.2 == .empty)
  | _ => false

/-- What a name for what the variant holds is, which has type `u`. `N`: before the enum is looked at, `B`: after that. Rule 3 holds
here, too. -/
def held (strict : Bool) (A : Ctx) (i : PI) (u : Ty) (how : Option Bool) (N B : Ctx) : Option Given :=
  match how with
  | some m =>
    if m && !i.w || !(i.ty.loose && !i.shut || i.own) then none else
    some ⟨.ref m u, ofVal (.ref m u) (ofPlace u i.rs), loanOf i m, touch strict N i.x i.way m true⟩
  | none => do
    if u.isSlot then none else
    let vs ← valueOf A { i with ty := u }
    let ls := if u.plain then [] else loansAt A i.rs
    let whole := i.w && i.way.isEmpty
    -- Who takes the variant out of a variable with an owner has all of it, also where this variant has nothing to clean up.
    if u.copy && !(whole && i.ty.owns) then some ⟨u, vs, ls, B⟩ else
    match i.x with
    | some x => if i.w && i.way.all Step.isFld && (i.way.isEmpty || !owned A x && !u.owns) && !lost A ls x then some ⟨u, vs, ls, setSt (touch strict N i.x i.way true true) x .empty⟩ else none
    | none => none

/-- The same for the fields of a node: it stays the variant that it is, so a reference can be made whatever they hold (rule 4). -/
def seen (A : Ctx) (u : Ty) (how : Option Bool) (B : Ctx) : Option Given :=
  match how with
  | some m => some ⟨.ref m u, ofVal (.ref m u) (statPI u true).rs, [], B⟩
  | none => do
    let vs ← valueOf A (statPI u true)
    if u.copy then some ⟨u, vs, [], B⟩ else none

def stmt (strict : Bool) (P : Prog) (F : Fn) (A : Ctx) : Stmt → Option Out
  | .skip => some ⟨some A, none, none⟩
  | .seq a b => do
    let o ← stmt strict P F A a
    match o.next with
    | none => some o
    | some B => do
      let q ← stmt strict P F B b
      o.join q q.next
  | .decl t b => do
    if t.isSlot then none else
    let o ← stmt strict P F (A ++ [(t, .empty)]) b
    o.pop
  | .set p e => do
    let g ← exp strict F.stores P A e
    let i ← place P g.A p
    if i.ty.owns && !vacant g.A p then none else
    let A ← put strict F.stores (nums strict g.A p.nums) i p g false false
    some ⟨some A, none, none⟩
  | .ite x a b => do
    if tyAt A x ≠ some .bool then none else
    let A := nums strict A [x]
    let o ← stmt strict P F A a
    let q ← stmt strict P F A b
    let n := joinO o.next q.next
    if covers o.next n && covers q.next n then o.join q n else none
  | .case p j how a b => do
    let i ← place P A p
    let u ← i.ty.variant j
    if !filled A i.rs then none else
    let N := nums strict A p.nums
    let B := touch strict N i.x i.way false true
    let g ← held strict A i u how N B
    let o ← stmt strict P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a
    let o ← o.pop
    let q ← stmt strict P F B b
    let n := joinO o.next q.next
    if covers o.next n && covers q.next n then o.join q n else none
  | .look p j how a b => do
    let i ← place P A p
    match i.ty with
    | .node n => do
      let N ← P.nodes[n]?
      let u ← N.variants[j]?
      if !filled A i.rs || u.isSlot then none else
      let B := touch strict (nums strict A p.nums) i.x i.way false true
      let g ← seen A u how B
      let o ← stmt strict P F (g.A ++ [(g.ty, .has g.rs g.ls)]) a
      let o ← o.pop
      let q ← stmt strict P F B b
      let n := joinO o.next q.next
      if covers o.next n && covers q.next n then o.join q n else none
    | _ => none
  | .split x b => do
    let (q, _) ← A[x]?
    match q with
    | .pair s t =>
      if s.isSlot || t.isSlot then none else do
      let (A, u, v) ← halve strict A x s t
      let o ← stmt strict P F (A ++ [(s, u)] ++ [(t, v)]) b
      (← o.pop).pop
    | _ => none
  | .loop b => do
    let (I, o) ← turns (fun I => stmt strict P F I b) 64 A
    if leCtx A I then some ⟨o.brk, none, none⟩ else none
  | .brk => some ⟨none, some A, none⟩
  | .cont => some ⟨none, none, some A⟩
  | .ret x => do
    let g ← take strict A x
    if g.ty = F.ret ∧ g.rs.all (fun r => match r.at_ with | .par p | .past p => F.src.contains p | .stat => true | .loc _ => false) ∧ g.A.all done then some ⟨none, none, none⟩ else none
  | .stop => some ⟨none, none, none⟩

/-! ## The program -/

/-- What a function starts with. -/
def Fn.start (F : Fn) : Ctx := F.params.mapIdx fun i t => (t, .has (ofVal t [⟨.par i, true, true⟩]) [])

/-- Nothing else lies there when a function without a result ends by itself. -/
def fnOk (strict : Bool) (P : Prog) (F : Fn) : Bool :=
  F.params.all (!·.isSlot) &&
  match stmt strict P F F.start F.body with
  | some o => o.brk.isNone && o.cont.isNone && o.next.all (·.all done) && (o.next.isNone || F.ret == .unit)
  | none => false

/-- A first value of a global variable. -/
def initOk (P : Prog) : Ty → Val → Bool
  | .int s b, .num n => InRange s b n
  | .bool, .num n => n = 0 ∨ n = 1
  | .unit, .unit | .arr 0 _, .unit => true
  | .pair s t, .pair a b => initOk P s a && initOk P t b
  | .arr (n + 1) t, .pair a b => initOk P t a && initOk P (.arr n t) b
  | .list n t, .gap m u c => n = m && t = u && c
  | .list (n + 1) t, .pair a b => initOk P t a && initOk P (.list n t) b
  | .alt a b, .tag a' b' c v => a = a' && b = b' && initOk P (if c then b else a) v
  | .ref m t, .ref m' a => m == m' && match P.globs[a.obj]? with | some G => G.ty.sub a.way == some t && G.ty.solid a.way | none => false
  | .slice .., .nil => true
  | .fn k n, .fn f t v => !k && P.fits f t n && t.caught && !t.owns && t.plain && initOk P t v
  | .slice m t, .slice m' a n => m == m' && match P.globs[a.obj]? with
    | some G => G.ty.solid a.way && match G.ty.sub a.way with | some (.arr k u) => u = t ∧ n ≤ k ∧ n < 2 ^ sizeBits | _ => false
    | none => false
  | _, _ => false

def Prog.takenBy (P : Prog) (strict : Bool) : Bool :=
  P.globs.all (fun G => initOk P G.ty G.init) && P.fns.all (fnOk strict P)
    && match P.fns[P.main]? with | some F => F.params.isEmpty | none => false

/-- The rules take the program. -/
def Prog.taken (P : Prog) : Bool := P.takenBy true

end KuCore
