import Ku.Mean
import Ku.Library
import Ku.Num
/-! # Which programs are taken: the judge

Forward over the events of each function. At each event it is known of each variable whether it has a value (`Has`), where the
references in it lead (`loans`), which functions it may be, and for each mark who may lead to a node that was made since. What
breaks a loan makes its holder useless (`bad`) and says why; only its use is refused. So nothing has to be known of what comes later.
What a call does is in a table (`Sum`), which is made in rounds until nothing is new. The rules are R1 to R13 of `theorems-ja.md`. -/
namespace Ku.Judge
open Ku.Base (Do Part Make Step Root Place NumE Val Ev Who Prim Idx View Pick)
/-! ## What is known -/
/-- Where something lies. -/
inductive Loc
  | var (x : Nat)
  | glob (g : Nat)
  /-- where variable `x` of the caller, or from outside of the closure, leads; `d`: by so many references, 3 is all from there on -/
  | out (x d : Nat)
  /-- some node -/
  | node
  /-- a text: always there, never another one -/
  | text
  /-- where a pointer of the source leads: who follows one answers for it -/
  | raw
  deriving DecidableEq, Repr, Inhabited
/-- A step inside of it. Which element is not known; `cell`: one of a list whose elements are not numbers; `run`, only at the end:
some of those, which is where a slice of such a list leads. -/
inductive S
  | part (n : Nat) | elem | cell | run
  /-- `e`: which enum it is, and one more; 0: one of numbers, where something is there whatever variant it is -/
  | in_ (e tag n : Nat)
  deriving DecidableEq, Repr
/-- One way after the other. An element of a slice of a list is one of the list. -/
def S.join : List S → List S → List S
  | [.run], .elem :: r => .cell :: r
  | a :: l, b => a :: S.join l b
  | [], b => b
structure Loan where
  loc : Loc
  way : List S := []
  /-- it may write -/
  w : Bool := false
  /-- it was taken out of a global variable or a node: nobody follows whether the value stays the same -/
  far : Bool := false
  /-- the variables by which it was made: what is done by way of those does not disturb them -/
  by_ : List Nat := []
  deriving DecidableEq, Repr, Inhabited
/-- Stands for the mark that parameter `x` leads to. -/
def BEHIND (x : Nat) := 2000000 + x
/-- The name of the mark that lies there. -/
def Loc.mark : Loc → Option Nat | .var x => some x | .out x 1 => some (BEHIND x) | _ => none
def loan (l : Loc) (w : Bool) : Loan := { loc := l, w }
/-- Stands for the functions that lie where parameter `x` leads, however far (in `gets`). -/
def FUNS (x : Nat) := 6000000 + x
/-- An arena: which variable, and which end. -/
abbrev Arena := Loc × Nat
inductive Has
  | none | full
  /-- on some ways -/
  | maybe
  | bad (why : String)
  deriving DecidableEq, Repr, Inhabited
structure VF where
  has : Has := .none
  loans : List Loan := []
  codes : List Nat := []
  /-- nothing in it has to be cleaned up: it is a variant without an owner -/
  free : Bool := false
  deriving DecidableEq, Repr, Inhabited
/-- A mark that is held. -/
structure MF where
  var : Nat
  arenas : List Arena
  /-- who may lead to a node that was made since; `node`: a node that was there before -/
  young : List Loc := []
  /-- variables that lead only to such nodes themselves, or to none; `GLOB` of a global one -/
  sure : List Nat := []
  /-- the parameters that it may have come by -/
  of : List Nat := []
  deriving DecidableEq, Repr, Inhabited
def GLOB (g : Nat) : Nat := 5000000 + g
/-- Stands for a mark that was made where the function begins: who is young by it leads to a node that was made here. -/
def START := 1000002
/-- The same for the nodes of one arena only, or of one that nobody knows. -/
def startOf : List Arena → Nat
  | [] => 3000000
  | (l, t) :: _ => 3000001 + ((match l with | .glob g => g * 4 | .out x d => (x * 4 + min d 3) * 4 + 1 | .var x => x * 4 + 2 | _ => 3) * 1024 + t % 1024)
def isClass (m : Nat) : Bool := m ≥ 3000000
/-- One that somebody holds. -/
def isHeld (m : Nat) : Bool := m != START && !isClass m
structure Fact where
  vs : Array VF
  /-- what was put where the caller's references lead -/
  outs : List (Loc × VF) := []
  marks : List MF := []
  asked : Option (Place × List Nat × List Loc) := .none
  last : List Arena := []
  /-- the variable that got this number just now -/
  lit : Option (Nat × Int) := .none
  /-- if this variable is not 0, these have a value; nothing: it is 0 -/
  flags : List (Nat × Option (List Nat)) := []
  /-- the place behind the last one of this list was filled just now -/
  more : Option Place := .none
  /-- what is known of numbers -/
  nums : Num.State := {}
  /-- where something may lead to a node that is gone: it gets another value before it is looked at -/
  stale : List Loc := []
  /-- global variables that got another value since the function began -/
  fresh : List Nat := []
  /-- an arena began again: all nodes that were there before the function are gone -/
  old : Bool := false
  /-- places behind the parameters that got another value since the function began -/
  renew : List Loc := []
  deriving Inhabited
/-- What a function does that its caller can see. -/
structure Sum where
  /-- what is changed; whether something in it may be of another shape then -/
  writes : List (Loc × List S × List Nat) := []
  touch : List Loc := []
  past : List Loc := []
  /-- where it has a reference to something in an enum, or in a list that is no list of numbers -/
  inner : List (Loc × Nat) := []
  stores : List (Loc × Loan) := []
  /-- functions that are put there -/
  funs : List (Loc × Nat) := []
  /-- its result; `.node` in `from_`: a node that lay somewhere -/
  res : VF := {}
  from_ : List Loc := []
  /-- the result itself may be a node that was there before, and not only something in it -/
  older : Bool := false
  /-- nodes that were made here: who leads to them at the end (nobody: the result), and of which arena they are, if that is known.
  `out p 1` for a parameter that is a `Shared`: the node that it leads to -/
  made : List (Option Loc × List Arena) := []
  /-- where a node was put that was there before; which one is not known -/
  olds : List Loc := []
  /-- all arenas that nodes were made in -/
  rooms : List Arena := []
  /-- it writes an arena as a whole: that may give all its memory again -/
  anew : Bool := false
  /-- parameters that are called -/
  calls : List Nat := []
  /-- marks that it got and gives back; those that are in the result; and one made here -/
  backs : List Nat := []
  keeps : List Nat := []
  /-- where a mark lies that is another one afterwards -/
  swaps : List Loc := []
  /-- where one lies at the end that a parameter brought -/
  puts : List (Loc × Nat) := []
  mark : Option (List Arena) := .none
  last : List Arena := []
  /-- on some way no memory is given -/
  idle : Bool := false
  comes : Bool := false
  /-- global variables that it looks at as they were before; those that have another value at the end; what is stale then -/
  needs : List Nat := []
  sets : List Nat := []
  leaves : List Loc := []
  deriving DecidableEq, Repr, Inhabited
/-- What it looks at, and where that leads that it gives back or puts somewhere. -/
def Sum.uses (s : Sum) : List Loc := s.touch ++ ((((s.stores.map (·.2)) ++ s.res.loans).map (·.loc)).filter fun l => (match l with | .out .. => true | _ => false) && !s.touch.contains l).eraseDups
/-- Without what a function does by calling one of its parameters (`p`): that is told where the parameter was given, with the
places that are really meant (`follow`). Which nodes go there has to be told here too: they may be what the closure gets. -/
def Sum.less (p : Nat → Bool) (s : Sum) : Sum :=
  let ok : Loc → Bool := fun | .out x _ => !p x | _ => true
  { s with
    writes := s.writes.filter fun a => ok a.1
    inner := s.inner.filter fun a => ok a.1
    stores := s.stores.filter fun a => ok a.1
    funs := s.funs.filter fun a => ok a.1 }
/-! ## Joining -/
def un [BEq α] (a b : List α) : List α := b.foldl (fun a x => if a.contains x then a else a ++ [x]) a
def Has.join : Has → Has → Has
  | .bad w, _ | _, .bad w => .bad w
  | .none, .none => .none | .full, .full => .full | _, _ => .maybe
def VF.join (a b : VF) : VF := ⟨a.has.join b.has, un a.loans b.loans, un a.codes b.codes, (a.free || a.has == .none) && (b.free || b.has == .none)⟩
/-- One of these. Nothing means that nobody knows, and so it stays. -/
def oneOf (a b : List Arena) : List Arena := if a.isEmpty || b.isEmpty then [] else un a b
def MF.join (a b : MF) : MF := ⟨a.var, oneOf a.arenas b.arenas, un a.young b.young, a.sure.filter b.sure.contains, un a.of b.of⟩
def joinKey [BEq κ] (f : α → α → α) (a b : List (κ × α)) : List (κ × α) := b.foldl (fun a (k, x) => if a.any (·.1 == k) then a.map fun (l, y) => if l == k then (l, f y x) else (l, y) else a ++ [(k, x)]) a
/-- What this variable says of others if it is not 0. One without a value is never asked. -/
def Fact.flag (f : Fact) (x : Nat) : Option (Option (List Nat)) := if (f.vs.getD x {}).has == .none then some none else f.flags.lookup x
def Fact.join (a b : Fact) : Fact :=
  { stale := un a.stale b.stale, old := a.old || b.old, renew := a.renew.filter b.renew.contains, fresh := a.fresh.filter b.fresh.contains, vs := a.vs.zipWith VF.join b.vs, outs := joinKey VF.join a.outs b.outs,
    -- One that is held on one way only leaves what it knows of the others as it is.
    marks := (joinKey MF.join (a.marks.map fun m => (m.var, m)) (b.marks.map fun m => (m.var, m))).map (·.2),
    nums := a.nums.join b.nums, asked := if a.asked == b.asked then a.asked else .none, more := if a.more == b.more then a.more else .none, last := oneOf a.last b.last,
    flags := (un (a.flags.map (·.1)) (b.flags.map (·.1))).filterMap fun x => match b.flag x, a.flag x with
      | none, _ | _, none => none | some none, some l => some (x, l) | some m, some none => some (x, m) | some (some m), some (some l) => some (x, some (l.filter m.contains)) }
/-- Nothing in `b` that is not in `a`. -/
def Fact.has (a b : Fact) : Bool :=
  let s (x y : VF) := x.has.join y.has == x.has && y.loans.all x.loans.contains && y.codes.all x.codes.contains && (!x.free || y.free || y.has == .none)
  (Array.range b.vs.size).all (fun i => s (a.vs.getD i {}) (b.vs.getD i {})) && b.outs.all (fun (l, v) => a.outs.any fun (k, u) => k == l && s u v)
    && b.marks.all (fun m => a.marks.any fun n => n.var == m.var && (n.arenas.isEmpty || !m.arenas.isEmpty && m.arenas.all n.arenas.contains) && m.young.all n.young.contains && n.sure.all m.sure.contains && m.of.all n.of.contains)
    && b.stale.all a.stale.contains && (a.old || !b.old) && a.renew.all b.renew.contains && a.fresh.all b.fresh.contains && a.nums.has b.nums && (a.asked.isNone || a.asked == b.asked) && (a.more.isNone || a.more == b.more) && (a.last.isEmpty || !b.last.isEmpty && b.last.all a.last.contains)
    && a.flags.all fun (x, l) => match b.flag x, l with | none, _ => false | some none, _ => true | some (some _), none => false | some (some m), some l => l.all m.contains
def Sum.join (a b : Sum) : Sum :=
  { writes := un a.writes b.writes, touch := un a.touch b.touch, past := un a.past b.past, inner := un a.inner b.inner, stores := un a.stores b.stores, funs := un a.funs b.funs, res := { a.res.join b.res with has := .full }, from_ := un a.from_ b.from_, made := un a.made b.made, olds := un a.olds b.olds, rooms := un a.rooms b.rooms, anew := a.anew || b.anew,
    older := a.older || b.older, calls := un a.calls b.calls, backs := un a.backs b.backs, keeps := un a.keeps b.keeps, swaps := un a.swaps b.swaps, puts := un a.puts b.puts, last := un a.last b.last, idle := a.idle || b.idle, comes := a.comes || b.comes,
    needs := un a.needs b.needs, leaves := un a.leaves b.leaves, sets := if !a.comes then b.sets else if !b.comes then a.sets else a.sets.filter b.sets.contains,
    mark := match a.mark, b.mark with | some x, some y => some (oneOf x y) | x, none => x | none, y => y }
/-! ## The program -/
structure FunI where
  name : String
  evs : Array Mean.Node
  types : Array Ty
  /-- which variables are its own: they end with it -/
  mine : Array Bool
  params : List Nat
  names : Array String := #[]
  /-- all that leads somewhere in these variables is a pointer of the source -/
  ptrs : Array Bool := #[]
  /-- it has no name in the source -/
  hidden : Array Bool := #[]
  /-- of a closure: the variables outside that it uses -/
  caught : List Nat := []
  prim : Prim := .no
  sig : Option Sig := .none
  /-- what is cleaned up behind each event, if that was decided by somebody else -/
  gone : Option (Array (List (Nat × Bool))) := .none
  deriving Inhabited
structure Tables where
  sums : Array Sum
  globs : Array VF
  nodes : VF := {}
  /-- which functions get to a parameter -/
  gets : Array (List (Nat × List Nat))
  /-- what is known of the numbers that each function gets; nothing yet if nobody calls it -/
  given : Array (Option (List (Nat × Option Num.Span))) := #[]
structure Opt where
  /-- R5: refuse a node of the time of a mark where it is put into a global variable or an older node, not where the mark goes -/
  atStore : Bool := false
  /-- R5: what may lead to a node that went with a mark is refused only where it is looked at -/
  atUse : Bool := false
  /-- the numbers are looked at later -/
  later : Bool := true
  /-- says what was known -/
  tell : Bool := false
  /-- only for trying: what a mark leaves behind is looked at in this function only -/
  just : String := ""
  /-- only for trying: numbers are not looked at -/
  skip : Bool := false
  deriving Inhabited
structure Cx where
  D : Defs
  fs : Array FunI
  /-- the number of a function of the source -/
  code : Nat → Nat
  t : Tables
  me : Nat
  f : FunI
  o : Opt := {}
  /-- numbers are asked for: that is done when the rest is known -/
  nums : Bool := false
structure W where
  /-- one of several functions is called: which one is not known -/
  many_ : Bool := false
  f : Fact
  sum : Sum := {}
  errs : List String := []
  globs : List (Nat × VF) := []
  nodes : VF := {}
  gets : List (Nat × Nat × List Nat) := []
  gone : List (Nat × Bool) := []
  /-- who is called with which numbers; nothing: with any -/
  gives : List (Nat × List (Nat × Option Num.Span)) := []
  /-- each check: its event, whether it was left out, whether it may be -/
  checks : List (Nat × Bool × Bool) := []
  /-- nothing comes back from here -/
  ends : Bool := false
  /-- whose tables were asked -/
  asked : List Nat := []
  /-- how many variants the enum has that was asked last -/
  many : Nat := 0
  now : Nat := 0
  /-- a node that was there before was put into one that was made here -/
  mixed : Bool := false
  /-- what a call has got that goes on now -/
  held : List VF := []
  /-- the closure whose code runs meanwhile -/
  running : Option Nat := .none
  deriving Inhabited
abbrev J := ReaderT Cx (StateM W)
instance [Inhabited α] : Inhabited (J α) := ⟨fun _ s => (default, s)⟩
def err (s : String) : J Unit := modify fun w => { w with errs := un w.errs [s!"{s} #{w.now}"] }
def upd (g : Fact → Fact) : J Unit := modify fun w => { w with f := g w.f }
def tell (g : Sum → Sum) : J Unit := modify fun w => { w with sum := g w.sum }
def ty (x : Nat) : J Ty := return (← read).f.types.getD x .void
def vf (x : Nat) : J VF := return (← get).f.vs.getD x {}
def setV (x : Nat) (v : VF) : J Unit := upd fun f => { f with vs := f.vs.setIfInBounds x v }
/-- What the types say of numbers and of how many are in a slice. -/
def fullOf (types : Array Ty) : Num.Full
  | .var x => let t := types.getD x .void; if t.int then some t.range else none
  | .len x => match types.getD x .void with | .slice .. => some (0, 65535) | _ => none
def nums (g : Num.State → Num.State) : J Unit := do if (← read).nums then upd fun f => { f with nums := g f.nums }
/-- It is another number now: any that the type allows. -/
def Cx.loses (c : Cx) (x : Nat) (s : Num.State) : Num.State :=
  if c.nums then
    let full := fullOf c.f.types
    [Num.Key.var x, .len x].foldl (fun s k => match full k with | some a => { s with span := Num.put s.span k a } | none => s) (s.lose x)
  else s
def loses (x : Nat) : J Unit := do let c ← read; upd fun f => { f with nums := c.loses x f.nums }
/-- `x` gets this number, or a slice with so many; `was`: what was known before. -/
def counts (was : Num.State) (x : Nat) (e : NumE) : J Unit := do
  let full := fullOf (← read).f.types
  let k : Option Num.Key := match ← ty x with | .slice .. => some (.len x) | t => if t.int then some (.var x) else none
  if let some k := k then nums fun _ => Num.give full was k e
/-- A value without a name is asked for once: then nothing has to be known of it. -/
def used (x : Nat) : J Unit := do if x ≥ (← read).f.names.size then nums (·.lose x)
/-- The same number, or as many, as in `y`. -/
def countsAs (was : Num.State) (x y : Nat) : J Unit := do
  match ← ty x, ← ty y with
  | .slice .., .slice .. => counts was x (.len ⟨.var y, []⟩)
  | t, u => if t.int && u.int then counts was x (.at_ ⟨.var y, []⟩)
  used y
def mine (l : Loc) : J Bool := do match l with | .var x => return (← read).f.mine.getD x true | _ => return false
def ofD (g : Defs → α) : J α := return g (← read).D
/-! ## Types -/
def deref : Ty → Option (Ty × Bool) | .ptr t => some (t, true) | .slice t _ => some (t, true) | .lent t _ | .ref t => some (t, false) | _ => none
/-- A reference in it that is no `Shared`. -/
def views (D : Defs) (t : Ty) : Bool := D.some_ (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep t
def onwards (D : Defs) (t : Ty) : Bool := D.some_ (fun | .slice u _ | .lent u _ | .ptr u => views D u || D.some_ (fun | .ref _ => true | _ => false) Defs.deep u | .clo .. => true | _ => false) Defs.deep t
def shares (D : Defs) (t : Ty) : Bool := D.some_ (fun | .ref _ => true | _ => false) Defs.deep t
def fns (D : Defs) (t : Ty) : Bool := D.some_ (fun | .fn .. | .clo .. => true | _ => false) Defs.deep t
/-- All references in it write. -/
def writes (D : Defs) (t : Ty) : Bool := !D.some_ (fun | .slice _ false | .lent _ false => true | _ => false) Defs.deep t
/-- Another value of it may have another shape: the enums with something in them that is not all numbers. `CELLS`: a list of such. -/
def CELLS := 1000000
def turnsN (D : Defs) : Nat → Ty → List Nat
  -- only a type that contains itself gets here: anything may be in it
  | 0, _ => CELLS :: List.range D.enums.size
  | d + 1, t =>
    let own := match t with
      | .enum i a => if (D.variants i a).any (!·.isEmpty) && !(D.variants i a).flatten.all (D.numbers Defs.deep) then [i] else []
      | .list _ e => if D.numbers Defs.deep e then [] else [CELLS] | _ => []
    (own ++ ((D.inside t).map (turnsN D d)).flatten).eraseDups
def turns (D : Defs) (t : Ty) : List Nat := turnsN D Defs.deep t
/-- The marks in it, and the structs with a function that cleans them up. -/
def ownedN (D : Defs) : Nat → Ty → List Nat
  | 0, _ => List.range D.structs.size
  | d + 1, t => match t with
    | .struct i _ => if D.isOwn t then [i] else ((D.inside t).map (ownedN D d)).flatten.eraseDups
    | _ => ((D.inside t).map (ownedN D d)).flatten.eraseDups
def owned (D : Defs) (t : Ty) : List Nat := ownedN D Defs.deep t
def marky (D : Defs) (t : Ty) : Bool := D.some_ (fun t => (Mean.isMark D t).isSome) Defs.deep t
/-- There is always a mark in it, not only in some variants. -/
def holdsMark (D : Defs) : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, t => (Mean.isMark D t).isSome || match t with | .struct i a => (D.fields i a).any (holdsMark D d) | _ => false
/-- One can get from it to a node. -/
def toNode (D : Defs) : Nat → Ty → Bool
  | 0, _ => true
  | n + 1, t => match t with | .ref _ => true | .ptr u | .slice u _ | .lent u _ => toNode D n u | t => (D.inside t).any (toNode D n)
/-! ## Places -/
/-- Whether two ways into one thing can be told apart: otherwise the one is in the other, or it may be. -/
def meets : List S → List S → Bool
  | .part a :: r, .part b :: s => a == b && meets r s
  | .in_ _ t a :: r, .in_ _ u b :: s => (t != u || a == b) && meets r s
  | _ :: r, _ :: s => meets r s
  | _, _ => true
/-- One thing only, so ways into it can be compared. `types`: of the variables there. -/
def oneRef (types : Array Ty) : Loc → Bool
  | .var _ | .glob _ | .text => true
  | .out x 1 => match types.getD x .void with | .lent .. | .slice .. => true | _ => false
  | _ => false
/-- One thing only, so ways into it can be compared. -/
def Cx.exact (c : Cx) : Loc → Bool
  | .var _ | .glob _ | .text => true
  | .out x 1 => match c.f.types.getD x .void with | .lent .. | .slice .. => true | _ => false
  | _ => false
def exact (l : Loc) : J Bool := return (← read).exact l
/-- Where a closure leads that somebody else gave: what is done there is told where it was given. -/
def ofClo (l : Loc) : J Bool := do match l with | .out x _ => return (match ← ty x with | .clo .. => true | _ => false) | _ => return false
/-- `out z 1` for a parameter that is a `Shared` is a name for one node: any node may be that one. -/
def Cx.isNode (c : Cx) : Loc → Bool
  | .node => true
  | .out z 1 => let t := c.f.types.getD z .void; shares c.D t && !views c.D t
  | _ => false
def Cx.among (c : Cx) (l : List Loc) (a : Loc) : Bool := l.contains a || a == .node && l.any c.isNode
def passed (l : Loc) : J Unit := do
  let f := (← get).f
  if f.old then match l with
    | .out y d => if !(d == 2 && f.renew.contains (.out y 1)) then tell fun s => { s with past := un s.past [l] }
    | _ => pure ()
def stales (l : Loc) : J Unit := do
  passed l
  if (← read).among (← get).f.stale l then match l with
    | .glob g => err s!"R5 global {g} is looked at, and may lead to a node that went with a mark"
    | .node => err "R5 what an older node leads to may have gone with a mark"
    | .out y _ => err s!"R5 what {y} leads to may lead to a node that went with a mark"
    | _ => pure ()
  else if (← get).f.old then
    -- What lay there when the function began, and still does.
    let c ← read
    match l with
      | .glob g => if (c.t.globs.getD g {}).loans.any (·.loc == .node) && !(← get).f.fresh.contains g then err s!"R5 global {g} is looked at, and its node may have gone when an arena began again"
      | .out y d => if !(← get).f.renew.contains l && (let _ := d; toNode c.D 20 (c.f.types.getD y .void)) then err s!"R5 what {y} leads to is looked at, and its node may have gone when an arena began again"
      | _ => pure ()
/-- What it leads to is asked for. -/
def looks (l : Loc) : J Unit := do
  stales l
  if let .glob g := l then if !(← get).f.fresh.contains g then tell fun s => { s with needs := un s.needs [g] }
def touch (l : Loc) : J Unit := do
  if !(← mine l) && !(← ofClo l) then tell fun s => { s with touch := un s.touch [l] }
def usable (x : Nat) : J Unit := do match (← vf x).has with
  | .full => return
  | .none => err s!"R1 {x} has no value"
  | .maybe => err s!"R1 {x} may have no value"
  | .bad w => err s!"{w} ({x})"
/-- The functions that lie where `x` of the caller leads. -/
def behind (x : Nat) : J (List Nat) := do let c ← read; return ((c.t.gets.getD c.me []).lookup (FUNS x)).getD []
/-- What `l` leads to, and what that leads to, and so on: nothing in it leads out of it. `n`: so many times at most; there are only so
many places, so that is enough, and if it was not then nobody knows. -/
def onward (next : Loc → J (List Loc)) : Nat → List Loc → J (List Loc)
  | 0, _ => do err "nobody knows where that leads"; return []
  | n + 1, l => do
    let m := (← l.mapM next).foldl un l
    if m.all l.contains then return l else onward next n m
/-- How many places there are, at most. -/
def places : J Nat := do let c ← read; return 5 * ((← get).f.vs.size + c.f.types.size) + c.t.globs.size + 4
/-- What is known of what lies there. -/
def lies (l : Loc) : J (List VF) := do match l with
  | .var x => return [← vf x]
  | .glob g => return [(← read).t.globs.getD g {}]
  | .node => return [(← read).t.nodes]
  | .out x _ => return (← get).f.outs.filterMap fun (k, v) => match k with | .out y _ => if y == x then some v else none | _ => none
  | _ => return []
def behindAt (l : Loc) : J (List Nat) := match l with | .out x _ => behind x | _ => return []
/-- All functions that lie where these lead, however far. -/
def funsAt (l : List Loan) : J (List Nat) := do
  let r ← onward (fun a => do return (← lies a).flatMap fun v => v.loans.map (·.loc)) (← places) (un [] (l.map (·.loc)))
  let k ← r.mapM fun a => do
    return (← behindAt a) ++ (← lies a).flatMap (·.codes)
  return k.foldl un []
/-- Function `k` gets this in `x`. -/
def getsFuns (k x : Nat) (v : VF) : J Unit := do
  if !v.codes.isEmpty then modify fun w => { w with gets := w.gets ++ [(k, x, v.codes)] }
  let l ← funsAt v.loans
  if !l.isEmpty then modify fun w => { w with gets := w.gets ++ [(k, FUNS x, l)] }
/-- Where the references lead that lie there. -/
def inLoc (l : Loc) : J (List Loan × List Nat) := do
  touch l
  looks l
  match l with
  | .var x => usable x; let v ← vf x; return (v.loans, v.codes)
  | .glob g => let v := (← read).t.globs.getD g {}; return (v.loans.map ({ · with far := true }), v.codes)
  | .out x d =>
    let vs := ((← get).f.outs.filter (·.1 == l)).map (·.2)
    vs.forM fun v => match v.has with | .bad w => err s!"{w} (what {x} leads to)" | _ => pure ()
    return (vs.foldl (fun l v => un l v.loans) [loan (.out x (min (d + 1) 3)) true], un (vs.flatMap (·.codes)) (← behind x))
  | .node => let v := (← read).t.nodes; return (v.loans.map ({ · with far := true }), v.codes)
  | .text => return ([], [])
  | .raw => return ([loan (.raw) (true)], [])
/-! ## What breaks a loan -/
def insides (l : List S) : List Nat := l.filterMap fun | .in_ e _ _ => if e = 0 then none else some (e - 1) | .cell | .run => some CELLS | _ => none
inductive Hit | read | value
  /-- these enums may be another variant then -/
  | turn (es : List Nat)
  | gone
  deriving DecidableEq
def Hit.of (es : List Nat) : Hit := if es.isEmpty then .value else .turn es
def Cx.hits (c : Cx) (a : Loan) (how : Hit) (quiet : Bool) (l : Loan) : Option String :=
  if l.loc != a.loc || l.loc == .text || l.loc == .raw then none else
  let e := c.exact l.loc
  if e && !meets l.way a.way then none else
  let below := if e then l.way.drop a.way.length else l.way
  let inner := match how with
    | .turn es => (insides below).any es.contains
    | _ => false
  if how == .gone then some "R3 what it leads to is gone" else
  if inner then some "R4 what it leads to is something else now" else
  -- A node may get another value while it is looked at.
  if l.loc == .node || l.far || quiet then none else
  if how == .read then if l.w then some "R14 what it may change is read by somebody else" else none else
  some (if l.w then "R14 what it may change is changed by somebody else" else "R14 what it looks at changes")
def VF.spoilt (v : VF) (now : Nat) : Option String → VF | some w => { v with has := .bad s!"{w} #{now}" } | none => v
def VF.has_ (v : VF) : Bool := v.has == .full || v.has == .maybe
/-- What is left of what variable `x` has. Who has a pointer of the source answers for what it shows. What is lent to write counts from
the call on: until then only its place was found. What is lent to look at counts at once. -/
def Cx.left (c : Cx) (now : Nat) (a : Loan) (how : Hit) (by_ : List Nat) (x : Nat) (v : VF) : VF :=
  let quiet := by_.contains x || c.f.ptrs.getD x false
  let only := x ≥ c.f.names.size && (match c.f.types.getD x .void with | .lent .. | .clo .. | .slice _ true => true | _ => false)
  if quiet && (how == .read || how == .value) || !v.has_ then v
  else v.spoilt now (v.loans.findSome? fun l => c.hits a how (quiet || only && l.w) l)
def Cx.leftOut (c : Cx) (now : Nat) (a : Loan) (how : Hit) (v : VF) : VF := match v.has with
  | .bad _ => v
  | _ => v.spoilt now (v.loans.findSome? fun l => if l.loc == .node then none else c.hits a how false l)
/-- All places that somebody holds a loan of. -/
def lentNow : J (List Loc) := do
  let w ← get
  let add (l : List Loc) (v : VF) : List Loc := v.loans.foldl (fun l a => if l.contains a.loc then l else a.loc :: l) l
  return w.held.foldl add (w.f.outs.foldl (fun l (_, v) => add l v) (w.f.vs.foldl add []))
/-- Variable `x` is another value now. It may be a variant with an owner, and it does not say any more which others have a value. -/
def Cx.other (c : Cx) (l : Loc) (f : Fact) : Fact := match l with
  | .var x => { f with nums := c.loses x f.nums, vs := let v := f.vs.getD x {}; if v.free then f.vs.setIfInBounds x { v with free := false } else f.vs, flags := f.flags.filter (·.1 != x) }
  | _ => f
/-- What is known behind it. `busy`: somebody has that place. The variant that was asked for is the same one only behind what is done with
another variable: two parameters may lead to one place. -/
def Cx.actOn (c : Cx) (now : Nat) (a : Loan) (how : Hit) (by_ : List Nat) (busy : Bool) (f : Fact) : Fact :=
  let f := if how == .read then f else c.other a.loc f
  let f := if busy then { f with vs := f.vs.mapIdx fun x v => c.left now a how by_ x v, outs := if how == .read then f.outs else f.outs.map fun (k, v) => (k, c.leftOut now a how v) } else f
  if how == .read then f else { f with more := none, asked := match f.asked, a.loc with | some (p, l, v), .var _ => if v.contains a.loc then none else some (p, l, v) | _, _ => none }
/-- What somebody else has is changed. -/
def told (a : Loan) (how : Hit) : J Unit := do
  let mine ← mine a.loc
  let clo ← ofClo a.loc
  let c ← read
  if how == .read || mine || clo then pure ()
  else tell fun s => { s with writes := un s.writes [(a.loc, if c.exact a.loc then a.way else [], match how with | .turn es => es | _ => [])] }
/-- One expansion of the loans held by a call, result, or new value. -/
def reachedStep (w : W) (isClo : Nat → Bool) (globs : Array VF) (nodes : VF) (l : List Loan) : List Loan :=
  l.foldl (fun r a => un r (match a.loc with
    -- What the running closure itself has is not something else.
    | .var x => if isClo x && (w.running.any (w.f.vs.getD x {}).codes.contains) then [] else (w.f.vs.getD x {}).loans
    | .glob g => (globs.getD g {}).loans
    | .out .. => (w.f.outs.filter (·.1 == a.loc)).flatMap (·.2.loans)
    | .node => nodes.loans
    | _ => [])) l
def reached (w : W) (isClo : Nat → Bool) (globs : Array VF) (nodes : VF) : Nat → List Loan → List Loan
  | 0, l => l
  | n + 1, l =>
    let m := reachedStep w isClo globs nodes l
    if m.all l.contains then l else reached w isClo globs nodes n m
/-- What a call has got that goes on now. -/
def holders (a : Loan) (how : Hit) : J Unit := do
  let c ← read
  let w ← get
  let isClo := fun x => match c.f.types.getD x .void with | .clo .. => true | _ => false
  w.held.forM fun v => do
    let ls := if how == .read then v.loans else reached w isClo c.t.globs c.t.nodes (w.f.vs.size + c.t.globs.size + 4) v.loans
    -- A fuel cutoff is not a proof that all the reachable loans were checked.
    if how != .read && !(reachedStep w isClo c.t.globs c.t.nodes ls).all ls.contains then
      err "R8 could not complete held-loan closure"
    ls.forM fun l => match c.hits a how false l with | some w => err s!"R8 done while a call, a result or a new value has something else: {w}" | none => pure ()
/-- Something is done there. `busy`: the places that somebody holds, if that was asked for before. -/
def act (a : Loan) (how : Hit) (by_ : List Nat := []) (busy : Option (List Loc) := .none) : J Unit := do
  told a how
  passed a.loc
  let c ← read
  let w ← get
  upd (c.actOn w.now a how by_ (busy.all (·.contains a.loc)))
  if busy.all (·.contains a.loc) then holders a how
abbrev write := @act
structure Found where
  at_ : List Loan
  ty : Ty
  /-- all that was gone through -/
  via : List Loc := []
  /-- how many `Shared` it went by -/
  nodes : Nat := 0
  hops : Nat := 0
  /-- by whom -/
  by_ : List Nat := []
  /-- it is where a slice leads -/
  bare : Bool := false
  deriving Inhabited
def idx (i : Idx) : J Unit := do match i with
  | .var x s => usable x; if s then err "R13 a check was left out"
  | .lit _ true => err "R13 a check was left out"
  | _ => return
def Ty.part_ (D : Defs) (n : Nat) : Ty → Ty
  | .struct i a => (D.fields i a).getD n .void | .enum i a => ((D.variants i a).headD []).getD n .void | _ => .void
def Ty.of_ (D : Defs) (t n : Nat) : Ty → Ty | .enum i a => ((D.variants i a).getD t []).getD n .void | _ => .void
/-- An element, and what it is one of. -/
def Ty.elem_ (D : Defs) (bare : Bool) (t : Ty) : S × Ty := if bare then (.elem, t) else match t with
  | .arr _ t => (.elem, t) | .list _ t => (if D.numbers Defs.deep t then .elem else .cell, t) | t => (.elem, t)
def Found.on (r : Found) (s : S) (t : Ty) : Found := { r with at_ := r.at_.map fun l => { l with way := S.join l.way [s] }, ty := t, bare := false }
/-- Behind a pointer of the source nobody follows whether the value stays the same. -/
def cares (c : Cx) (p : Place) (k : Nat) (t : Ty) : Bool := match t, p.root, k with | .ptr _, .var x, 0 => c.f.hidden.getD x true | .ptr _, _, _ => false | _, _, _ => true
def Ty.isU8 : Ty → Bool | .u8 => true | _ => false
def Ty.isRef : Ty → Bool | .ref _ => true | _ => false
def Ty.mut_ : Ty → Bool | .slice _ m | .lent _ m => m | _ => false
/-- One step further. `names`: these are the names for what is in the enum that was asked for its variant; `k`: how many steps were done. -/
def stepOn (p : Place) (names : Bool) (k : Nat) (r : Found) (s : Step) : J Found := do
  let c ← read
  match s with
  | .part n => return r.on (.part n) (Ty.part_ c.D n r.ty)
  | .elem .near => return { r with at_ := r.at_.map fun l => match l.way.getLast? with | some .elem | some .cell | some .run => l | _ => { l with way := l.way ++ [S.elem] } }
  | .elem i =>
    idx i
    return r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2
  | .in_ t n raw =>
    let ty_ := Ty.of_ c.D t n r.ty
    let known := names && match (← get).f.asked with | some (q, l, _) => q.root == p.root && q.way == p.way.take k && l == [t] | _ => false
    if !known && (raw.isNone || c.D.own ty_) then err s!"R4 nobody knows which variant is there"
    return r.on (.in_ (if raw.isSome then 0 else match r.ty with | .enum i _ => i + 1 | _ => 0) t n) ty_
  | .to => match deref r.ty with
    | none => do err "a step out of what leads nowhere"; return r
    | some (t, b) =>
      let away := Ty.isRef r.ty
      let l := (← r.at_.mapM fun a => return (← inLoc a.loc).1).foldl un []
      let by_ := un r.by_ ((r.at_.filterMap fun a => match a.loc with | .var x => some x | _ => none) ++ (l.map (·.by_)).flatten)
      let l := if cares c p k r.ty then l else l.map ({ · with far := true })
      let l := l.filter fun a => a.loc != .text || Ty.isU8 t && !Ty.mut_ r.ty
      let l := if away then if l.any (·.loc == .raw) then [loan (.raw) (true), loan (.node) (true)] else [loan (.node) (true)] else l
      return { at_ := l, ty := t, via := un r.via (l.map (·.loc)), nodes := r.nodes + (if away then 1 else 0), hops := r.hops + 1, by_, bare := b }
def stepsOn (p : Place) (names : Bool) (k : Nat) (r : Found) : List Step → J Found
  | [] => return r
  | s :: l => do stepsOn p names (k + 1) (← stepOn p names k r s) l
def rootLoc : Root → Loc | .var x => .var x | .glob g => .glob g
def rootTy (c : Cx) : Root → Ty | .var x => c.f.types.getD x .void | .glob g => (c.D.globals.getD (g - 1) default).ty
def begun (p : Place) : J Unit := match p.root with | .var x => if p.way.isEmpty then pure () else usable x | _ => pure ()
def find (p : Place) (names : Bool := false) : J Found := do
  begun p
  let c ← read
  let r ← stepsOn p names 0 { at_ := [{ loc := rootLoc p.root, w := true }], ty := rootTy c p.root, via := [rootLoc p.root] } p.way
  r.at_.forM fun a => touch a.loc
  return r
def usableAt : Loc → J Unit | .var x => usable x | _ => pure ()
/-- What is there is read. -/
def there (p : Place) (names : Bool := false) : J Found := do
  let r ← find p names
  r.at_.forM fun a => do usableAt a.loc; act a .read r.by_
  return r
/-! ## Marks -/
def ages (via : List Loc) : J (List (Nat × Bool)) := do let c ← read; return (← get).f.marks.map fun m => (m.var, via.any (c.among m.young))
def MF.aged (l : Loc) (young : List (Nat × Bool)) (sure : List Nat) (strong : Bool) (m : MF) : MF :=
  let y := young.any fun (n, y) => n == m.var && y
  let m := if y then { m with young := un m.young [l] } else if strong then { m with young := m.young.filter (· != l) } else m
  match match l with | .var x => some x | .glob g => some (GLOB g) | _ => none with
  | some x => if sure.contains m.var && (strong || m.sure.contains x) then { m with sure := un m.sure [x] } else { m with sure := m.sure.filter (· != x) }
  | _ => m
/-- `l` leads to what is so old. -/
def aged (l : Loc) (young : List (Nat × Bool)) (sure : List Nat) (strong : Bool) : J Unit := do
  let c ← read
  if c.o.atStore && young.any (fun y => y.2 && isHeld y.1) then match l with
    | .glob _ => err "R5 a node of the time of a mark goes into a global variable"
    | _ => pure ()
  upd fun f => { f with marks := f.marks.map (MF.aged l young sure strong) }
/-- Of the nodes of these arenas it is known from here on whether they were made here. -/
def classes (l : List (List Arena)) : J Unit := upd fun f =>
  { f with marks := f.marks ++ (l.filter fun a => !f.marks.any (·.var == startOf a)).eraseDups.map fun a => ⟨startOf a, a, [], [], []⟩ }
/-- The node that something is put into. -/
structure Base where
  loc : Loc := .node
  young : List (Nat × Bool) := []
  sure : List Nat := []
/-- A node gets what is so old. One that is as young itself goes with it. -/
def agedIn (b : Base) (young : List (Nat × Bool)) : J Unit := do
  if (← read).o.atStore && young.any (fun y => y.2 && isHeld y.1 && !b.sure.contains y.1) then err "R5 a node of the time of a mark goes into an older one"
  if (← read).o.tell && b.loc == .node && young.any (·.2) && !b.sure.contains START then err s!"note: something new goes into a node that may be old"
  upd fun f =>
    -- Who may lead to that node: whoever leads to one of its class.
    let who := (f.marks.filter fun m => isClass m.var && b.young.any fun (n, y) => n == m.var && y).foldl (fun l m => un l m.young) []
    { f with marks := f.marks.map fun m =>
      if !young.any fun (n, y) => n == m.var && y then m
      else if isClass m.var && b.sure.contains START then { m with young := un m.young who }
      else if b.sure.contains m.var then m else { m with young := un m.young [b.loc] } }
/-- The mark goes: with it all nodes since. -/
def back (x : Nat) : J Unit := do
  let late := (← read).o.atUse
  for m in (← get).f.marks do if m.var == x then
    for l in m.young do if (← read).o.just != "" && (← read).f.name != (← read).o.just && !(l matches .var _) then pure () else if late && (l matches .glob _ | .out ..) then upd fun f => { f with stale := un f.stale [l] } else match l with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad "R5 its node went with a mark" }
      | .glob g => err s!"R5 a mark goes, and global {g} may lead to a node of its time"
      | .node => err "R5 a mark goes, and an older node may lead to one of its time"
      | .out y _ => err s!"R5 a mark goes, and what {y} leads to may lead to a node of its time"
      | .text | .raw => pure ()
  for m in (← get).f.marks do if m.var == x then tell fun s => { s with backs := un s.backs m.of }
  upd fun f => { f with marks := f.marks.filter (·.var != x), asked := none }
/-- An arena is written as a whole: it is as if a mark went that was made where the program began. Which nodes are of this arena
is not known here, so it is all of them. -/
def anew : J Unit := do
  tell fun s => { s with anew := true }
  let D := (← read).D
  -- Nothing was there before the first function.
  let first := (← read).f.name == "main" || (← read).f.name.startsWith "t_"
  if !first then upd fun f => { f with old := true }
  let vs := (← get).f.vs
  for x in [0:vs.size] do
    let v := vs.getD x {}
    if (v.has == .full || v.has == .maybe) && v.loans.any (·.loc == .node) && (shares D (← ty x) || views D (← ty x)) then
      setV x { v with has := .bad s!"R5 its arena begins again #{(← get).now}" }
  for m in (← get).f.marks do if m.var == START then for l in m.young do if (← read).o.atUse && (l matches .glob _ | .out ..) then upd fun f => { f with stale := un f.stale [l] } else match l with
    | .glob g => err s!"R5 an arena begins again, and global {g} may lead to a node"
    | .out y _ => err s!"R5 an arena begins again, and what {y} leads to may lead to a node"
    | _ => pure ()
/-- What marks are of. -/
def isArena (D : Defs) (t : Ty) : Bool := D.structs.any fun s => s.own && s.room.isSome && match s.fields with | (_, .ptr u) :: _ => u == t | _ => false
/-- An arena is somewhere in it: written as a whole, that arena begins again. -/
def arenaTy (D : Defs) (t : Ty) : Bool := D.some_ (isArena D) Defs.deep t
/-- What this event writes has an arena in it: the arena that is at that place begins again. The machine lets go of its nodes then (`Base.Ev.anew`). -/
def writesArena (D : Defs) (types : Array Ty) : Base.Do → Bool
  | .put _ x | .swap _ _ x => arenaTy D (types.getD x .void)
  | _ => false
/-- A mark with no reference and no other mark in it: its arena is the only one that there is, as in the machine (`built`). -/
def onlyArena (D : Defs) (t : Nat) : Bool := match D.structs[t]? with
  | some s => s.fields.all fun f => (deref f.2).isNone && match f.2 with | .struct k _ => !(D.structs.getD k default).own | _ => true
  | none => false
def renames (from_ to : Nat) : J Unit := upd fun f =>
  let (a, b) := f.marks.partition (·.var == from_)
  { f with marks := match a.map ({ · with var := to }), b.find? (·.var == to) with
    | [m], some n => m.join n :: b.filter (·.var != to)
    | [m], none => m :: b
    | _, _ => b }
/-! ## Values -/
/-- A value on its way. -/
structure Got where
  v : VF := { has := .full }
  young : List (Nat × Bool) := []
  sure : List Nat := []
  /-- marks in it -/
  marks : List Nat := []
  /-- where nodes in it come from -/
  from_ : List Loc := []
  /-- its marks are followed by somebody else -/
  cared : Bool := false
  deriving Inhabited
def Got.and (a b : Got) : Got :=
  { v := { (a.v.join b.v) with has := .full }, young := a.young ++ b.young, sure := a.sure.filter b.sure.contains, marks := un a.marks b.marks, from_ := un a.from_ b.from_ }
def allMarks : J (List Nat) := do return (← get).f.marks.map (·.var)
/-- Only what the type allows. -/
def fitG (D : Defs) (t : Ty) (g : Got) : Got :=
  let w := writes D t
  let v := views D t; let s := shares D t
  let l := g.v.loans.filterMap fun l => if v then some { l with w := l.w && w } else if s && l.loc == .node then some { l with way := [], w := true } else if s && l.loc == .raw then some l else none
  { g with v := { g.v with loans := un [] l, codes := if fns D t then g.v.codes else [] } }
def fit (t : Ty) (g : Got) : J Got := do return fitG (← read).D t g
/-- It has no value now, so no other variable says that it has one. -/
def unsay (x : Nat) : J Unit := upd fun f => if f.flags.isEmpty then f else { f with flags := (f.flags.filter (·.1 != x)).map fun (y, l) => (y, l.map (·.filter (· != x))) }
/-- The variable is this number now. -/
def says (x : Nat) (n : Option Int) : J Unit := do
  let named := (← read).f.names.size
  upd fun f =>
    let l := f.flags.filter (·.1 != x)
    { f with flags := match n with
      | none => l | some 0 => (x, none) :: l
      | some _ => (x, some ((List.range named).filter fun y => (f.vs.getD y {}).has == .full)) :: l }
def moveOut (x : Nat) (over : Bool := false) : J Unit := do
  if !over && !(← read).f.mine.getD x true then err s!"R2 a closure gives {x} away, which is outside of it: it may be called again"
  unsay x
  setV x { has := .none }
  write { loc := .var x } .gone
def num : NumE → J Unit
  | .any | .lit _ => return
  | .at_ p | .len p => do discard <| there p
  | .bin _ a b => do num a; num b
  | .cut _ _ a => num a
def isOwned (t : Ty) : J Bool := ofD fun D => D.own t
/-- What is in a place, as a copy or itself. -/
def take (p : Place) (mv names : Bool) : J Got := do
  let r ← there p names
  let D := (← read).D
  let mut loans : List Loan := []; let mut codes : List Nat := []
  if views D r.ty || shares D r.ty || fns D r.ty then
    for a in r.at_ do let (l, c) ← inLoc a.loc; loans := un loans l; codes := un codes c
    if shares D r.ty then loans := un loans [loan (.node) (true)]
  let own ← isOwned r.ty
  if let (.var x, []) := (p.root, p.way) then if (D.solo r.ty || fns D r.ty) && !own then loans := loans.map fun l => { l with by_ := un l.by_ [x] }
  if own && !mv then err "R2 what has one owner is copied"
  let whole := match p.root, p.way with | .var x, [] => some x | _, _ => none
  let holder := match p.root with | .var x => if r.hops == 0 then some x else none | .glob g => if r.hops == 0 then some (GLOB g) else none
  let ms := (← get).f.marks
  let sure := match holder with | some x => ms.filterMap fun m => if m.sure.contains x then some m.var else none | none => []
  let mut marks : List Nat := []
  let g : Got := { v := { has := .full, loans, codes }, young := ← ages r.via, sure, from_ := r.at_.map (·.loc) }
  if mv then
    if let some x := whole then
      marks := (← get).f.marks.filterMap fun m => if m.var == x then some x else none
      moveOut x
    else if !names && own then err "R2 a part of it is taken out"
  return { (← fit r.ty g) with marks }
/-- Nobody follows who leads into a global variable or a node: so nobody leads there into what may be something else. -/
def lone (a : Loan) : J Unit := do
  if (a.loc matches .glob _ | .node | .text) && !(insides a.way).isEmpty then err "R4 a reference into an enum or a list that is in no variable"
/-- Where it leads when it is looked at so. -/
def viewed (D : Defs) (as : View) (r : Found) : Found := match as with
  | .some_ => let s := match r.ty with | .list _ t => if r.bare || D.numbers Defs.deep t then S.elem else .cell | _ => .elem
              { r with at_ := r.at_.map fun l => { l with way := S.join l.way [s] } }
  | .rest => { r with at_ := r.at_.map fun l => { l with way := match l.way.getLast? with | some .elem => l.way.dropLast | some .cell => l.way.dropLast ++ [.run] | _ => l.way } }
  -- A slice of a list whose elements are not numbers leads into that list: when it gets another value, they are something else.
  | .all | .cut => match r.ty with
    | .list _ t => if r.bare || D.numbers Defs.deep t then r else { r with at_ := r.at_.map fun l => { l with way := l.way ++ [.run] } }
    | _ => r
  | _ => r
def lendAt (how : Hit) (by_ : List Nat) (a : Loan) : J Unit := do
  usableAt a.loc
  act a how by_
  lone a
/-- Into what may be something else a reference leads that is made here. -/
def insider (a : Loan) : J Unit := do
  if !(← mine a.loc) then tell fun s => { s with inner := un s.inner ((insides a.way).map (a.loc, ·)) }
def lend (p : Place) (w names : Bool) (as : View := .one) (still : Bool := false) : J Got := do
  let r ← find p names
  let r := viewed (← read).D as r
  -- One that only goes on from there does what the pointer did that was there.
  r.at_.forM (lendAt (if w && as != .other && !still then .value else .read) r.by_)
  r.at_.forM insider
  let ms := (← get).f.marks
  let sure := match p.root, r.hops with | .var x, 1 => if r.nodes == 1 then ms.filterMap fun m => if m.sure.contains x then some m.var else none else [] | _, _ => []
  return { v := { has := .full, loans := r.at_.map fun l => { l with w := l.w && w, by_ := r.by_ } }, young := ← ages r.via, sure, from_ := r.at_.map (·.loc) }
def part (p : Part) (names : Bool := false) : J Got := do match p with
  | .num (.cut _ _ (.at_ p)) => discard <| there p names; return {}
  | .num e => num e; return {}
  | .take p mv => take p mv names
  | .lend p w as => lend p w names as
  | .text _ => return { v := { has := .full, loans := [loan (.text) (false)] }, sure := ← allMarks }
  | .new =>
    let last := (← get).f.last
    let own := if last.isEmpty then [[]] else last.map fun a => [a]
    classes own
    let y := (← get).f.marks.map fun m => (m.var, if isClass m.var then own.contains m.arenas else m.arenas.isEmpty || last.isEmpty || last.any m.arenas.contains)
    return { v := { has := .full, loans := [loan (.node) (true)] }, young := y, sure := y.filterMap fun (m, y) => if y then some m else none }
  | .fn k => return { v := { has := .full, codes := [k] }, sure := ← allMarks }
/-- Something is done while these are on their way to where they stay: nobody but them knows where they lead. -/
def bringing (l : List VF) (m : J Unit) : J Unit := do
  let was := (← get).held
  modify fun w => { w with held := was ++ l }
  m
  modify fun w => { w with held := was }
/-- What `x` has is something else from now on. -/
def over (x : Nat) (t : Ty) (g : Got) : J Unit := do
  let turn ← ofD (turns · t)
  -- What it gets may lead into what it had.
  bringing [g.v] (write { loc := .var x } (.of turn))
def lostIn (x : Nat) (t : Ty) : J Unit := do
  if (← isOwned t) && !(← vf x).free then err s!"R2 what {x} has is lost"
def clears (x : Nat) (t : Ty) (g : Got) : J Unit := do
  if (← vf x).has != .none then do lostIn x t; over x t g
/-- What is known of `x`, and nothing of what was said of it before. -/
def knows (x : Nat) (g : Got) : J Unit := upd fun f =>
  { f with vs := f.vs.setIfInBounds x { g.v with has := .full, free := false }, flags := f.flags.filter (·.1 != x),
           asked := match f.asked with | some (p, l, v) => if v.contains (.var x) then none else some (p, l, v) | none => none }
def marked (x m : Nat) : J Unit := do
  if !(← get).f.marks.any (·.var == m) then err s!"R5 nobody knows what the mark is of that {x} gets"
/-- The mark `m` in it is called `x` from here on: what is of the time of the one is of the time of the other. -/
def Got.named (g : Got) (ms : List Nat) (x : Nat) : Got :=
  if ms.isEmpty then g else
  { g with young := g.young ++ (g.young.filter fun (n, _) => ms.contains n).map fun (_, y) => (x, y), sure := if ms.all g.sure.contains then un g.sure [x] else g.sure }
/-- The mark that was called `m` is called `x` now, and `m` is another one. -/
def Got.renamed (g : Got) (m x : Nat) : Got := { g with young := g.young.map fun (n, y) => (if n == m then x else n, y), sure := g.sure.map fun n => if n == m then x else n }
/-- A variable gets it. -/
def gets (x : Nat) (g : Got) : J Unit := do
  let t ← ty x
  let g ← fit t g
  clears x t g
  knows x g
  loses x
  g.marks.forM fun m => do marked x m; renames m x
  let g := g.named g.marks x
  if ← ofD fun D => shares D t || views D t then aged (.var x) g.young g.sure true
/-- What goes to a place that gets another mark: that mark has the name of the old one then, and the old one is called `old`. -/
def Got.given (g : Got) (was : Got) (y old : Nat) : Got := if was.marks.contains y then g.renamed y old else g
/-- What was at a place, when its mark is called `old`. -/
def Got.taken (was : Got) (whole : Option Nat) (at_ : List Loan) (old : Nat) : Got := match whole with
  | some y => if was.marks.contains y then { was.renamed y old with marks := [old] } else was
  | none => at_.foldl (fun w (a : Loan) => match a.loc.mark with | some y => w.named [y] old | none => w) was
/-- The parts of a value: each name in `holds` is that of any mark that was in it. -/
def openNamed (holds marks : List Nat) (all : List (Nat × Got)) : List (Nat × Got) :=
  if holds.isEmpty then all else all.map fun (x, g) => (x, holds.foldl (fun g h => g.named marks h) (g.named marks 1000005))
/-- This value is on its way while something is cleaned up: did a mark go that it is of the time of? -/
def stands (g : Got) : J Unit := do
  let ms := (← get).f.marks
  for (m, y) in g.young do if y && isHeld m && !ms.any (·.var == m) then err "R5 a value on its way leads to a node that went with a mark"
/-- What is in `x` goes somewhere. -/
def hand (x : Nat) : J Got := do take ⟨.var x, []⟩ (← isOwned (← ty x)) false
/-- What leads to no node is of no time: a text, a variable, or nothing at all. -/
def timeless (all : List Nat) (g : Got) : Got :=
  if g.v.loans.all fun l => l.loc matches .text | .glob _ | .var _ then { g with young := [], sure := all } else g
/-- Some node that was there before is in it. -/
def olden (l : Loc) (g : Got) (refs sure : Bool) (base : Base) : J Unit := do
  if refs && !g.sure.contains START then
    if l == .node && (sure || base.sure.contains START) then modify fun w => { w with mixed := true }
    else if l != .text && l != .raw && !(← mine l) then
      if (← read).o.tell && l == .node && base.loc == .node then err "note: something that may be old goes into a node that may be old"
      tell fun s => { s with olds := un s.olds [if l == .node then base.loc else l] }
/-- That stays in a global variable or a node: what leads there from the caller is told. -/
def stays (l : Loc) (what : String) (v : VF) : J (List Loan) := do
  v.loans.forM fun m => passed m.loc
  v.loans.forM fun m => match m.loc with
    | .var x => err s!"R6 {what} would keep a view of {x}"
    | .out .. => tell fun s => { s with stores := un s.stores [(l, m)] }
    | _ => pure ()
  return v.loans.filter fun m => match m.loc with | .var _ | .out .. => false | _ => true
def toldIn (l : Loc) (v : VF) : J Unit := do
  v.loans.forM fun m => passed m.loc
  tell fun s => { s with stores := un s.stores (v.loans.map fun m => (l, m)), funs := un s.funs (v.codes.map fun k => (l, k)) }
def intoVar (x : Nat) (v : VF) : J Unit := do
  if !(← mine (.var x)) then
    toldIn (.var x) v
    v.loans.forM fun m => do if let .var y := m.loc then if ← mine m.loc then err s!"R6 a variable outside would keep a view of {y}"
  upd fun f => { f with vs := f.vs.setIfInBounds x { f.vs.getD x {} with loans := un (f.vs.getD x {}).loans v.loans, codes := un (f.vs.getD x {}).codes v.codes } }
def intoGlob (n : Nat) (v : VF) (strong : Bool) : J Unit := do
  let loans ← stays (.glob n) "a global variable" v
  modify fun w => { w with globs := joinKey VF.join w.globs [(n, { v with loans, has := .full })] }
  if strong then upd fun f => { f with stale := f.stale.filter (· != .glob n), fresh := un f.fresh [n] }
def intoNode (v : VF) : J Unit := do
  let loans ← stays .node "a node" v
  modify fun w => { w with nodes := { (w.nodes.join { v with loans }) with has := .full } }
def intoOut (l : Loc) (v : VF) (only : Bool) : J Unit := do
  v.loans.forM fun m => do if let .var x := m.loc then err s!"R6 what the caller has would keep a view of {x}"
  toldIn l v
  if only then upd fun f => { f with stale := f.stale.filter (· != l), renew := un f.renew [l] }
  upd fun f => { f with outs := joinKey VF.join (if only then f.outs.filter (·.1 != l) else f.outs) [(l, { v with has := .full })] }
/-- It is put where it stays. -/
def store (l : Loan) (g : Got) (t : Ty) (sure strong : Bool) (base : Base := {}) : J Unit := do
  let D := (← read).D
  let g ← fit t g
  let all ← allMarks
  let time := timeless all g
  let refs := shares D t || views D t
  olden l.loc time refs sure base
  match l.loc with
  | .var x => intoVar x g.v; if refs then aged l.loc time.young time.sure false
  | .glob n => intoGlob n g.v strong; if refs then aged l.loc time.young time.sure strong
  | .node => intoNode g.v; if refs && !sure then agedIn base time.young
  | .out .. => intoOut l.loc g.v (strong && l.way.isEmpty && (← exact l.loc)); if refs then aged l.loc time.young [] false
  | .text => err "a text changes"
  | .raw => return
/-- All that these lead to is there. -/
def deep (l : List Loan) : J (List Loc) := do
  onward (fun a => do match a with
    | .var x => usable x; return (← vf x).loans.map (·.loc)
    | _ => return []) (← places) (un [] (l.map (·.loc)))
/-! ## Calls -/
/-- What a function of another file or of the system does: what its type says, and what it promises. -/
def outside (D : Defs) (f : FunI) : Sum := match f.sig with
  | none => { comes := true, res := { has := .full } }
  | some s =>
    let ps := f.params.zip s.params
    let v := ps.filter fun p => views D p.2
    { writes := (ps.filter fun p => match p.2 with | .slice _ true | .lent _ true => true | _ => false).map fun p => (.out p.1 1, [], []), touch := v.map fun p => .out p.1 1,
      older := true, res := { has := .full, loans := if views D s.ret then loan .text true :: (v.map fun p => loan (.out p.1 1) true) else [] }, comes := !s.never }
/-- Where those lead that lie there: one reference on. What is done there by way of a variable does not disturb that one. -/
def ahead (now : List Loan) : J (List Loan) := do
  let r ← now.mapM fun a => do
    if a.loc == .text then return []
    let (m, _) ← inLoc a.loc
    return match a.loc with | .var y => m.map fun l => { l with by_ := un l.by_ (y :: a.by_) } | _ => m
  return r.foldl un []
/-- By so many references. -/
def aheadBy : Nat → List Loan → J (List Loan)
  | 0, l => return l
  | n + 1, l => do aheadBy n (← ahead l)
/-- By any number of them. `n`: so many times at most; if that is not enough then nobody knows. -/
def aheadAll : Nat → List Loan → J (List Loan)
  | 0, _ => do err "nobody knows where that leads"; return []
  | n + 1, l => do
    let m := un l (← ahead l)
    if m.all l.contains then return l else aheadAll n m
/-- By `n`, and, for the last depth of `out`, by all from there on. -/
def aheadFrom (n d : Nat) (l : List Loan) : J (List Loan) := do
  let r ← aheadBy n l
  if d ≥ 3 then aheadAll (← places) r else return r
/-- Where the way of the other one begins. -/
def Loan.then_ (a l : Loan) : Loan := { a with way := S.join a.way l.way }
/-- Where variable `x` from outside of a closure lies; `via`: where the closure leads. -/
def outerOf (via : List Loan) (x : Nat) : List Loan := let m := via.filter (·.loc == .var x); if m.isEmpty then via else m
/-- `out x d` of the one who is called: from here on, by so many references. -/
def whence (args : List (Nat × Got)) (via : List Loan) (x d : Nat) : List Loan × Nat := match args.lookup x with
  | some g => (g.v.loans, d - 1)
  | none => (outerOf via x, d)
/-- The places of the caller for one of the callee. `args`: for each parameter what it gets; `via`: where the closure leads that is
called, which is to all variables outside of it that it uses. So a closure is a function like any other: what it does with a variable
of somebody else is done where it leads. -/
def seenAs (args : List (Nat × Got)) (via : List Loan) (l : Loan) : J (List Loan) := do match l.loc with
  | .var x => return (outerOf via x).map (·.then_ l)
  | .out x d =>
    let r ← aheadFrom (whence args via x d).2 d (whence args via x d).1
    return r.map fun a => { a.then_ l with w := a.w && l.w }
  | _ => return [l]
/-- One of those that this call may reach. `args`: what the parameters get; nothing for a closure that somebody else calls. -/
def calls (k : Nat) (args : List (Nat × Got)) (known : Bool) (via : List Loan) : J Got := do
  let c ← read
  modify fun w => { w with asked := un w.asked [k] }
  let s := c.t.sums.getD k {}
  let g := c.fs.getD k default
  if g.evs.isEmpty && g.prim == .no then err s!"no tree of {g.name}"
  let lost (l : Loc) : Bool := !known && match l with | .out x _ => g.params.contains x | _ => false
  let skip (l : Loc) := lost l
  let as_ (l : Loan) : J (List Loan) := if skip l.loc then pure [] else seenAs args via l
  -- What is changed there is nothing else that is used there. Two variables outside of a closure are looked at where it is given
  -- away: here nobody can tell them apart.
  let outer (l : Loc) : Bool := match l with | .var _ => true | .out x _ => !(args.any (·.1 == x)) | _ => false
  let told := g.caught.all fun x => via.any (·.loc == .var x)
  let caught : J Unit := for x in g.caught do for a in (let m := via.filter (·.loc == .var x); if m.isEmpty then via else m) do match a.loc with
    | .var y => getsFuns k x (← vf y)
    | .out y _ => do let l ← behind y; if !l.isEmpty then modify fun w => { w with gets := w.gets ++ [(k, x, l), (k, FUNS x, l)] }
    | _ => pure ()
  caught
  -- What it gives back or puts somewhere is used, too, when it has not looked at it itself.
  let used ← (s.uses.filter (!skip ·)).mapM fun l => do return (l, ← as_ { loc := l, w := true })
  for (l, way, turn) in s.writes do
    let a ← as_ { loc := l, way, w := true }
    -- By one name, too, if that is more than one reference there: one may lead to a list, and another one to what is in it.
    for (m, b) in used do if m == l && !oneRef g.types l && !turn.isEmpty then
      for x in a do for y in b do
        let one ← exact x.loc
        if x.loc == y.loc && (!one || meets x.way y.way) && (insides (if one then y.way.drop x.way.length else y.way)).any turn.contains then
          err s!"R4 {g.name} changes by one reference what another one leads into ({reprStr l} {reprStr x.loc})"
    for (m, b) in used do if m != l && !(outer l && outer m && !told) then
      for x in a do for y in b do
        let own := match x.loc with | .var _ | .out .. | .glob _ => true | _ => false
        let deep := !turn.isEmpty && ((insides y.way).any turn.contains || s.inner.any fun (u, e) => u == m && turn.contains e)
        if x.loc == y.loc && (own && !(x.far || y.far) || deep) && (!(← exact x.loc) || meets x.way y.way) then err s!"R8 {g.name} changes by one name what it uses by another one ({reprStr l} {reprStr m} {reprStr x.loc})"
  let busy ← lentNow
  if known then for g in s.needs do looks (.glob g)
  for (l, b) in used do
    let by1 := match l with | .out x _ => (match args.lookup x with | some g => (g.v.loans.map (·.by_)).flatten | none => [x]) | _ => []
    for a in b do
      if !(l matches .glob _) then looks a.loc
      touch a.loc
      if let .var y := a.loc then if let .bad w := (← vf y).has then err s!"{w} ({y}, in {g.name})"
      act a .read (a.by_ ++ by1) busy
  for (l, _) in s.inner do for a in ← as_ { loc := l } do if a.loc matches .glob _ | .node | .text then err s!"R4 a reference into an enum or a list that is in no variable, in {g.name}"
  for (l, e) in s.inner do for a in ← as_ { loc := l } do if !(← mine a.loc) then tell fun s => { s with inner := un s.inner [(a.loc, e)] }
  for (l, way, turn) in s.writes do do
    let by1 := match l with | .out x _ => (match args.lookup x with | some g => (g.v.loans.map (·.by_)).flatten | none => [x]) | _ => []
    for a in ← as_ { loc := l, way, w := true } do write a (.of turn) (a.by_ ++ by1) busy
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let mut rooms : List Arena := []
  for (a, t) in s.rooms do rooms := un rooms ((← as_ { loc := a }).map fun b => (b.loc, t))
  tell fun u => { u with rooms := un u.rooms rooms }
  let made ← s.made.mapM fun (l, ar) => do return (l, ← ar.mapM fun (a, t) => do return (← as_ { loc := a }).map fun b => (b.loc, t))
  let made : List (Option Loc × List Arena) := made.map fun (l, ar) => (l, ar.flatten)
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  classes (made.flatMap fun (_, ar) => one ar)
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for (l, m) in s.stores do if !skip l then
    if lost m.loc then err "R6 a closure puts what it gets into a variable outside of it" else
    let g' : Got := { v := { has := .full, loans := ← as_ m }, young := ← oldOf [m.loc] }
    for a in ← as_ { loc := l } do store a g' (.lent .void false) false false
  for (l, j) in s.funs do if !skip l then for a in ← as_ { loc := l } do store a { v := { has := .full, codes := [j] }, sure := ← allMarks } (.fn [] .void) false false
  for (l, ar) in made do if let some l := l then if !skip l then let y ← since ar; goes l y (y.filterMap fun (m, h) => if h then some m else none)
  if !s.olds.isEmpty then
    -- Any that it had got or could get at.
    let mut y ← ages ((← (s.touch.filter fun l => l matches .glob _ | .node).mapM src).flatten ++ [.node])
    for (_, a) in args do y := y ++ a.young
    for x in g.caught do y := y ++ (← ages (← src (.out x 1)))
    for l in s.olds do if !skip l then
      goes l y
      for a in ← as_ { loc := l } do if !(← mine a.loc) && a.loc != .text && a.loc != .raw then
        let t ← match nodeOf l with | some a => do pure (← baseOf a).loc | none => pure a.loc
        if c.o.tell && t == .node then err s!"note: {g.name} puts something that may be old into a node that may be old"
        tell fun s => { s with olds := un s.olds [t] }
  for l in s.past do if !skip l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !skip l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !skip m then goes m [(y, true)]
  for (l, p) in s.puts do if !skip l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- What closure `q` of function `k` is, and where it leads: an argument, or one that lies outside of `k`. -/
def closureOf (k : Nat) (named : List (Nat × Got)) (via : List Loan) (q : Nat) : J (List Nat × List Loan) := do match named.lookup q with
  | some a => return (a.v.codes, a.v.loans)
  | none => return ((((← read).t.gets.getD k []).lookup q).getD [], ← seenAs named via { loc := .out q 1, w := true, way := [] })
/-- Closure `j`, which leads to `to`, is called meanwhile: what it does is done. `args`: what is on its way there besides. -/
def meanwhile (args : List Got) (to : List Loan) (j : Nat) : J Unit := do
  let was := (← get).held
  modify fun w => { w with gives := w.gives ++ [(j, [])], held := was ++ (args.filter fun b => !b.v.codes.contains j).map (·.v), running := some j }
  discard <| calls j [] false to
  modify fun w => { w with held := was, running := .none }
  -- Its result was seen already, a mark in it too.
  if ((← read).t.sums.getD j {}).mark.isSome then upd fun f => { f with marks := f.marks.eraseP (·.var == 1000000) }
/-- A closure that somebody else gave is called: what it does with variables of others is told where it was given. -/
def givenBy (l : Loan) : J Unit := do if let .out p 1 := l.loc then if (← ofClo l.loc) then tell fun s => { s with calls := un s.calls [p] }
/-- Which closures `k` calls in turn: those among its arguments, and those that lie in variables outside of it. What they do is done
here too, and so on. -/
def follow : Nat → List Nat → Nat → List (Nat × Got) → List Loan → List Got → J Unit
  | 0, _, _, _, _, _ => err "nobody knows who is called"
  | n + 1, seen, k, named, via, args => do
    ((← read).t.sums.getD k {}).calls.forM fun q => do
      let (codes, to) ← closureOf k named via q
      codes.forM fun j => do if !seen.contains j then
        meanwhile args to j
        follow n (j :: seen) j [] to args
      to.forM givenBy
/-- A call of these, and of the closures that they are handed. -/
def callAll (ks : List Nat) (args : List Got) (via : List Loan) : J (Got × Bool) := do
  let c ← read
  args.forM fun a => discard <| deep a.v.loans
  let mut out : Option Got := none
  modify fun w => { w with many_ := ks.length != 1 }
  for k in ks do
    let g := c.fs.getD k default
    let named := g.params.zip args
    for (p, a) in named do getsFuns k p a.v
    let r ← calls k named true via
    let s := c.t.sums.getD k {}
    follow (c.fs.size + 1) [] k named via args
    if s.comes then out := some (match out with | some o => o.and r | none => r)
  return (out.getD {}, out.isSome)
/-! ## Cleaning up -/
def clean (x : Nat) (maybe : Bool) : J Unit := do
  let c ← read
  let v ← vf x; let t ← ty x
  if v.has == .none then
    if !maybe then err s!"R2 {x} is cleaned up, but has no value"
    return
  if v.has == .maybe && !maybe then err s!"R2 {x} is cleaned up, but may have no value"
  if let .bad w := v.has then if views c.D t || shares c.D t then err s!"{w} ({x} is cleaned up)"
  let marks := (← get).f.marks.filterMap fun m => if m.var == x then some x else none
  if marks.isEmpty && holdsMark c.D Defs.deep t then err s!"R5 nobody knows what the mark in {x} is of"
  -- A variable outside of a closure is cleaned up only where it gets another value.
  let young ← ages [.var x]
  let sure := (← get).f.marks.filterMap fun m => if m.sure.contains x then some m.var else none
  moveOut x true
  for i in owned c.D t do
    if let some d := (c.D.structs.getD i default).drop then
      if (Mean.isMark c.D (.struct i [])).isNone then
        let k := c.code d
        modify fun w => { w with gives := w.gives ++ [(k, [])] }
        -- It may call a function that lies in it.
        for p in (c.fs.getD k default).params do getsFuns k p v
        if !(c.t.sums.getD k {}).backs.isEmpty && young.any (fun (n, y) => marks.contains n && y) then err s!"R5 {x} is cleaned up, and a node in it is of the time of a mark in it"
        discard <| calls k (((c.fs.getD k default).params).map fun p => (p, { v := { v with has := .full }, young, sure, cared := true })) true []
  marks.forM back
/-! ## Events -/
/-- Variables with something to clean up, the last one first. -/
def left (l : List Nat) : J (List (Nat × Bool)) := do
  let mut out := []
  for x in l do
    let h := (← vf x).has
    if h != .none && !(← vf x).free && (← isOwned (← ty x)) then out := (x, h != .full) :: out
  return out
def does (e : Mean.Node) (gone : Option (List (Nat × Bool))) : J Unit := do
  let c ← read
  let cleanUp (l : J (List (Nat × Bool))) (g : Option Got := none) : J Unit := do
    let l ← match gone with | some l => pure l | none => l
    modify fun w => { w with gone := l }
    -- What is on its way meanwhile is still good behind it.
    if let some g := g then modify fun w => { w with held := [g.v] }
    l.forM fun (x, m) => clean x m
    modify fun w => { w with held := [] }
    if let some g := g then stands g
  let no : J (List (Nat × Bool)) := return []
  let isClo (x : Nat) : Bool := match c.f.types.getD x .void with | .clo .. => true | _ => false
  let ends (l : List Nat) : J Unit := do
    cleanUp (left l)
    for x in l do
      if (← vf x).has != .none && !(← vf x).free then if ← isOwned (← ty x) then err s!"R2 {x} ends and is not cleaned up"
      setV x {}
      unsay x
      write { loc := .var x } .gone
      loses x
      upd fun f => { f with marks := f.marks.map fun m => { m with young := m.young.filter (· != .var x), sure := m.sure.filter (· != x) } }
  match e.what with
  | .join | .either | .head | .out | .point => cleanUp no
  | .begin_ x v =>
    setV x {}
    unsay x
    write { loc := .var x } .gone
    setV x { has := match v with | .none => .none | _ => .full }
    cleanUp no
  | .def_ x how l =>
    match how with
    | .clo k vars =>
      let s := c.t.sums.getD k {}
      let loans := vars.map fun v => loan (.var v) (s.writes.any (·.1 == .var v))
      for v in vars do
        usable v; touch (.var v)
        getsFuns k v (← vf v)
      gets x { v := { has := .full, loans, codes := [k] }, young := ← ages (vars.map .var) }
    | _ =>
      -- A pointer writes only when somebody writes by it.
      let ptr := match c.f.types.getD x .void with | .ptr _ => true | _ => false
      -- An address that was only found: nothing is done there yet.
      let known := (← get).f.nums
      let gs ← l.mapM fun p => match p with | .lend q w as => if e.extra then lend q w false .other else lend q w false as ptr | _ => part p
      let all ← allMarks
      let g := match gs with | [] => { sure := all } | a :: r => r.foldl Got.and a
      match how with
      | .mark _ t =>
        -- One that has a mark in it is of the arena of that one.
        let ms := (← get).f.marks
        gets x { g with v := { has := .full } }
        let ar := match gs with
          | a :: _ => if onlyArena c.D t then [(Loc.glob 0, t)] else if a.marks.isEmpty then a.v.loans.map fun l => (l.loc, t) else match (ms.filter fun m => a.marks.contains m.var).map (·.arenas) with | [] => [] | x :: l => l.foldl oneOf x
          | [] => []
        upd fun f => { f with marks := ⟨x, ar, [], [], []⟩ :: f.marks.filter (·.var != x) }
      | _ =>
        -- A number that is taken for an address.
        let addr := (deref (← ty x)).isSome && l.any fun | .num _ => true | _ => false
        let int ← l.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
        let n := match how, l with | .same, [.num (.lit n)] => some n | _, _ => none
        gets x (if addr || int then { g with v := { g.v with loans := [loan .raw true] } } else g)
        if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
        match how, l with
        | .same, [.num n] => counts known x n
        | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
        | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
        | .same, [.text n] => counts known x (.lit n)
        | _, _ => pure ()
    cleanUp no
  | .put p x =>
    let known := (← get).f.nums
    let g ← hand x
    let whole := match p.root, p.way with | .var y, [] => some y | _, _ => none
    cleanUp (match whole with | some y => left [y] | none => return []) (some g)
    match whole with
    | some y =>
      gets y g
      countsAs known y x
      if arenaTy c.D (← ty y) then anew
      says y (match (← get).f.lit with | some (z, n) => if z == x then some n else none | none => none)
      let turnsOf ← ofD (turns · (c.f.types.getD y .void))
      if !(← mine (.var y)) then
        tell fun s => { s with writes := un s.writes [(.var y, [], turnsOf)] }
        if ← ofD (marky · (c.f.types.getD y .void)) then tell fun s => { s with swaps := un s.swaps [.var y] }
        store { loc := .var y } g (← ty y) false false
    | none =>
      let r ← find p
      if ← isOwned r.ty then err "R2 what was there is lost"
      if arenaTy c.D r.ty then anew
      let turn ← ofD (turns · r.ty)
      let sure := false
      bringing [g.v] (for a in r.at_ do write a (.of turn) r.by_)
      -- The node that a variable leads to itself.
      let base : Base ← match p.root with
        | .var z => do
          if r.nodes == 1 && r.hops == 1 then
            let ms := (← get).f.marks
            pure { loc := if (c.f.params ++ c.f.caught).contains z && !views c.D (← ty z) then .out z 1 else .node, young := ms.map (fun m => (m.var, m.young.contains (.var z))), sure := ms.filterMap fun m => if m.sure.contains z then some m.var else none }
          else pure {}
        | _ => pure {}
      for a in r.at_ do store a g r.ty sure (r.at_.length == 1 && a.way.isEmpty) base
      if p.way.getLast? == some (.elem .last) then upd fun f => { f with more := some { p with way := p.way.dropLast } }
  | .fill p x =>
    let g ← hand x
    let r ← find p
    for a in r.at_ do store a g r.ty true false
    if let .var n := p.root then upd fun f => { f with marks := f.marks.map fun m => if g.young.any (fun (k, y) => k == m.var && y) then { m with young := un m.young [.var n] } else m }
    cleanUp no
  | .swap old p x =>
    let g ← hand x
    let r ← there p
    -- A variable outside of a closure is a place like any other.
    let whole := match p.root, p.way with | .var y, [] => if c.f.mine.getD y true then some y else none | _, _ => none
    let was ← match whole with
      | some y => do
        -- What goes there may lead into what was there.
        let held := (← get).held
        modify fun w => { w with held := held ++ [g.v] }
        let was ← take p true false
        modify fun w => { w with held := held }
        pure was
      | none => do
        let mut loans : List Loan := []; let mut codes : List Nat := []
        for a in r.at_ do let (l, k) ← inLoc a.loc; loans := un loans l; codes := un codes k
        if ← ofD (shares · r.ty) then loans := un loans [loan (.node) (true)]
        fit r.ty { v := { has := .full, loans, codes }, young := ← ages r.via }
    if arenaTy c.D r.ty then anew
    let turn ← ofD (turns · r.ty)
    match whole with
    | some y =>
      -- The mark that it had goes with what it had: what comes now is another one.
      if was.marks.contains y then renames y old
      bringing [was.v] (gets y (g.given was y old))
    | none =>
      bringing [g.v, was.v] (for a in r.at_ do write a (.of turn) r.by_)
      for a in r.at_ do store a g r.ty false (r.at_.length == 1 && a.way.isEmpty)
      -- A mark that lies in something is known by the variable that this is in; there may be others beside it.
      if ← ofD (marky · r.ty) then
        for a in r.at_ do match a.loc.mark with
          | none => err "R5 a mark is taken out of what nobody follows"
          | some y =>
            if !(← mine a.loc) then tell fun s => { s with swaps := un s.swaps [a.loc] }
            let was ← pure ((← get).f.marks.find? (·.var == y))
            if let some m := was then
              let m := { m with var := old }
              upd fun f => { f with marks := m :: (if a.way.isEmpty then f.marks.filter (·.var != y) else f.marks) }
            g.marks.forM fun n => renames n y
    gets old (was.taken whole r.at_ old)
    cleanUp no
  | .look p d =>
    let r ← there p
    if d then for a in r.at_ do
      if ← ofD fun D => views D r.ty then
        let (l, _) ← inLoc a.loc
        for l in ← deep l do match l with | .var _ => pure () | _ => touch l; looks l
        if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) l
    cleanUp no
  | .aim p =>
    -- Only where it is: nothing in it is read.
    for a in (← find p).at_ do if let .var x := a.loc then usable x
    cleanUp no
  | .tag p =>
    let r ← there p
    let n := match r.ty with | .enum i a => (c.D.variants i a).length | _ => 0
    modify fun w => { w with many := n, f := { w.f with asked := some (p, [], un r.via (r.at_.map (·.loc))) } }
    cleanUp no
  | .size x n =>
    num n
    usable x
    counts (← get).f.nums x n
    cleanUp no
  | .check a n le sure =>
    num a; num n
    if c.nums then
      let s := (← get).f.nums
      let can := Num.inside s a n le
      modify fun w => { w with checks := w.checks ++ [(w.now, sure, can)] }
      if sure && !can then err s!"R13 a check was left out that is needed {if c.o.tell then (reprStr s).replace "\n" " " else ""}"
      match Num.behind s a n le with
        | some s => upd fun f => { f with nums := s }
        -- Nobody gets behind it.
        | none => modify fun w => { w with ends := true }
    else if sure && !c.o.later then err "R13 a check was left out"
    cleanUp no
  | .change p n =>
    let r ← there p
    num n
    let numbers := match r.ty with | .list _ t => c.D.numbers Defs.deep t | _ => false
    let pushed := (← get).f.more == some p
    let ok := numbers || match n with
      | .lit 0 => true
      | .bin 1 (.len q) (.lit k) => q == p && k ≥ 0
      | .bin 0 (.len q) (.lit 1) => q == p && pushed
      | _ => false
    if !ok then err "R1 more in the list than were put there"
    for a in r.at_ do write a .value r.by_
    cleanUp no
  | .open_ p names apart =>
    let r ← there p
    -- A variable outside of a closure stays as it is, if it has no owner in it.
    let owned ← isOwned r.ty
    let v := match p.root, p.way with | .var x, [] => if c.f.mine.getD x true || owned then some x else none | _, _ => none
    let ms : List MF := (← get).f.marks
    let marks : List Nat := match v with | some x => ms.filterMap fun (m : MF) => if m.var == x then some x else none | none => []
    let asked := (← get).f.asked
    let mut took := false
    let mut all : List (Nat × Got) := []
    for (x, q) in names do
      upd fun f => { f with asked := asked }
      if let .take _ true := q then took := true
      let g ← part q true
      all := all ++ [(x, g)]
    let holds := all.filter fun (x, _) => marky c.D (c.f.types.getD x .void)
    -- Each name that has marks in it may have any of them.
    for (x, g) in openNamed (holds.map (·.1)) marks all do
      if holds.any (·.1 == x) then
        upd fun f => { f with marks := (f.marks.filter fun (m : MF) => marks.contains m.var).map (fun m => { m with var := 1000005 }) ++ f.marks }
        -- An enum of which no mark is known has none: nobody gets here.
        if marks.isEmpty && (match r.ty with | .enum .. => true | _ => false) then upd fun f => { f with marks := ⟨1000005, [], [], [], []⟩ :: f.marks }
        gets x { g with marks := [1000005] }
      else gets x { g with marks := [] }
    -- Without an owner in it, it is still there when names for its parts are made.
    if took || apart && owned then
      if let some x := v then
        -- What has an owner of its own and got no name.
        let mvs := names.filterMap fun (_, q) => match q with | .take q true => (q.way.getLast?).map (fun | .in_ t n _ => .in_ t n none | s => s) | _ => none
        let fields : List (Step × Ty) := match r.ty with
          | .struct i a => (c.D.fields i a).mapIdx fun n t => (.part n, t)
          | .enum i a => match asked with | some (_, [t], _) => ((c.D.variants i a).getD t []).mapIdx fun n u => (.in_ t n none, u) | _ => []
          | _ => []
        for (s, t) in fields do if D_own c.D t && !mvs.contains s then err "R2 a part with an owner gets no name"
        moveOut x
        upd fun f => { f with marks := f.marks.filter (·.var != x) }
      else if ← isOwned r.ty then err "R2 a part is taken out of what is somewhere else"
    cleanUp no
  | .call r f args =>
    let known := (← get).f.nums
    let spans : List (Option Num.Span) := args.map fun a => match c.f.types.getD a .void with
      | .slice .. => (known.spanOf (.len a)).or (some (0, 65535)) | t => if t.int then (known.spanOf (.var a)).or (some t.range) else none
    let gs ← args.mapM hand
    args.forM used
    let via ← match f with | .val x => pure ((← vf x).loans.map fun l => { l with by_ := un l.by_ [x] }) | _ => pure []
    let ks ← match f with
      | .fn k => pure [k]
      | .val x => do
        usable x
        let v ← vf x
        discard <| deep v.loans
        -- Somebody else gave it: what it does with variables of others is told where it was given.
        for l in v.loans do if let .out p 1 := l.loc then if isClo p then tell fun s => { s with calls := un s.calls [p] }
        pure v.codes
    if let .fn k := f then match (c.fs.getD k default).prim with
      | .room t => upd fun f => { f with last := if onlyArena c.D t then [(Loc.glob 0, t)] else match gs with | a :: _ => a.v.loans.map fun l => (l.loc, t) | [] => [] }
                   let a := (← get).f.last; tell fun s => { s with last := un s.last a, rooms := un s.rooms a }
      | .back => for a in gs do a.marks.forM back
      | _ => pure ()
    if c.nums then for k in ks do modify fun w => { w with gives := w.gives ++ [(k, (c.fs.getD k default).params.zip spans)] }
    if ks.isEmpty && c.nums && (c.t.given.getD c.me none).isSome then err "R8 nobody knows which function is called here"
    let (g, comes) ← callAll ks gs via
    upd fun f => { f with asked := none }
    if comes then gets r g else setV r {}
    if !comes then modify fun w => { w with ends := true }
    cleanUp no
  | .drop x => clean x true; cleanUp no
  | .end_ l | .turn l | .fail l => ends l
  | .ret x =>
    let g ← match x with | some x => do let g ← hand x; used x; pure (some (g, ← ty x)) | none => pure none
    let me := (List.range c.f.types.size).filter fun x => c.f.mine.getD x true
    cleanUp (left me) (g.map (·.1))
    for x in me do if (← vf x).has != .none && !(← vf x).free then if ← isOwned (← ty x) then err s!"R2 {x} is not cleaned up at the return"
    -- What others get from here is good.
    for (_, v) in (← get).f.outs do if let .bad w := v.has then err s!"{w} (what the caller has)"
    for x in c.f.caught do if let .bad w := (← vf x).has then err s!"{w} ({x}, outside)"
    -- Where nodes are that were made here.
    for m in (← get).f.marks do if isClass m.var then for l in m.young do if !(← mine l) then
      -- One that was made here may hold one that was there before.
      let mixed := (← get).mixed
      tell fun s => { s with made := un s.made [(some l, m.arenas)], olds := if mixed then un s.olds [l] else s.olds }
    for x in c.f.params ++ c.f.caught do for m in (← get).f.marks do
      let there : List Loc := (if m.var == BEHIND x then [.out x 1] else []) ++ if m.var == x && c.f.caught.contains x then [.var x] else []
      for l in there do for p in m.of do if p != x then tell fun s => { s with puts := un s.puts [(l, p)] }
    let last := (← get).f.last
    let f := (← get).f
    let w ← get
    let sum : Sum := { comes := true, sets := f.fresh, leaves := f.stale }
    set { w with sum := { w.sum with sets := (w.sum.join sum).sets, leaves := un w.sum.leaves sum.leaves } }
    tell fun s => { s with comes := true, last := un s.last last, idle := s.idle || last.isEmpty }
    if let some (g, t) := g then
      discard <| deep g.v.loans
      for l in g.v.loans do if let .var x := l.loc then if ← mine l.loc then err s!"R7 the result leads to {x}"
      let D := c.D
      let nodes := shares D t || views D t
      let touched := (← get).sum.touch
      -- One that was there before: it lay with a parameter, in a global variable or in another node.
      let mixed := (← get).mixed
      let from_ : List Loc := if nodes && (!g.sure.contains START || mixed) then
          (c.f.params ++ c.f.caught).filterMap (fun x => let t := c.f.types.getD x .void; if shares D t || views D t then some (.out x 1) else none)
          ++ touched.filter (fun | .glob n => (c.t.globs.getD n {}).loans.any (·.loc == .node) | _ => false) ++ [.node]
        else []
      for m in (← get).f.marks do if g.marks.contains m.var then
        tell fun s => { s with keeps := un s.keeps m.of }
        if m.of.isEmpty then tell fun s => { s with mark := some (match s.mark with | none => m.arenas | some l => oneOf l m.arenas) }
      let ms := (← get).f.marks
      let new := if nodes then ms.filterMap fun m => if isClass m.var && g.young.any (fun (n, y) => n == m.var && y) then some (none, m.arenas) else none else []
      g.v.loans.forM fun m => passed m.loc
      tell fun s => { s with res := { (s.res.join g.v) with has := .full }, from_ := un s.from_ from_, older := s.older || nodes && !g.sure.contains START, made := un s.made new }
where D_own (D : Defs) (t : Ty) : Bool := D.own t
/-! ## Until nothing is new -/
def begins (c : Cx) : Fact := Id.run do
  let mut f : Fact := { vs := Array.replicate c.f.types.size {}, marks := [⟨START, [], [], [], []⟩] }
  if c.nums then for x in c.f.params do
    let full := fullOf c.f.types
    let given := match c.t.given.getD c.me none with | some l => (l.lookup x).getD none | none => none
    for k in [Num.Key.var x, .len x] do if let some a := full k then f := { f with nums := { f.nums with span := (k, given.getD a) :: f.nums.span } }
  for x in c.f.params ++ c.f.caught do
    let t := c.f.types.getD x .void
    let l := (if views c.D t then [loan (.out x 1) (writes c.D t)] else []) ++ (if shares c.D t then [loan .node true] else [])
    f := { f with vs := f.vs.setIfInBounds x { has := .full, loans := l, codes := ((c.t.gets.getD c.me []).lookup x).getD [] } }
    -- One that is called may put another mark in place of one that is older than all of this.
    if fns c.D t then f := { f with marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks }
    else if c.D.some_ (fun | .lent u true | .slice u true => marky c.D u | _ => false) Defs.deep t then f := { f with marks := ⟨BEHIND x, [], [], [], [x]⟩ :: f.marks }
    if marky c.D t && (deref t).isNone then f := { f with marks := ⟨x, [], [], [], [x]⟩ :: f.marks }
  return f
/-- One event; what is known on each way behind it. -/
def goes (c : Cx) (i : Nat) (w : W) : W × List (Nat × Fact) :=
  let e := c.f.evs.getD i default
  let w := ((does e (c.f.gone.map (·.getD i []))).run c).run { w with gone := [], ends := false, now := i } |>.2
  if w.ends then (w, []) else (w, match e.what, e.by_ with
    | .tag p, .tag l =>
      let whole := match p.root, p.way with | .var x, [] => some x | _, _ => none
      let vs := match whole.map (c.f.types.getD · .void) with | some (.enum i a) => c.D.variants i a | _ => []
      -- On this way it is one of these variants.
      let free (f : Fact) (tags : List Nat) : Fact := match whole with
        | some x => if !vs.isEmpty && tags.all (fun t => !(vs.getD t []).any c.D.own) then { f with vs := f.vs.modify x ({ · with free := true }) } else f
        | none => f
      let rest := (List.range vs.length).filter (!l.flatten.contains ·)
      -- The last way is for all others: there may be none.
      let all := w.many > 0 && (List.range w.many).all l.flatten.contains
      (e.to.mapIdx fun k t => (k, t)).filterMap fun (k, t) => if all && k ≥ l.length then none else some (t, { free w.f (l.getD k rest) with asked := match l[k]?, w.f.asked with | some t, some (p, _, v) => some (p, t, v) | _, _ => none })
    -- The first way is taken only if each of these is true, or false: then it has a value.
    | _, .when l _ n =>
      let must := l.map (fun (x, yes) => if yes then w.f.flags.lookup x else none)
      let never := must.any (· == some none) || l.any fun (x, _) => (w.f.vs.getD x {}).has == .none
      let have_ := (l.map (·.1)) ++ (must.filterMap fun | some (some l) => some l | _ => none).flatten
      (e.to.mapIdx fun k t => (k, t)).filterMap fun (k, t) => if k > 0 then (if l.isEmpty && c.nums then (Num.learn w.f.nums n false).map fun s => (t, { w.f with nums := s }) else some (t, w.f)) else if never then none
        else (if c.nums then Num.learn w.f.nums n true else some w.f.nums).bind fun s =>
          some (t, { w.f with nums := s, vs := have_.foldl (fun vs x => vs.modify x fun v => if v.has == .maybe then { v with has := .full } else v) w.f.vs })
    | _, _ => e.to.map (·, w.f))
partial def flow (c : Cx) : W × Array (List (Nat × Bool)) := Id.run do
  let n := c.f.evs.size
  let mut preds := Array.replicate n 0
  for e in c.f.evs do for t in e.to do preds := preds.modify t (· + 1)
  let mut at_ : Array (Option Fact) := (Array.replicate n none).setIfInBounds 0 (some (begins c))
  let mut todo : Array Bool := (Array.replicate n false).setIfInBounds 0 true
  let mut w : W := { f := {vs := #[]} }
  let mut last := false
  let mut i := 0
  let mut rounds := 0
  let mut gone : Array (List (Nat × Bool)) := Array.replicate n []
  let mut turned : Array Nat := Array.replicate n 0
  let head (t : Nat) : Bool := match (c.f.evs.getD t default).what with | .head => true | _ => false
  -- Where turns of a loop meet, numbers that move on go all the way.
  let meet (h g : Fact) (t times : Nat) : Fact := if c.nums && head t then { h.join g with nums := h.nums.turn (fullOf c.f.types) g.nums (times > 1) } else h.join g
  while true do
    if i ≥ n then
      if last then break
      if !todo.any id || rounds > 60 then
        last := true; todo := at_.map (·.isSome); w := { w with errs := if rounds > 60 then ["no end"] else [] }
      i := 0; rounds := rounds + 1
      continue
    if !todo.getD i false then i := i + 1; continue
    todo := todo.setIfInBounds i false
    let some f := at_.getD i none | i := i + 1; continue
    let mut k := i
    w := { w with f := f }
    while true do
      let (w', l) := goes c k w
      w := { w' with f := {vs := #[]} }
      gone := gone.setIfInBounds k w'.gone
      match l with
      | [(t, g)] =>
        if preds.getD t 0 = 1 then k := t; w := { w with f := g }; continue
        match at_.getD t none with
        | none => at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
        | some h => if !h.has g then turned := turned.modify t (· + 1); at_ := at_.setIfInBounds t (some (meet h g t (turned.getD t 0))); todo := todo.setIfInBounds t true
      | l =>
        for (t, g) in l do
          match at_.getD t none with
          | none => at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
          | some h =>
            if preds.getD t 0 = 1 then
              if !h.has g || !g.has h then at_ := at_.setIfInBounds t (some g); todo := todo.setIfInBounds t true
            else if !h.has g then turned := turned.modify t (· + 1); at_ := at_.setIfInBounds t (some (meet h g t (turned.getD t 0))); todo := todo.setIfInBounds t true
      break
    if last then i := i + 1
    else i := i + 1
  return (w, gone)
/-- Whom a function names. -/
def names (D : Defs) (code : Nat → Nat) (f : FunI) : List Nat := Id.run do
  let mut l : List Nat := []
  for e in f.evs do match e.what with
    | .call _ (.fn k) _ => l := un l [k]
    | .def_ _ (.clo k _) _ => l := un l [k]
    | _ => pure ()
  for t in f.types do for i in owned D t do if let some d := (D.structs.getD i default).drop then l := un l [code d]
  return l
instance : Inhabited Tables := ⟨{ sums := #[], globs := #[], gets := #[] }⟩
structure Said where
  t : Tables
  errs : Array (List String)
  gone : Array (Array (List (Nat × Bool)))
  rounds : Nat
  /-- of each function its checks: the event, whether it was left out, whether it may be -/
  checks : Array (List (Nat × Bool × Bool)) := #[]
  deriving Inhabited
partial def order (calls : Array (List Nat)) : Array Nat := Id.run do
  let mut seen := Array.replicate calls.size false
  let mut out : Array Nat := #[]
  for r in [0:calls.size] do
    if seen.getD r true then continue
    seen := seen.setIfInBounds r true
    let mut st : List (Nat × List Nat) := [(r, calls.getD r [])]
    while !st.isEmpty do
      match st with
      | (k, []) :: s => out := out.push k; st := s
      | (k, x :: l) :: s => if seen.getD x true then st := (k, l) :: s else seen := seen.setIfInBounds x true; st := (x, calls.getD x []) :: (k, l) :: s
      | [] => pure ()
  return out
partial def solve (D : Defs) (fs : Array FunI) (code : Nat → Nat) (globs : Array VF) (o : Opt) : Said := Id.run do
  let n := fs.size
  let sums := fs.map fun f => match f.prim with
    | .no => ({} : Sum)
    | .outside => outside D f
    | _ => { comes := true }
  let mut t : Tables := { sums, globs, gets := Array.replicate n [] }
  let ord := order (fs.map (names D code))
  let mut dirty := Array.replicate n true
  let mut deps : Array (List Nat) := Array.replicate n []
  let mut errs : Array (List String) := Array.replicate n []
  let mut gone := Array.replicate n #[]
  let mut rounds := 0
  while dirty.any id && rounds < 40 do
    rounds := rounds + 1
    for k in ord do
      if !dirty.getD k false then continue
      dirty := dirty.setIfInBounds k false
      let f := fs.getD k default
      if f.prim != .no || f.evs.isEmpty then continue
      let (w, g) := flow { D, fs, code, t, me := k, f, o }
      errs := errs.setIfInBounds k w.errs; gone := gone.setIfInBounds k g; deps := deps.setIfInBounds k w.asked
      let was := t.sums.getD k {}
      let new := was.join (w.sum.less fun x => match (fs.getD k default).types.getD x .void with | .clo .. => true | _ => false)
      if new != was then
        t := { t with sums := t.sums.setIfInBounds k new }
        for j in [0:n] do if (deps.getD j []).contains k then dirty := dirty.setIfInBounds j true
      let mut more := false
      for (x, v) in w.globs do
        let v' := { (t.globs.getD x {}).join v with has := .full }
        if v' != t.globs.getD x {} then more := true; t := { t with globs := t.globs.setIfInBounds x v' }
      let v' := { (t.nodes.join w.nodes) with has := .full }
      if v'.loans != t.nodes.loans || v'.codes != t.nodes.codes then more := true; t := { t with nodes := v' }
      if more then dirty := Array.replicate n true
      for (j, p, l) in w.gets do
        let was := t.gets.getD j []
        let old := (was.lookup p).getD []
        if !l.all old.contains then t := { t with gets := t.gets.setIfInBounds j ((p, un old l) :: was.filter (·.1 != p)) }; dirty := dirty.setIfInBounds j true
  -- Numbers. What a function gets is known when all its callers are; so it starts with those that nobody calls.
  t := { t with given := Array.replicate n none }
  let mut checks : Array (List (Nat × Bool × Bool)) := Array.replicate n []
  let mut grew := Array.replicate n 0
  let mut idle := fs.map fun f => f.prim == .no && !f.evs.isEmpty
  let mut todo : List Nat := []
  let isMain (f : FunI) := f.name == "main" || f.name.startsWith "t_"
  for k in [0:n] do if idle.getD k false && isMain (fs.getD k default) then todo := todo ++ [k]; idle := idle.setIfInBounds k false
  -- Which functions run at all.
  let mut runs := Array.replicate n false
  let mut next := (List.range n).filter (fun k => isMain (fs.getD k default)) ++ globs.toList.flatMap (·.codes)
  while !next.isEmpty do
    let now := next.filter fun k => !runs.getD k true
    for k in now do runs := runs.setIfInBounds k true
    next := now.flatMap fun k => let f := fs.getD k default
      names D code f ++ f.evs.toList.flatMap fun e => match e.what with | .def_ _ _ l => (l.filterMap fun | .fn j => some j | _ => none) | _ => []
  let stops := fs.map fun f => (f.evs.toList.flatMap fun e => numbers e.what).eraseDups.flatMap fun n => [n - 1, n, n + 1]
  let mut steps := 0
  while steps < 100000 && !o.skip do
    steps := steps + 1
    match todo with
    | [] =>
      match (List.range n).find? (idle.getD · false) with
      | some k => idle := idle.setIfInBounds k false; todo := [k]
      | none => break
    | k :: r =>
      todo := r
      let f := fs.getD k default
      let (w, g) := flow { D, fs, code, t, me := k, f, o, nums := true }
      -- What the tables say has to be all that is done here.
      let new := w.sum.less fun x => match f.types.getD x .void with | .clo .. => true | _ => false
      let open_ := (if (t.sums.getD k {}).join new != t.sums.getD k {} then ["the table of the function"] else [])
        ++ (if w.globs.any fun (x, v) => { (t.globs.getD x {}).join v with has := .full } != t.globs.getD x {} then ["the global variables"] else [])
        ++ (let v := t.nodes.join w.nodes; if v.loans != t.nodes.loans || v.codes != t.nodes.codes then ["the nodes"] else [])
        ++ if w.gets.any fun (j, p, l) => !l.all (((t.gets.getD j []).lookup p).getD []).contains then ["who gets which function"] else []
      errs := errs.setIfInBounds k ((w.errs.filter fun e => runs.getD k false || !e.startsWith "R8 nobody") ++ open_.map fun s => s!"not at its end: {s}"); gone := gone.setIfInBounds k g; checks := checks.setIfInBounds k w.checks
      for (j, l) in w.gives do
        let h := fs.getD j default
        if h.prim != .no || h.evs.isEmpty then continue
        let full (x : Nat) := (fullOf h.types (.var x)).or (fullOf h.types (.len x))
        let l := h.params.map fun p => (p, ((l.lookup p).getD none).or (full p))
        let new := match t.given.getD j none with
          | none => l
          | some old =>
            let far := grew.getD j 0 > 4
            old.map fun (p, a) => (p, (Num.grow (stops.getD j []) (full p) far a ((l.lookup p).getD none)).or (full p))
        if t.given.getD j none != some new then
          grew := grew.modify j (· + 1); idle := idle.setIfInBounds j false
          t := { t with given := t.given.setIfInBounds j (some new) }
          if !todo.contains j then todo := todo ++ [j]
  return { t, errs, gone, rounds, checks }
where
  inNum : NumE → List Int | .lit n => [n] | .bin _ a b => inNum a ++ inNum b | .cut _ _ a => inNum a | _ => []
  numbers : Do → List Int
    | .def_ _ _ l => l.flatMap fun | .num n => inNum n | _ => []
    | .check a b .. => inNum a ++ inNum b
    | .size _ a => inNum a
    | _ => []
/-- Where the first values of global variables lead. -/
partial def ofVal (n : Nat) : Val → VF
  | .ref o _ _ (some (_, 0)) _ _ => let _ := o; { has := .full }
  | .ref o _ w _ _ node => { has := .full, loans := [if node then loan .node true else loan (if o < n then .glob o else .text) w] }
  | .code k _ => { has := .full, codes := [k] }
  | .tup l | .alt _ l | .own _ l | .list l _ => (l.map (ofVal n)).foldl (fun a b => { (a.join b) with has := .full }) { has := .full }
  | _ => { has := .full }
end Ku.Judge
