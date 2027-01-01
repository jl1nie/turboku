import Ku.Types
import Ku.Base
/-! # What a program does: from the typed tree to events

One function for each kind of thing in the tree, in the order in which it happens: `val` works out a value and says what it is made
of, `place` finds where something is, `stmt` does a statement. What comes out is a program of the machine in `Base.lean`.

`src/safe/trace.rs` does the same in the compiler; `MeanRun.lean` compares the two, event by event. Where the machine code finds an
address before it works out the rest of an expression, `first := true` puts an event there that lends the place into a name of its
own (chapter "The address first" below); with `false` it is as trace.rs has it. -/
namespace Ku.Mean
open Syntax (BinOp UnOp Lend)
open Ku.Base (Do Part Make Idx Step Root View NumE Shp Val Ev Fun Prog Prim)
/-! ## Places with their types -/
structure Pl where
  root : Root
  /-- the steps, each with the type of what it starts from -/
  way : List (Step × Ty) := []
  ty : Ty
  /-- not the thing itself but the room of a list, or how many are in it -/
  inner : Bool := false
instance : Inhabited Pl := ⟨{ root := .var 0, ty := .void }⟩
def Pl.then (p : Pl) (s : Step) (t : Ty) : Pl := { p with way := p.way ++ [(s, p.ty)], ty := t, inner := false }
def Pl.whole (p : Pl) : Option Nat := match p.root, p.way, p.inner with | .var v, [], false => some v | _, _, _ => none
def Pl.at_ (p : Pl) : Base.Place := ⟨p.root, p.way.map (·.1)⟩
/-- The same without the last index: where a slice or a pointer into it begins is of all of it. -/
def Pl.elem (p : Pl) : Bool := !p.inner && match p.way.getLast? with | some (.elem _, _) => true | _ => false
def Pl.cut (p : Pl) : Base.Place := if p.inner then p.at_ else match p.way.getLast? with | some (.elem _, _) => ⟨p.root, p.way.dropLast.map (·.1)⟩ | _ => p.at_
/-- What a value is made of, before it has a name. -/
inductive Bit
  | take (p : Pl)
  | lend (p : Pl) (change : Bool)
  /-- a variable that a closure uses -/
  | uses (v : Nat)
  | new
  | fn (f : Nat)
  | clo (n : Nat)
  /-- how many are in this list -/
  | len (p : Pl)
  /-- a pointer that goes on from there, and a slice that begins there -/
  | step (p : Pl) (change : Bool)
  | rest (p : Pl) (change : Bool)
inductive How
  | same | make (v : Option Nat) | empty | text (n : Nat) | int (n : Int)
  /-- an Option that is a pointer is taken for that; and back -/
  | bare (n : Nat) | wrap (n : Nat)
  deriving Inhabited
abbrev Value := How × List Bit
/-- An event before it is known what is cleaned up behind it. -/
structure Node where
  what : Do
  to : List Nat := []
  by_ : Base.Pick := .any
  /-- an address that was found first: trace.rs has no event for it -/
  extra : Bool := false
instance : Inhabited Node := ⟨{ what := .join }⟩
structure Turn where
  head : Nat
  out : List Nat := []
  begun : Nat
  deriving Inhabited
structure St where
  evs : Array Node := #[]
  types : Array Ty
  /-- what the next event comes after; nothing if nobody gets here -/
  cur : List Nat := []
  turns : List Turn := []
  begun : Array Nat := #[]
  /-- of the conditions at hand: how many had begun before it, and where it does not hold -/
  tests : List (Nat × List Nat) := []
  /-- how it is known which way goes on; that is put in at the end, when all ways are there -/
  picks : List (Nat × (List Nat → Option (List Nat × Base.Pick))) := []
structure Cfg where
  D : Defs
  F : Fn
  /-- the number of closure `n` of function `f` in the program (0: the function) -/
  code : Nat → Nat → Nat
  first : Bool := false
  /-- as 2757de0 has it, where that is not right for the machine -/
  asIs : Bool := false
  /-- variables whose place somebody may have -/
  taken : List Nat := []
abbrev M := ReaderT Cfg (StateM St)
instance [Inhabited α] : Inhabited (M α) := ⟨fun _ s => (default, s)⟩
instance : Inhabited Shp := ⟨.num⟩
instance : Inhabited Idx := ⟨.any⟩
instance : Inhabited NumE := ⟨.any⟩
/-! ## Values of a type -/
def shapeAt (D : Defs) : Nat → Ty → Shp
  | 0, _ => .num
  | d + 1, .arr n t => (List.replicate n (shapeAt D d t)).foldr .cons .nil
  | d + 1, .struct i a => ((D.fields i a).map (shapeAt D d)).foldr .cons .nil
  | _, _ => .num
def shape (D : Defs) (t : Ty) : Shp := shapeAt D Defs.deep t
/-- Of an enum in which all is numbers: what one of its values is taken for. -/
partial def raw (D : Defs) (of t : Ty) : Option Shp :=
  let rec all : Ty → Bool | .arr _ t => all t | .struct i a => (D.fields i a).all all | t => t.int
  match of with | .enum i a => if (D.variants i a).flatten.all all then some (shape D t) else none | _ => none
/-- What a value of this type is before it gets one: arrays, and all globals without a first value, begin as zeros. -/
def zero (D : Defs) : Nat → Ty → Val
  | 0, _ => .none
  | d + 1, t => match t with
    | .arr n t => .tup (List.replicate n (zero D d t))
    | .list n t => .list (List.replicate n (if D.numbers Defs.deep t then zero D d t else .none)) 0
    | .slice .. => .ref 0 [] false (some (0, 0)) 0 false
    | .struct i a => .tup ((D.fields i a).map (zero D d))
    | .enum i a => .alt 0 (((D.variants i a).headD []).map (zero D d))
    | .u8 | .i8 | .u16 | .i16 | .u32 | .i32 | .usize => .junk
    | .bool | .void | .ptr _ => .int 0
    | .lent .. | .ref _ | .fn .. | .clo .. | .param _ | .var _ => .none
def num (t : Ty) : Part := .num (.cut t.range.1 t.range.2 .any)
def hasArray (D : Defs) (t : Ty) : Bool := D.some_ (fun | .arr .. | .list .. => true | _ => false) Defs.deep t
/-- What has an owner is never made of zeros: until it gets a value there is none. An enum, or a list, may be empty. -/
def unmade (D : Defs) : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, t => match t with
    | .struct i a => (D.structs.getD i default).own || (D.fields i a).any (unmade D d)
    | .arr _ u => unmade D d u
    | _ => false
def isMark (D : Defs) : Ty → Option Nat | .struct i _ => let s := D.structs.getD i default; if s.own && s.room.isSome then some i else none | _ => none
/-! ## Numbers -/
def TE.parts (e : TE) : List TE := match e.k with
  | .deref a | .field a _ | .un _ a | .cast a | .addr a _ | .plain a | .half a _ | .panic a | .do_ _ a => [a]
  | .index a b _ | .bin _ a b | .slice a b | .check a b _ | .replace a b => [a, b]
  | .make _ l | .call _ l => l
  | .callP f l => f :: l
  | .show_ a _ l => a :: l
  | .int _ | .local _ | .global _ | .str _ | .func _ | .closure _ | .at_ | .is_ | .empty => []
def TS.inside : TS → List TE × List (List TS)
  | .update a b | .init a b | .set a b => ([a, b], [])
  | .expr a | .take a _ => ([a], [])
  | .if_ c a b => ([c], [a, b])
  | .while_ c b => ([c], [b])
  | .loop b _ => ([], [b])
  | .steps c _ a b => (c.toList, [a, b])
  | .for_ _ a b l => ([a, b], [l])
  | .each _ _ a _ l => ([a], [l])
  | .match_ e l o _ => ([e], l.map (·.2) ++ [o])
  | .matchE e l o _ => ([e], l.map (·.2.2) ++ [o])
  | .return_ e => (e.toList, [])
  | .break_ | .continue_ | .never | .fail | .decl _ | .end_ _ | .point _ => ([], [])
/-- The variable that this is, or is a part of. -/
partial def rootOf (e : TE) : Option Nat := match e.k with
  | .local v => some v | .field b _ | .index b _ true => rootOf b | _ => none
mutual
/-- All variables whose place is taken there. -/
partial def takenE (e : TE) : List Nat :=
  (match e.k with | .addr a _ => (rootOf a).toList | .do_ b _ => takenB b | _ => []) ++ (TE.parts e).flatMap takenE
partial def takenB (b : List TS) : List Nat := b.flatMap fun s => let (e, l) := TS.inside s; e.flatMap takenE ++ l.flatMap takenB
/-- Whether variable `v`, or a part of it, gets another value there. -/
partial def setsE (v : Nat) (e : TE) : Bool :=
  (match e.k with | .do_ b _ => setsB v b | .replace p _ => rootOf p == some v | _ => false) || (TE.parts e).any (setsE v)
partial def setsB (v : Nat) (b : List TS) : Bool := b.any fun s =>
  (match s with | .init l _ | .set l _ | .update l _ => rootOf l == some v | _ => false) || let (e, l) := TS.inside s; e.any (setsE v) || l.any (setsB v)
partial def readE (e : TE) : List Nat := (match e.k with | .local v => [v] | _ => []) ++ (TE.parts e).flatMap readE
/-- Whether a function is called there. -/
partial def callsE (e : TE) : Bool := (match e.k with | .call .. | .callP .. | .show_ .. => true | .do_ b _ => callsB b | _ => false) || (TE.parts e).any callsE
partial def callsB (b : List TS) : Bool := b.any fun s => let (e, l) := TS.inside s; e.any callsE || l.any callsB
end
/-- Whether `b`, which comes behind `a`, may change what `a` was read from. -/
def stirs (c : Cfg) (a b : TE) : Bool :=
  let l := readE a
  let call := callsE b
  l.any fun v => setsE v b || (call || (match b.k with | .do_ (_ :: _) _ => true | _ => false)) && (c.taken.contains v || (c.F.vars.getD v default).caught)
def NumE.known : NumE → Bool | .any => false | .bin _ a b => NumE.known a && NumE.known b | .cut _ _ a => NumE.known a | _ => true
def anyOf (t : Ty) : NumE := if t.int then .cut t.range.1 t.range.2 .any else .cut 0 1 .any
/-- A number as it is worked out, or a test (then it is 1 or 0). What nobody has to know is any number of the type. -/
partial def exact (c : Cfg) (e : TE) : NumE :=
  let any := anyOf e.ty
  let cut (n : NumE) : NumE := if e.ty.int then .cut e.ty.range.1 e.ty.range.2 n else n
  let two (a b : TE) : NumE × NumE := (if stirs c a b then anyOf a.ty else exact c a, exact c b)
  match e.k with
  | .int n => .lit n
  | .local v => if e.ty.int && (c.F.vars.getD v default).ty.int then cut (.at_ ⟨.var v, []⟩) else any
  | .cast a | .plain a => if a.ty.int then cut (exact c a) else if a.ty == .bool then test a else any
  | .do_ _ a => exact c a
  | .check a b _ => if stirs c a b then any else exact c a
  | .half (.mk (.local v) (.slice ..)) false => cut (.len ⟨.var v, []⟩)
  | .un .neg a => if a.ty.int then cut (.bin 1 (.lit 0) (exact c a)) else any
  | .un .lNot a => .bin 5 (test a) (.lit 0)
  | .bin op a b =>
    let n (k : Nat) (x y : NumE) : NumE := if a.ty.int then .bin k x y else any
    let (x, y) := two a b
    match op with
    | .add => cut (n 0 x y) | .sub => cut (n 1 x y) | .mul => cut (n 2 x y) | .div => cut (n 3 x y) | .rem => cut (n 4 x y)
    | .and => cut (n 10 x y) | .shr => cut (n 11 x y) | .shl => cut (n 12 x y) | .or | .xor => any
    | .eq => n 5 x y | .ne => if a.ty.int then .bin 5 (.bin 5 x y) (.lit 0) else any
    | .lt => n 6 x y | .le => n 7 x y | .gt => n 6 y x | .ge => n 7 y x
    -- If the second part was asked, its checks let it through.
    | .lAnd => .bin 8 (if stirs c a b then .cut 0 1 .any else test a) ((checks b).foldr (.bin 13) (test b))
    | .lOr => .bin 9 (if stirs c a b then .cut 0 1 .any else test a) ((checks b).foldr (.bin 13) (test b))
  | _ => any
where
  /-- What the checks in it say that are always asked, if it is still so behind it. -/
  checks (e : TE) : List NumE := (all e).filterMap fun (a, b, n) => if stirs c a e || stirs c b e then none else some n
  all (e : TE) : List (TE × TE × NumE) := match e.k with
    | .check a b eq =>
      let (x, y) := (exact c a, exact c b)
      all a ++ all b ++ if NumE.known x && NumE.known y then [(a, b, .bin 7 (.lit 0) x), (a, b, .bin (if eq then 7 else 6) x y)] else []
    | .do_ (_ :: _) _ => []
    | .bin .lAnd a _ | .bin .lOr a _ => all a
    | _ => (TE.parts e).flatMap all
  test (a : TE) : NumE := if a.ty.int then anyOf .bool else exact c a
/-! ## Events -/
def ev (d : Do) : M Nat := modifyGet fun s =>
  let n := s.evs.size
  let evs := s.cur.foldl (fun e c => e.modify c fun x => { x with to := x.to ++ [n] }) s.evs
  -- Behind a return nobody gets to anything, nor to where ways meet there.
  (n, { s with evs := evs.push { what := d }, cur := if n = 0 || !s.cur.isEmpty then [n] else [] })
def does (d : Do) : M Unit := do discard <| ev d
def cfg (f : Cfg → α) : M α := return f (← read)
def typeOf (v : Nat) : M Ty := return (← get).types.getD v .void
def var (v : Nat) : M Pl := return { root := .var v, ty := ← typeOf v }
/-- A part as the machine has it; `want`: the type it is taken for. -/
def bit (b : Bit) (want : Ty) : M Part := do
  let c ← read
  let toSlice := match want with | .slice .. | .ptr _ => true | _ => false
  match b with
  | .lend p w =>
    -- Where something is, as a number.
    if want.int then return num want
    let last := p.elem
    if !c.asIs then match want with
      | .ptr t | .lent t _ =>
        let bare := match p.way.getLast? with | some (.to, .slice ..) => true | _ => false
        let many := match p.ty with | .arr _ u | .list _ u => !(p.ty == t) && u == t | _ => false
        -- Whoever has a pointer of the source answers for what it shows; one that the compiler made is the place itself.
        return .lend p.at_ (w || match want with | .ptr _ => true | _ => false) (if bare || many then .some_ else .one)
      | _ => pure ()
    -- A list that is an element of another one.
    if !c.asIs && last then match want, p.ty with
      | .slice t _, .arr _ u | .slice t _, .list _ u => if t == u && t != p.ty then return .lend p.at_ w .all
      | _, _ => pure ()
    return .lend (if toSlice then p.cut else p.at_) w (if toSlice then (if last then .cut else .all) else .one)
  | .take p => do
    if want.int then if let some v := p.whole then if !(← typeOf v).int then return num want
    return .take p.at_ (c.D.own p.ty)
  | .uses _ => return num want
  | .new => return .new
  | .len p => return .num (.len p.at_)
  | .step p w =>
    if want.int then return num want
    -- Into a list that is an element of another one: one of its own elements.
    let many := match want, p.ty with | .ptr t, .arr _ u | .ptr t, .list _ u | .lent t _, .arr _ u | .lent t _, .list _ u => t == u && t != p.ty | _, _ => false
    return .lend p.at_ w (if !c.asIs && many then .some_ else .other)
  | .rest p w => return .lend p.at_ w .rest
  | .fn f => return .fn (c.code f 0)
  | .clo n => return .fn (c.code c.F.id (n + 1))
/-- A number that lies there, as one that is asked for once. -/
def lone (t : Ty) (p : Base.Place) : Base.Part := let r := if t.int then t.range else (0, 1); .num (.cut r.1 r.2 (.at_ p))
/-- `num`: the number that it is, if that is known. -/
def define (v : Nat) (x : Value) (num? : Option NumE := .none) : M Unit := do
  let c ← read
  let t ← typeOf v
  let plain (l : List Bit) : M Unit := do
    let one := match l with | [.take _] | [.len _] => true | _ => false
    -- What a number is made from was looked at.
    if l.isEmpty || (t.int && !one) then does (.def_ v .same [match num? with | some n => .num n | none => num t]) else
      let l' := l
      let l ← l.mapM (bit · t)
      let l' := l'.zip l
      -- A number that nobody knows is one number from here on.
      does (.def_ v .same (if c.first then l'.map fun (b, p) => match b, p with
        | .take q, .take p false => if t.int then .num (.cut t.range.1 t.range.2 (if q.ty.int then .cut q.ty.range.1 q.ty.range.2 (.at_ p) else .at_ p)) else if t == .bool && (!p.way.isEmpty || (match p.root with | .glob _ => true | _ => false)) then lone t p else .take p false
        | _, p => p else l))
  if let some n := x.2.findSome? (fun | .clo n => some n | _ => none) then
    return ← does (.def_ v (.clo (c.code c.F.id (n + 1)) (x.2.filterMap fun | .uses v => some v | _ => none)) [])
  match x with
  | (.text n, []) => does (.def_ v .same [.text n])
  | (.int n, []) => does (.def_ v .same [.num (.lit n)])
  | (.empty, []) => does (.def_ v (.empty (match t with | .list n _ => n | _ => 0)) [])
  | (.bare n, [b]) => do does (.def_ v (.bare n) [← bit b .void])
  | (.wrap n, [b]) => do does (.def_ v (.wrap n) [← bit b .void])
  | (.make k, l) => do
    let how : Make := match k, t with
      | some k, _ => .alt k
      | none, .struct s _ =>
        let d := c.D.structs.getD s default
        match isMark c.D t, d.own, d.drop with
        | some _, _, some f => .mark (c.code f 0) s
        | _, true, some f => .own (c.code f 0)
        | _, _, _ => .tup
      | none, _ => .tup
    does (.def_ v how (← l.mapM (bit · .void)))
  | (_, l) => plain l
def fresh (t : Ty) : M Nat := modifyGet fun s => (s.types.size, { s with types := s.types.push t })
/-- The value gets a number while the rest of the expression is worked out. -/
def named (t : Ty) (x : Value) (num? : Option NumE := .none) : M Nat := do let n ← fresh t; define n x num?; return n
def number (e : TE) : M (Option NumE) := do
  let c ← read
  return if c.first && (e.ty.int || match e.k with | .bin .. | .un .. => e.ty == .bool | _ => false) then some (exact c e) else none
def took (v : Nat) : M Value := return (.same, [.take (← var v)])
def begin_ (v : Nat) : M Unit := do
  let c ← read; let t ← typeOf v
  modify fun s => { s with begun := s.begun.push v }
  does (.begin_ v (if hasArray c.D t && !unmade c.D Defs.deep t then zero c.D Defs.deep t else .none))
/-! ## Ways -/
def cur : M (List Nat) := return (← get).cur
def setCur (l : List Nat) : M Unit := modify fun s => { s with cur := l }
def began (n : Nat) : M (List Nat) := return ((← get).begun.toList).drop n
def turnOver : M Unit := do let s ← get; does (.turn (← began (s.turns.head?.map (·.begun) |>.getD 0)))
def turnBegins : M Unit := do let h ← ev .head; modify fun s => { s with turns := { head := h, begun := s.begun.size } :: s.turns }
def again : M Unit := do
  turnOver
  modify fun s => { s with evs := s.cur.foldl (fun e c => e.modify c fun x => { x with to := x.to ++ [(s.turns.headD default).head] }) s.evs, cur := [] }
def leave (l : List Nat) : M Unit := modify fun s => { s with turns := match s.turns with | t :: r => { t with out := t.out ++ l } :: r | [] => [] }
def turnEnds : M Unit := do
  again
  modify fun s => match s.turns with | t :: r => { s with turns := r, cur := t.out, begun := s.begun.take t.begun } | [] => s
  does .out
def pick (n : Nat) (p : List Nat → Option (List Nat × Base.Pick)) : M Unit := modify fun s => { s with picks := (n, p) :: s.picks.filter (·.1 ≠ n) }
/-- The variables that have to be true, or false, for this to be so; whether that is all. -/
partial def holds (e : TE) (yes : Bool) : List (Nat × Bool) × Bool := match e.k with
  | .local v => ([(v, yes)], true)
  | .cast a | .plain a | .do_ _ a => holds a yes
  | .un .lNot a => holds a !yes
  | .bin .lAnd a b => if yes then both a b else ([], false)
  | .bin .lOr a b => if yes then ([], false) else both a b
  | .bin .ne a (.mk (.int 0) _) => holds a yes
  | .bin .eq a (.mk (.int 0) _) => holds a !yes
  | _ => ([], false)
where both (a b : TE) := let (l, x) := holds a yes; let (m, y) := holds b yes; (l ++ m, x && y)
/-- Behind a condition: the event that it ends with goes to `a` if it holds, else to `b`. -/
def when (c_ : TE) (end_ : List Nat) (a b : Nat) : M Unit := do
  if let [w] := end_ then
    let (l, all) := holds c_ true
    let c ← read
    let n := if c.first then exact c c_ else .any
    -- Numbers are asked for by `n`.
    let l' := if c.first then l.filter fun (v, _) => !(c.F.vars.getD v default).ty.int else l
    let all := all && l'.length == l.length
    let l := l'
    pick w fun to => if to.length = 2 && to.contains a && to.contains b then some ([a, b], .when l all n) else none
/-! ## Expressions -/
def TE.isPlace (e : TE) : Bool := match e.k with | .local _ | .global _ | .deref _ | .index .. | .field .. => true | _ => false
partial def idx (_t : Ty) (i : TE) : Idx :=
  if behind i then .last else go i
where
  behind (i : TE) : Bool := match i.k with
    | .field a 0 => (match a.ty with | .list .. => true | _ => false)
    | .cast a => behind a
    | _ => false
  go (i : TE) : Idx := match i.k with
  | .int n => if n ≥ 0 then .lit n.toNat false else .any
  | .local v => .var v false
  | .cast a | .plain a | .check a _ _ | .do_ [] a => go a
  | _ => .any
def leadsTo : Ty → Option Ty | .ptr t | .lent t _ | .ref t | .slice t _ => some t | _ => none
/-- How something of type `a` is taken for `b`. -/
def bared (D : Defs) (a b : Ty) (h : How) (asIs : Bool := false) : How :=
  let pointer (t : Ty) : Bool := t.int || match t with | .fn .. => !asIs | .ref _ | .ptr _ | .lent .. => true | _ => false
  if a == b then h else match D.niche a, D.niche b with
  | some n, _ => if pointer b then .bare n else match D.niche b with | some m => if pointer a then .wrap m else h | none => h
  | none, some n => if pointer a then .wrap n else h
  | none, none => h
mutual
/-- Whether something else is done in it that may change what is somewhere. -/
partial def calls (e : TE) : Bool := match e.k with
  | .do_ [] a => calls a
  | .call .. | .callP .. | .replace .. | .do_ .. | .show_ .. => true
  | .deref a | .field a _ | .un _ a | .cast a | .addr a _ | .plain a | .half a _ | .panic a => calls a
  | .index a b _ | .bin _ a b | .slice a b | .check a b _ => calls a || calls b
  | .make _ l => l.any calls
  | .int _ | .local _ | .global _ | .str _ | .func _ | .closure _ | .at_ | .is_ | .empty => false
end
mutual
partial def whole (e : TE) : M Nat := do let v ← val e; named e.ty v (← number e)
/-- Only looked at: what the value is made from does not matter. -/
partial def seen (e : TE) : M Unit := do
  for b in (← val e).2 do match b with
    -- Who only counts where something is does not look there.
    | .lend p w => unless !w && e.ty.int do does (.look p.at_ true)
    | .take p => does (.look p.at_ true)
    | .len p => does (.look p.at_ false)
    | .step .. | .rest .. | .uses _ | .new | .fn _ | .clo _ => pure ()
/-- The place itself, or that of the value that this gives. -/
partial def place (e : TE) : M Pl := do
  let c ← read
  match e.k with
  | .local v => var v
  | .global g => return { root := .glob (g + 1), ty := e.ty }
  | .field b n => do
    let p ← place b
    let t := match p.ty with | .struct i a => (c.D.fields i a).getD n e.ty | _ => e.ty
    -- The bytes of a field that all variants of a node have: trace.rs takes them for all of it.
    -- The room of a list is where its elements are.
    match p.ty with | .enum .. => if c.asIs then return { p with ty := t, inner := true } | .list .. => return { p with ty := t, inner := true } | _ => pure ()
    return p.then (.part n) t
  | .index b i _ => do
    let p ← led b
    let p ← hold p i
    seen i
    let direct := match b.ty with | .arr .. | .list .. => true | _ => false
    -- Behind a slice the type is that of an element already.
    let t := match p.ty with | .arr _ t | .list _ t => if direct || !(p.ty == e.ty) then t else p.ty | t => if direct then e.ty else t
    -- Behind a pointer there is one element, and the others beside it.
    let beside := !c.asIs && match p.way.getLast? with | some (.to, .ptr u) => u == t && u == p.ty | _ => false
    let k := idx p.ty i
    return p.then (.elem (if beside then .near else if c.asIs && k == .last then .any else k)) t
  | .deref b => led b
  | .int _ | .str _ | .bin .. | .un .. | .cast _ | .call .. | .addr .. | .make .. | .replace .. | .func _ | .callP .. | .closure _ | .plain _ | .at_ | .is_ | .do_ ..
  | .slice .. | .half .. | .empty | .panic _ | .check .. | .show_ .. => do var (← whole e)
/-- **The address first.** The machine code has found where `p` is before it works out `i`. If something in `i` could put another
thing there, `p` is lent into a name of its own, and what follows goes through that. -/
partial def hold (p : Pl) (i : TE) : M Pl := do
  let c ← read
  let through := p.way.any fun | (.to, _) | (.elem _, _) => true | _ => false
  if !c.first || !through || !calls i then return p
  let bare := match p.way.getLast? with | some (.to, .slice ..) => true | _ => false
  let v ← fresh (if bare then .slice p.ty true else .lent p.ty true)
  let n := (← get).evs.size
  does (.def_ v .same [.lend p.at_ true (if bare then .all else .one)])
  modify fun s => { s with evs := s.evs.modify n fun x => { x with extra := true } }
  return { (← var v).then .to p.ty with inner := p.inner }
/-- Where this leads if it is a reference, a slice, a pointer or a `Shared`; an array or a list is there itself. -/
partial def led (b : TE) : M Pl := do
  match b.k with
  | .half a true => led a
  | .slice p n => do let p ← hold (← begins p) n; seen n; return p
  | .do_ s (.mk (.slice p n) t) => do before s; led (.mk (.slice p n) t)
  | _ => do
    let p ← place b
    return match leadsTo b.ty with | some t => p.then .to t | none => p
/-- The place that this address is of. -/
partial def begins (p : TE) : M Pl := do
  match p.k with
  | .addr a _ => do let q ← place a; does (.aim q.cut); return q
  | .half a true => led a
  | .cast a | .plain a => match a.ty with | .ptr _ => begins a | _ => led p
  | .bin .add a n => do let q ← hold (← begins a) n; seen n; return q
  | .int _ | .local _ | .global _ | .str _ | .deref _ | .index .. | .field .. | .un .. | .call .. | .make .. | .replace .. | .func _ | .callP .. | .closure _ | .at_ | .is_ | .do_ ..
  | .half .. | .empty | .panic _ | .check .. | .show_ .. | .bin .. | .slice .. => led p
/-- A value is worked out; what it is made of comes back. -/
partial def val (e : TE) : M Value := do
  let c ← read
  let none_ : Value := (.same, [])
  match e.k with
  | .int n => return (.int n, [])
  | .str n => return (.text (c.F.texts.getD n 0), [])
  | .empty => return (.empty, [])
  | .at_ | .is_ => return none_
  | .func f => return (.same, [.fn f])
  | .local _ | .global _ | .field .. | .index .. | .deref _ => do
    let p ← place e
    if let some _ := count e then if !c.asIs then return (.same, [.len p])
    let h := bared (asIs := c.asIs) c.D p.ty e.ty .same
    -- One to write through may be taken for one that only reads: that looks at the same.
    match p.ty, e.ty with
    | .slice t true, .slice _ false | .slice t true, .lent _ false | .lent t true, .slice _ false | .lent t true, .lent _ false => return (h, [.lend (p.then .to t) false])
    | _, t => return (h, [.take { p with ty := t }])
  | .addr a w => do
    let p ← place a
    if let .lent .. := e.ty then pure () else does (.aim p.cut)
    return (.same, [.lend p w])
  | .half a true => do
    let p ← led a
    return (.same, [.lend p (match a.ty with | .slice _ m => m | .list .. => true | _ => false)])
  -- How long it is stands beside where it leads.
  | .half a false => do does (.look (← place a).at_ false); return none_
  | .slice p n => do
    let (h, l) ← val p
    let w := match e.ty with | .slice _ m => m | _ => false
    let on (q : Pl) := match leadsTo q.ty with | some t => q.then .to t | none => q
    let t ← if c.asIs then named p.ty (h, l.map fun | .lend q _ => .lend q w | b => b)
      else named e.ty (h, l.map fun | .lend q _ => .lend q w | .take q => (match q.ty with | .ptr _ | .lent .. => .rest (on q) w | _ => .take q) | .step q _ => .rest q w | b => b)
    seen n
    if c.first then does (.size t (exact c n))
    took t
  | .closure n => return (.same, ((c.F.clos.getD n default).caught.map .uses) ++ [.clo n])
  | .cast a => match e.ty, a.k with
    -- What a function gave for a node. trace.rs takes also the `Shared` out of an Option for that, if a call gave it.
    | .ref _, .call .. => do
      let raw := match a.ty with | .ptr _ => true | _ => c.asIs
      if raw then do seen a; return (bared (asIs := c.asIs) c.D a.ty e.ty .same, [.new])
      let (h, l) ← val a; return (bared (asIs := c.asIs) c.D a.ty e.ty h, l)
    | _, _ => do let (h, l) ← val a; return (bared (asIs := c.asIs) c.D a.ty e.ty h, l)
  | .plain a => do let (h, l) ← val a; return (bared (asIs := c.asIs) c.D a.ty e.ty h, l)
  | .un _ a | .panic a => do seen a; return none_
  | .check a b eq => do
    seen a; seen b
    if c.first then does (.check (if stirs c a b then anyOf a.ty else exact c a) (exact c b) eq (match a.k with | .do_ [] _ => true | _ => false))
    return none_
  | .bin op a b => match op with
    | .lAnd | .lOr => do
      seen a
      let skip ← cur; let x := (← get).evs.size
      seen b
      let z := (← get).evs.size
      setCur ((← cur) ++ skip)
      does .either
      if x ≠ z then if op = .lAnd then when a skip x z else when a skip z x
      return none_
    | _ => match e.ty with
      -- A number, or a pointer and how far to go from there.
      | .ptr _ => do
        let (h, l) ← val a; seen b
        if c.asIs then return (h, l)
        return (h, l.map fun
          | .take q => (match leadsTo q.ty with | some t => .step (q.then .to t) true | none => .take q)
          | .lend q w => if q.elem then .step q w else .lend q w
          | b => b)
      | _ => do seen a; seen b; return none_
  | .make k l => do
    let l ← l.mapM whole
    return (.make k, ← l.mapM fun v => return .take (← var v))
  | .replace p v => do
    let v ← whole v
    let p ← place p
    let old ← fresh p.ty
    if (← read).first && (p.ty.int || p.ty == .bool) then do does (.def_ old .same [lone p.ty p.at_]); does (.put p.at_ v)
    else does (.swap old p.at_ v)
    took old
  | .do_ b x => do before b; val x
  | .show_ x how to => do
    -- Formatting may overwrite the shared room before the value is read.
    let t := x.ty
    let h := how.getD 0
    let width := h % 256 != 0
    let char := (h / 2048) % 2 != 0
    let signed := t == .i8 || t == .i16 || t == .i32
    let writes := if t.int then
      if char then !to.isEmpty || width else !to.isEmpty || h != 0 || signed || t.wide
      else width
    let x ← whole x
    if writes then
      if let some g := c.D.globals.findIdx? (·.name == "fmt.room") then
        let byte ← named .u8 none_
        does (.put ⟨.glob (g + 1), [.elem .any]⟩ byte)
    for t in to do match t.ty with
      | .slice .. => do let p ← led t; let v ← named (.slice p.ty true) (.same, [.lend p true]); does (.look (← var v).at_ true)
      | _ => seen t
    does (.look (← var x).at_ true)
    return none_
  | .call f l => call (.fn (c.code f 0)) ((c.D.sigs.getD f default).params.map lentOf) l e
  | .callP f l => do
    let p := match f.ty with | .fn p _ | .clo p _ => p | _ => []
    let f ← whole f
    call (.val f) (p.map lentOf) l e
partial def lentOf : Ty → Lend | .lent _ true => .write | .lent _ false | .clo .. => .read | _ => .no
/-- Of what is lent only the place is found; it counts from the call on. So does a slice to write through that lies somewhere: it is
only lent. -/
partial def call (who : Base.Who) (lent : List Lend) (args : List TE) (e : TE) : M Value := do
  let mut got : List (Sum Nat (Value × TE)) := []
  for (a, how) in args.zip lent do
    let v : Value ← match TE.isPlace a, a.ty with
      | true, .slice t true | true, .lent t true => do pure (.same, [.lend ((← place a).then .to t) true])
      | _, _ => val a
    -- trace.rs has what is lent behind all arguments, as if it was found last; the machine code goes from left to right.
    let late := !(← read).first && (match v.2 with | [.lend ..] => true | _ => false) && (how ≠ .no || TE.isPlace a)
    got := got ++ [← if late then pure (.inr (v, a)) else do pure (.inl (← named a.ty v (← number a)))]
  let l ← got.mapM fun | .inl v => pure v | .inr (v, a) => named a.ty v
  let r ← fresh e.ty
  does (.call r who l)
  took r
/-- What is done before a value is there. -/
partial def before (b : List TS) : M Unit := b.forM stmt
-- Statements
/-- Names for parts of a value. -/
partial def names (from_ : Pl) (binds : List (Nat × Nat)) (tag : Option Nat) (types : List Ty) (apart : Bool) : M Unit := do
  let c ← read
  let l ← binds.mapM fun (v, n) => do
    begin_ v
    let t := types.getD n .void
    let p := from_.then (match tag with | none => .part n | some k => .in_ k n (raw c.D from_.ty t)) t
    let b : Bit := match (c.F.vars.getD v default).lent with | .no => .take p | .read => .lend p false | .write => .lend p true
    let part ← bit b (← typeOf v)
    return (v, match part with | .take q false => if c.first && (t.int || t == .bool) then lone t q else part | _ => part)
  does (.open_ from_.at_ l apart)
/-- The list, if this is how many are in it: with that all of it changes. -/
partial def count (l : TE) : Option TE := match l.k with | .field a 0 => (match a.ty with | .list .. => some a | _ => none) | _ => none
/-- How many that will be. -/
partial def many (e : TE) : M NumE := do match e.k with
  | .int n => return .lit n
  | .cast a | .plain a => many a
  | .bin .add a b => return .bin 0 (← many a) (← many b)
  | .bin .sub a b => return .bin 1 (← many a) (← many b)
  | _ => match count e with | some l => return .len (← place l).at_ | none => return .any
/-- The value first, then its place. -/
partial def set (l e : TE) : M Unit := match count l with
  | some a => do
    seen e
    let n ← if (← read).asIs then pure .any else many e
    does (.change (← place a).at_ n)
  | none => do let v ← whole e; does (.put (← place l).at_ v)
partial def block (b : List TS) : M Unit := b.forM stmt
partial def stmt (s : TS) : M Unit := do
  let c ← read
  let size : M Nat := return (← get).evs.size
  match s with
  | .init l e => match l.k with
    | .local v => do let x ← val e; begin_ v; define v x (← number e)
    | .deref (.mk _ (.ref _)) => do let x ← whole e; does (.fill (← place l).at_ x)
    | _ => set l e
  | .set l e => set l e
  | .update l e => match count l with
    | some _ => set l e
    | none => do
      -- The same as `l = l + e`, but the place is found once: where it stands first its check was not left out.
      let l := match e.k with | .bin _ a _ => if c.first && TE.isPlace a then a else l | _ => l
      let p ← hold (← place l) e
      does (.look p.at_ true)
      seen e
      does (.put p.at_ (← named p.ty (.same, []) (← number e)))
  | .expr e => do
    does (.drop (← whole e))
    if let .panic _ := e.k then setCur []
  | .if_ c a b => do
    modify fun s => { s with tests := (s.begun.size, []) :: s.tests }
    seen c
    let fails := ((← get).tests.headD default).2
    modify fun s => { s with tests := s.tests.tail }
    -- Where a condition that names something does not hold, nobody comes from its end.
    let was ← cur
    let other := if fails.isEmpty then was else fails
    let x ← size
    block a
    let y ← size; let end_ ← cur
    setCur other
    block b
    let z ← size
    setCur ((← cur) ++ end_)
    does .join
    if fails.isEmpty then when c was (if x = y then z else x) (if y = z then z else y)
  | .while_ c b => do
    turnBegins
    seen c
    let was ← cur; let x ← size
    leave was
    block b
    turnEnds
    when c was x ((← size) - 1)
  | .loop b _ => do turnBegins; block b; turnEnds
  | .steps c _ b d => do
    turnBegins
    let was ← match c with | some c => do seen c; leave (← cur); cur | none => pure []
    let x ← size
    block b; block d
    turnEnds
    if let (some c, true) := (c, (← read).first) then when c was x ((← size) - 1)
  | .for_ v a b body => do
    seen a; seen b
    if c.first then
      let lo ← named a.ty (.same, []) (some (if stirs c a b then anyOf a.ty else exact c a))
      let hi ← named b.ty (.same, []) (some (exact c b))
      turnBegins
      -- Each turn has some number from the first to the last one.
      begin_ v; define v (.same, [])
      let w ← ev .either
      let y ← size
      turnOver; leave (← cur)
      setCur [w]
      let x ← size
      block body
      turnEnds
      let at_ (v : Nat) : NumE := .at_ ⟨.var v, []⟩
      pick w fun to => if to.length = 2 && to.contains x && to.contains y then some ([x, y], .when [] false (.bin 8 (.bin 7 (at_ lo) (at_ v)) (.bin 6 (at_ v) (at_ hi)))) else none
    else
      turnBegins
      leave (← cur)
      begin_ v; define v (.same, [])
      block body
      turnEnds
  | .each p x a _ body => do
    let t := match a.ty with | .arr _ t | .slice t _ | .list _ t => t | t => t
    let there ← led a
    let w := match ← typeOf p with | .lent _ m => m | _ => false
    -- What it goes over is lent for all of the turns.
    let all ← named (.slice t w) (.same, [.lend there w])
    let there := ((← var all).then .to t).then (.elem .any) t
    turnBegins
    leave (← cur)
    let from_ := (← var p).then .to there.ty
    begin_ p; define p (.same, [.lend there w])
    if let some x := x then do begin_ x; define x (.same, [.take from_])
    block body
    turnEnds
  | .match_ e arms o full => do
    seen e
    let from_ ← cur
    let mut ends := []
    for b in arms.map (·.2) ++ (if full then [] else [o]) do setCur from_; block b; ends := ends ++ (← cur)
    setCur ends
    does .join
  | .matchE e arms o full => do
    let p ← place e
    does (.tag p.at_)
    let from_ ← cur
    let mut ends := []; let mut firsts : List (List Int × Nat) := []
    for (tags, binds, b) in arms do
      -- One arm for several variants: the names are of the one that is there. trace.rs takes them all for the first.
      let each := if c.asIs || binds.isEmpty then [tags] else tags.map ([·])
      let mut ways := []
      for tags in each do
        setCur from_
        firsts := firsts ++ [(tags, ← size)]
        let k := (tags.headD 0).toNat
        if !binds.isEmpty then names p binds (some k) (match e.ty with | .enum i a => (c.D.variants i a).getD k [] | _ => []) false
        ways := ways ++ (← cur)
      setCur ways
      block b
      ends := ends ++ (← cur)
    if !full then do setCur from_; block o; ends := ends ++ (← cur)
    setCur ends
    does .join
    let end_ := (← size) - 1
    if let [at_] := from_ then
      let last := (firsts.getLast?.map (·.2)).getD 0
      pick at_ fun goes =>
        -- An arm in which nothing happens goes on where all meet.
        let fix (n : Nat) := if goes.contains n then n else end_
        let o := if full then end_ else ((goes.filter fun g => g > last && !firsts.any (·.2 = g)).foldl (fun m g => match m with | none => some g | some m => some (min m g)) none).getD end_
        let to := firsts.mapIdx fun k (_, n) => if (firsts[k + 1]?).any (·.2 = n) then end_ else fix n
        some (to ++ [o], .tag (firsts.map fun f => f.1.map Int.toNat))
  | .take e binds => do
    let p ← place e
    names p binds none (match e.ty with | .struct i a => c.D.fields i a | _ => []) true
  | .break_ => do turnOver; leave (← cur); setCur []
  | .continue_ => again
  | .return_ e => do does (.ret (← e.mapM whole)); setCur []
  | .never => setCur []
  | .fail => do
    let n := ((← get).tests.headD default).1
    does (.fail (← began n))
    modify fun s => { s with cur := [], tests := match s.tests with | (n, l) :: r => (n, l ++ s.cur) :: r | [] => [] }
  | .decl v => begin_ v
  | .end_ l => does (.end_ l)
  | .point _ => does .point
end
/-! ## Words
From here on a `usize` is the word that it is, and turning one into the other is nothing. -/
partial def wordTy : Ty → Ty
  | .usize => .u16 | .ptr t => .ptr (wordTy t) | .lent t m => .lent (wordTy t) m | .arr n t => .arr n (wordTy t) | .slice t m => .slice (wordTy t) m | .list n t => .list n (wordTy t)
  | .fn p r => .fn (p.map wordTy) (wordTy r) | .clo p r => .clo (p.map wordTy) (wordTy r) | .struct i a => .struct i (a.map wordTy) | .enum i a => .enum i (a.map wordTy) | t => t
mutual
partial def wordE (e : TE) : TE :=
  let t := wordTy e.ty
  match e.k with
  | .cast a => if (e.ty == .usize) != (a.ty == .usize) && t == wordTy a.ty then wordE a else .mk (.cast (wordE a)) t
  | k => .mk (match k with
    | .deref a => .deref (wordE a) | .index a i p => .index (wordE a) (wordE i) p | .field a n => .field (wordE a) n | .bin o a b => .bin o (wordE a) (wordE b) | .un o a => .un o (wordE a)
    | .call f l => .call f (l.map wordE) | .addr a m => .addr (wordE a) m | .make v l => .make v (l.map wordE) | .replace a b => .replace (wordE a) (wordE b) | .callP f l => .callP (wordE f) (l.map wordE)
    | .plain a => .plain (wordE a) | .do_ b a => .do_ (b.map wordS) (wordE a) | .slice a b => .slice (wordE a) (wordE b) | .half a b => .half (wordE a) b | .panic a => .panic (wordE a)
    | .check a b q => .check (wordE a) (wordE b) q | .show_ a h l => .show_ (wordE a) h (l.map wordE) | .cast a => .cast (wordE a)
    | .int n => .int n | .local v => .local v | .global g => .global g | .str n => .str n | .func f => .func f | .closure n => .closure n | .empty => .empty | .at_ => .at_ | .is_ => .is_) t
partial def wordS : TS → TS
  | .update a b => .update (wordE a) (wordE b) | .init a b => .init (wordE a) (wordE b) | .set a b => .set (wordE a) (wordE b) | .expr a => .expr (wordE a)
  | .if_ c a b => .if_ (wordE c) (a.map wordS) (b.map wordS) | .while_ c b => .while_ (wordE c) (b.map wordS) | .loop b s => .loop (b.map wordS) s
  | .steps c f a b => .steps (c.map wordE) f (a.map wordS) (b.map wordS) | .for_ v a b l => .for_ v (wordE a) (wordE b) (l.map wordS) | .each p v a n b => .each p v (wordE a) n (b.map wordS)
  | .match_ e l o f => .match_ (wordE e) (l.map fun (k, b) => (k, b.map wordS)) (o.map wordS) f
  | .matchE e l o f => .matchE (wordE e) (l.map fun (k, v, b) => (k, v, b.map wordS)) (o.map wordS) f
  | .return_ e => .return_ (e.map wordE) | .take e l => .take (wordE e) l
  | .break_ => .break_ | .continue_ => .continue_ | .never => .never | .fail => .fail | .decl v => .decl v | .end_ l => .end_ l | .point n => .point n
end
def words (f : Fn) : Fn := { f with body := f.body.map wordS, vars := f.vars.map fun v => { v with ty := wordTy v.ty }, clos := f.clos.map fun c => { c with body := c.body.map wordS } }
/-- The events of a function (`n = 0`) or of one of its closures, and the types of its variables. -/
def eventsT (c : Cfg) (n : Nat) : Array Node × Array Ty :=
  let b := if n = 0 then c.F.body else (c.F.clos.getD (n - 1) default).body
  let c := { c with taken := (takenB c.F.body ++ c.F.clos.toList.flatMap fun k => takenB k.body).eraseDups }
  let go : M Unit := do does .join; Mean.block b; does (.ret none)
  let types := c.F.vars.map fun v =>
    if c.asIs then v.ty else match v.kind, v.ty with
    | .walks, .ptr t => .lent t false
    | _, _ => v.ty
  let s := ((go.run c).run { types }).2
  (s.picks.foldl (fun e (n, p) => e.modify n fun x => match p x.to with | some (to, by_) => { x with to, by_ } | none => x) s.evs, s.types)
def events (c : Cfg) (n : Nat) : Array Node := (eventsT c n).1
/-- The judge describes an empty list without its unused storage.
The machine materializes numeric storage with its type's shape, and uses a
marker part for the other element types. -/
def machineWhat (D : Defs) (types : Array Ty) : Base.Do → Base.Do
  | .def_ x (.empty n _) _ =>
    match types.getD x .void with
    | .list _ t => if D.numbers Defs.deep t then .def_ x (.empty n (shape D t)) []
                   else .def_ x (.empty n .num) [.num (.lit 0)]
    | _ => .def_ x (.empty n .num) []
  | d => d

/-- The dump gives scalar placeholders for unused list slots. Retain the
initialized prefix, recursively fixing nested lists, and materialize the
unused numeric storage using the declared element type. -/
def globalSlots (D : Defs) : Nat → Ty → Val → Val
  | 0, _, v => v
  | d + 1, .list r t, .list l n =>
    let blank := if D.numbers Defs.deep t then zero D d t else .none
    .list ((l.zipIdx.map fun (v,i) => if i < n then globalSlots D d t v else blank) ++
      List.replicate (r - l.length) blank) n
  | d + 1, .arr n t, .tup l =>
    .tup (l.map (globalSlots D d t) ++ List.replicate (n - l.length) (zero D d t))
  | d + 1, .struct i a, .tup l =>
    let ts := D.fields i a
    if l.length != ts.length then .tup l
    else .tup ((l.zip ts).map fun (v,t) => globalSlots D d t v)
  | d + 1, .enum i a, .alt tag l =>
    let ts := (D.variants i a).getD tag []
    if l.length != ts.length then .alt tag l
    else .alt tag ((l.zip ts).map fun (v,t) => globalSlots D d t v)
  | _, _, v => v

end Ku.Mean
