import Ku.Typed
/-! # The rules of types

`Defs.ok` says which definitions there may be, `Fn.ok` which functions: each expression has the type that its parts give it, each
statement gets what it takes, a name is used only where it is, and what is written to may change. Both are run. Each rule has a
number in the message, so that `types.py` can count how often each one was asked and how often it said no. -/
namespace Ku
open Syntax (BinOp UnOp Lend)
abbrev R := Except String
def need (c : Bool) (what : String) : R Unit := if c then .ok () else .error what
namespace Ty
def int : Ty → Bool | .u8 | .i8 | .u16 | .i16 | .u32 | .i32 | .usize => true | _ => false
def wide : Ty → Bool | .u32 | .i32 => true | _ => false
def range : Ty → Int × Int
  | .u8 => (0, 255) | .i8 => (-128, 127) | .u16 | .usize => (0, 65535) | .i16 => (-32768, 32767)
  | .u32 => (0, 4294967295) | .i32 => (-2147483648, 2147483647) | .bool => (0, 1) | _ => (0, 0)
partial def subst (a : List Ty) : Ty → Ty
  | .param n => a.getD n (.param n)
  | .ptr t => .ptr (subst a t) | .lent t m => .lent (subst a t) m | .ref t => .ref (subst a t)
  | .arr n t => .arr n (subst a t) | .slice t m => .slice (subst a t) m | .list n t => .list n (subst a t)
  | .fn p r => .fn (p.map (subst a)) (subst a r) | .clo p r => .clo (p.map (subst a)) (subst a r)
  | .struct n l => .struct n (l.map (subst a)) | .enum n l => .enum n (l.map (subst a))
  | t => t
/-- All that is right inside of it. -/
def inner : Ty → List Ty
  | .ptr t | .lent t _ | .ref t | .arr _ t | .slice t _ | .list _ t => [t]
  | .fn p r | .clo p r => r :: p
  | .struct _ l | .enum _ l => l
  | _ => []
/-- Where `b` is wanted, `a` will do: the same, or one to write through where one to read is enough. Not inside of another type. -/
def gives (a b : Ty) : Bool := a == b || match a, b with
  | .slice x _, .slice y false | .lent x _, .lent y false => x == y
  | _, _ => false
/-- The same for the compiler's own counting: an address and a length are words. -/
def word : Ty → Ty | .usize => .u16 | t => t
end Ty
variable (D : Defs)
namespace Defs
def fields (i : Nat) (a : List Ty) : List Ty := (D.structs.getD i default).fields.map (·.2.subst a)
def variants (i : Nat) (a : List Ty) : List (List Ty) := (D.enums.getD i default).variants.map (·.2.map (·.subst a))
/-- What lies in a value of this type, not behind an address. -/
def inside : Ty → List Ty
  | .struct i a => D.fields i a
  | .enum i a => (D.variants i a).flatten
  | .arr _ t | .list _ t => [t]
  | _ => []
/-- Something in it, or itself, is so. `deep` runs out only in a type that contains itself. -/
def some_ (p : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => true
  | d + 1, t => p t || (D.inside t).any (some_ p d)
def deep := 60
def endless (t : Ty) : Bool := D.some_ (fun _ => false) deep t
def isOwn : Ty → Bool | .struct i _ => (D.structs.getD i default).own | _ => false
/-- One owner. -/
def own (t : Ty) : Bool := D.some_ D.isOwn deep t
/-- Only one may write through it. -/
def solo (t : Ty) : Bool := D.some_ (fun | .slice _ m | .lent _ m => m | _ => false) deep t
def moves (t : Ty) : Bool := D.own t || D.solo t
def node : Ty → Bool | .struct i _ => (D.structs.getD i default).node | .enum i _ => (D.enums.getD i default).node | _ => false
def pointer : Ty → Bool | .ptr _ | .lent .. | .ref _ | .fn .. => true | _ => false
/-- The variant with the pointer, of an enum that is a pointer or nothing. -/
def niche : Ty → Option Nat
  | .enum i a =>
    let v := D.variants i a
    if (D.enums.getD i default).node then none else match v with
    | [[], [t]] => if pointer t then some 1 else none
    | [[t], []] => if pointer t then some 0 else none
    | _ => none
  | _ => none
/-- Zeros would be a pointer to nowhere in it. -/
def points : Nat → Ty → Bool
  | 0, _ => true
  | d + 1, t => pointer t || match t with
    | .struct i a => (D.fields i a).any (points d)
    | .enum i a => (D.niche t).isNone && ((D.variants i a).headD []).any (points d)
    | .arr _ t => points d t
    | _ => false
def size : Nat → Ty → Nat
  | 0, _ => 0
  | d + 1, t => match t with
    | .u8 | .i8 | .bool => 1 | .void => 0 | .u32 | .i32 | .slice .. | .clo .. => 4
    | .arr n t => n * size d t
    | .list n t => (if n < 256 then 1 else 2) + n * size d t
    | .struct i a => ((D.fields i a).map (size d)).sum
    | .enum i a => if (D.niche t).isSome then 2 else 1 + ((D.variants i a).map fun v => (v.map (size d)).sum).foldl max 0
    | _ => 2
/-- Only the number of its variant is in it. -/
def tagOnly : Ty → Bool | .enum i a => (D.variants i a).all (·.isEmpty) | _ => false
def byName (n : String) : Option Nat := D.enums.findIdx? (·.name = n)
/-- Only integers in it. -/
def numbers : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, t => t.int || match t with | .arr _ t => numbers d t | .struct i a => (D.fields i a).all (numbers d) | _ => false
/-! ## Which types there are -/
/-- A type as it may be written, with `n` type parameters. -/
def type (n : Nat) : Nat → Ty → R Unit
  | 0, _ => .error "T0 a type without an end"
  | d + 1, t => do
    match t with
    | .param k => need (k < n) "T1 a type parameter that is not there"
    | .var _ => .error "T2 a type that is not known"
    | .arr k _ => need (1 ≤ k && k ≤ 65535) "T3 the length of an array"
    | .list k e => do need (1 ≤ k && k ≤ 65535) "T4 the room of a list"; need (!D.own e) "T5 a list of what has one owner"
    | .ref e => do need (D.node e) "T6 Shared of what new does not make"
    | .struct i a => match D.structs[i]? with | some s => need (s.params = a.length) "T7 type arguments" | none => .error "T8 no such struct"
    | .enum i a => match D.enums[i]? with | some s => need (s.params = a.length) "T7 type arguments" | none => .error "T9 no such enum"
    | _ => .ok ()
    for x in t.inner do
      need (!D.node x || (match t with | .ref _ => true | _ => false)) "T10 a node that is not behind a Shared"
      need (x != .void || (match t with | .fn .. | .clo .. => true | _ => false)) "T11 void inside of a type"
      type n d x
/-- It has a place in memory. -/
def fits (t : Ty) : R Unit := need (D.size deep t ≤ 65535) "T12 larger than the address space"
/-- What others may change while it is looked at: a list in it holds only numbers. -/
def stays (t : Ty) : Bool := !D.some_ (fun | .list _ e => !D.numbers deep e | _ => false) deep t
def sig (f : Nat) (what : String) : R Sig := match D.sigs[f]? with | some s => .ok s | none => .error what
def room (t : Ty) (r : Option Nat) : R Unit := do
  let some f := r | .error "D1 a node without what gives its memory"
  let s ← D.sig f "D2 no such function"
  need (s.params == [.usize] && s.ret == .ptr .u8) "D3 what gives memory for nodes is a fn(usize) -> *u8"
  need (!D.own t) "D4 a node with what has one owner"
  need (D.stays t) "D5 a node with a list of more than numbers"
def okStruct (i : Nat) (s : StructDef) : R Unit := do
  let me := Ty.struct i (List.replicate s.params .u8)
  need (!D.endless me) "D6 a struct that contains itself"
  D.fits me
  for f in s.fields do D.type s.params deep f.2; need (!D.node f.2) "D7 a node in a field"; need (f.2 != .void) "D8 a field with nothing"
  need (s.params = 0 || (!s.own && s.next.isNone && s.room.isNone)) "D9 drop, next or new with type parameters"
  if s.node then D.room me s.room
  if s.own then do
    let some f := s.drop | .error "D10 an own struct without a drop"
    let g ← D.sig f "D2 no such function"
    need (g.params == [me] && !D.own g.ret) "D11 what drops it takes it and nothing else"
    if let some r := s.room then do let r ← D.sig r "D2 no such function"; need (r.ret == .ptr .u8) "D12 what gives memory for a mark gives a *u8"
  else need s.drop.isNone "D13 a drop of what has no owner"
  if let some n := s.next then do
    let g ← D.sig n "D2 no such function"
    need (match g.params, g.ret with | [.lent t true], .enum o _ => t == me && some o = D.byName "Option" | _, _ => false) "D14 a next is a fn(&mut it) -> Option"
def okEnum (i : Nat) (s : EnumDef) : R Unit := do
  let me := Ty.enum i (List.replicate s.params .u8)
  need (!D.endless me) "D15 an enum that contains itself"
  D.fits me
  need (1 ≤ s.variants.length && s.variants.length ≤ 256) "D16 1 to 256 variants"
  need ((s.variants.map (·.1)).eraseDups.length = s.variants.length) "D17 a variant twice"
  for v in s.variants do for f in v.2 do D.type s.params deep f; need (!D.node f) "D7 a node in a field"; need (f != .void) "D8 a field with nothing"
  need (s.common.isEmpty || s.node) "D18 fields for all variants, of what new does not make"
  let first := s.variants.head?.map (·.2.take s.common.length)
  need (s.variants.all fun v => s.common.length ≤ v.2.length && some (v.2.take s.common.length) == first) "D19 the fields that all have come first in each"
  need (s.params = 0 || !s.node) "D9 drop, next or new with type parameters"
  if s.node then D.room me s.room
def okSig (s : Sig) : R Unit := do
  for t in s.ret :: s.params do D.fits t
  for t in s.params do D.type 0 deep t; need (!D.node t) "D20 a node as an argument"; need (t != .void) "D21 an argument that is nothing"
  D.type 0 deep s.ret
  need (!D.node s.ret) "D22 a node as a result"
  need (match s.ret with | .clo .. => false | _ => true) "D23 a closure as a result"
  need (!(s.name.endsWith "main" && s.root) || ((match s.params with | [] => true | [.slice (.slice .u8 false) _] => true | _ => false) && (s.ret == .void || s.ret == .u8))) "D24 main"
  for f in s.from_.getD [] do need (f < s.params.length) "D25 from what is no parameter"
def okGlobal (g : Global) : R Unit := do
  D.type 0 deep g.ty
  D.fits g.ty
  need (!D.node g.ty && g.ty != .void) "D26 a node as a global"
  need (D.stays g.ty) "D27 a global with a list of more than numbers"
  need (!D.some_ (fun | .lent .. | .clo .. => true | _ => false) deep g.ty) "D28 a global with a &"
def ok : R Unit := do
  for i in [0:D.structs.size] do okStruct D i (D.structs[i]!)
  for i in [0:D.enums.size] do okEnum D i (D.enums[i]!)
  for s in D.sigs do okSig D s
  for g in D.globals do okGlobal D g
end Defs
/-! ## Functions -/
/-- What is there at a place in a function. -/
structure At where
  /-- the variables that have a name here -/
  live : List Nat
  /-- how many loops are around, and whether a condition that takes owners is -/
  loops : Nat
  ret : Ty
  level : Nat
  deriving Inhabited
variable (F : Fn)
def var (A : At) (v : Nat) : R LVar := do
  let some x := F.vars[v]? | .error "V1 no such variable"
  need (A.live.contains v) s!"V2 a variable outside of where it is: {x.name}"
  return x
mutual
/-- Whether it is a place in memory. -/
partial def TE.place : TE → Bool
  | .mk k _ => match k with
    | .local _ | .global _ | .deref _ => true
    | .index _ _ false => true
    | .index a _ true | .field a _ => a.place
    | _ => false
/-- One that is there as long as the statement. -/
partial def TE.lasts : TE → Bool
  | .mk k _ => match k with
    | .local _ | .global _ | .deref _ | .index _ _ false => true
    | .index a _ true | .field a _ => a.lasts
    | _ => false
end
mutual
/-- Whether what this slice shows may be written: it is one to write through, or it was just made of a place that may change.
`b`: the statements in front of it. -/
partial def TE.writes (b : List TS) (e : TE) : Bool := match e.k with
  | .do_ b x => x.writes b
  | .slice p _ | .bin _ p _ | .half p _ => (match e.ty with | .slice _ true => true | _ => p.writes b)
  | .str n => F.texts.getD n 1 = 0
  | .addr a _ => (a.open_).isOk
  | .local v => match b.findSome? (fun | .init (.mk (.local w) _) x => if v = w then some x else none | _ => none) with
    | some x => x.writes b
    -- The compiler's own name for a slice says only how that is used: what it was made of was asked before.
    | none => match e.ty with | .slice _ m => m || (F.vars.getD v default).kind == .made | _ => true
  | _ => match e.ty with | .slice _ m => m | _ => true
/-- This place may be written to: no name that does not change, nothing behind a & or a slice that is only for reading. -/
partial def TE.open_ (e : TE) : R Unit := match e.k with
  | .local v => match F.vars[v]? with | some x => need (x.mutable || x.kind != .named) s!"W1 {x.name} does not change" | _ => .error "V1 no such variable"
  | .global g => match D.globals[g]? with | some x => need x.mutable s!"W2 {x.name} does not change" | _ => .error "V3 no such global"
  | .deref p => match p.ty, p.k with
    | _, .addr a _ => a.open_
    | .lent _ m, _ => need m "W3 through a & to read"
    | .ref _, _ => .ok ()
    | .ptr _, .str _ => .error "W4 into a text"
    | _, _ => .ok ()
  | .index b _ true | .field b _ => b.open_
  | .index p _ false => match p.k with
    | .str _ => .error "W4 into a text"
    | .half a _ => need (a.writes []) "W5 through a slice to read"
    | _ => .ok ()
  | _ => .error "W6 not a place"
end
/-- An integer, a pointer, a bool or a number of a variant: what `as` and a register can have. -/
def small (t : Ty) : Bool := t.int || t == .bool || Defs.pointer t || (D.niche t).isSome || D.tagOnly t
/-- A `break` for the loop around it. -/
partial def TS.breaks (b : List TS) : Bool := (b.zip (.never :: b)).any fun
  -- `break x`: the value goes to where it is wanted, then the loop is left.
  | (.break_, .set (.mk (.local _) _) _) => false
  | (s, _) => match s with
  | .break_ => true
  | .if_ _ a b => breaks a || breaks b
  | .match_ _ arms o _ => arms.any (breaks ·.2) || breaks o
  | .matchE _ arms o _ => arms.any (breaks ·.2.2) || breaks o
  | _ => false
/-- Whether control gets to the end of it. -/
partial def TS.leaves (goal : Bool := false) (b : List TS) : Bool := b.any fun
  | .return_ _ | .never => true
  | .break_ | .continue_ => goal
  | .expr (.mk (.panic _) _) => true
  | .if_ _ a b => leaves goal a && leaves goal b
  | .match_ _ arms o full => arms.all (leaves goal ·.2) && (full || leaves goal o)
  | .matchE _ arms o full => arms.all (leaves goal ·.2.2) && (full || leaves goal o)
  | .loop _ s => s
  | _ => false
mutual
/-- The expression is of its type, and so are its parts. -/
partial def exp (A : At) (e : TE) : R Unit := do
  let t := e.ty
  let is (x : Ty) (what : String) : R Unit := need (x.gives t) what
  match e.k with
  | .int n =>
    if t.int || t == .bool then need (t.range.1 ≤ n && n ≤ t.range.2) "E1 a number outside of its type"
    else match t with
      | .enum i a => need (if (D.niche t).isSome then n = 0 else D.tagOnly t && 0 ≤ n && n < (D.variants i a).length) "E2 a number for a variant"
      | .void => .ok ()
      -- `272 as *u8`: where a raw pointer leads, nobody knows.
      | .ptr _ => .ok ()
      | _ => need (n = 0 && Defs.pointer t) "E3 a number of another type"
  -- The address in a & is a pointer for the compiler, and for `as`.
  | .local v => do let x := (← var F A v).ty; need (x.gives t || match x, t with | .lent x _, .ptr y => x == y | _, _ => false) "E4 the type of a variable"
  | .global g => match D.globals[g]? with | some x => is x.ty "E5 the type of a global" | _ => .error "V3 no such global"
  | .str n => do need (n < F.texts.size) "E6 no such text"; is (.ptr .u8) "E7 the type of a text"
  | .deref a => do
    exp A a
    match a.ty with | .ptr x | .ref x | .lent x _ => is x "E8 the type of what a pointer leads to" | _ => .error "E9 behind what is no pointer"
  | .index a i p => do
    exp A a; exp (← after A a) i
    need i.ty.int "E10 an index is an integer"
    match a.ty, p with | .arr _ x, true | .ptr x, false => is x "E11 the type of an element" | _, _ => .error "E12 an index into what has no elements"
  | .field a n => do
    exp A a
    match a.ty with
    | .struct i l => match (D.fields i l)[n]? with | some x => is x "E13 the type of a field" | none => .error "E14 no such field"
    | .enum i l => do
      let d := D.enums.getD i default
      need (d.node && n < d.common.length) "E15 a field that not all variants have"
      is (((D.variants i l).headD []).getD n .void) "E13 the type of a field"
    | .list k x => need (match n with | 0 => t == (if k < 256 then .u8 else .u16) | 1 => t == .arr k x | _ => false) "E16 the parts of a list"
    | _ => .error "E14 no such field"
  | .bin op a b => do
    -- What `let` names on the left of && is there on the right.
    exp A a; exp (← if op = .lAnd then after A a else pure A) b
    match op with
    | .lAnd | .lOr => need (a.ty == .bool && b.ty == .bool && t == .bool) "E17 && and || are of bool"
    | .shl | .shr => need (a.ty.int && a.ty == t && b.ty == .u8) "E18 a shift is of an integer, by a u8"
    | .add | .sub => match a.ty with
      | .ptr _ => need (b.ty.int && t == a.ty) "E19 a step of a pointer"
      | _ => need (a.ty.int && a.ty.word == b.ty.word && a.ty.word == t.word) "E20 two integers of one type"
    | .mul | .div | .rem | .and | .or | .xor => need (a.ty.int && a.ty.word == b.ty.word && a.ty.word == t.word) "E20 two integers of one type"
    | .eq | .ne => need (a.ty == b.ty && t == .bool && small D a.ty) "E21 what == compares"
    | .lt | .le | .gt | .ge => need (a.ty.word == b.ty.word && t == .bool && (a.ty.int || match a.ty with | .ptr _ => true | _ => false)) "E22 what has an order"
  | .un op a => do
    exp A a
    need (a.ty == t && (if op = .lNot then t == .bool else t.int)) "E23 the one side of an operator"
  | .cast a => do
    -- `as` makes a raw pointer of a &.
    match a.k, a.ty with
    | .local _, _ => exp A a
    | k, .ptr x => do if (exp A a).isOk then pure () else exp A (.mk k (.lent x false))
    | _, _ => exp A a
    need (small D a.ty && (small D t) || a.ty.wide && t.wide) "E24 what as makes of it"
  | .call f l => do
    let s ← D.sig f "E25 no such function"
    args A s.params l
    is s.ret "E26 the type of a result"
  | .addr a m => do
    exp A a
    need a.lasts "E27 the address of what has no place"
    match t with
    | .lent x n => do need (x == a.ty && (m || !n)) "E28 the type of an address"; if m then a.open_ D F
    | .ptr x => need (x == a.ty || (match a.ty with | .arr _ y => x == y | _ => false)) "E28 the type of an address"
    | _ => .error "E28 the type of an address"
  | .make v l => do
    match t, v with
    | .struct i a, none => args A (D.fields i a) l
    | .enum i a, some n => match (D.variants i a)[n]? with | some f => args A f l | none => .error "E29 no such variant"
    | _, _ => .error "E30 made as another kind"
  | .replace p v => do
    exp A p; exp A v; p.open_ D F
    need (p.ty == t && v.ty.gives t) "E31 replace gives what was there"
  | .func f => do let s ← D.sig f "E25 no such function"; need (t == .fn s.params s.ret) "E32 the type of a function"
  | .callP f l => do
    exp A f
    match f.ty with
    | .fn p r | .clo p r => do args A p l; is r "E26 the type of a result"
    | _ => .error "E33 a call of what is no function"
  | .closure n => match F.clos[n]? with
    | none => .error "E34 no such closure"
    | some c => do
      match t with
      | .clo p r => need ((p, r) == c.sig) "E35 the type of a closure"
      | .fn p r => do need ((p, r) == c.sig) "E35 the type of a closure"; need c.caught.isEmpty "E36 a function value with outer variables"
      | _ => .error "E35 the type of a closure"
      need (c.parent = A.level) "E37 a closure of another function"
      need (c.params.length = c.sig.1.length) "E38 the parameters of a closure"
      for (v, x) in c.params.zip c.sig.1 do need ((F.vars.getD v default).ty == x) "E38 the parameters of a closure"
      for v in c.caught do discard <| var F A v
      body { live := c.params ++ A.live, loops := 0, ret := c.sig.2, level := n + 1 } c.body
  | .plain a => do exp A a; need (match a.ty, t with | .fn p r, .clo q s => p == q && r == s | _, _ => false) "E39 a function where one is lent"
  | .at_ | .is_ => .error "E40 only while the code is made"
  | .do_ b x => do
    let A ← stmts A b
    exp A x
    need (x.ty.gives t || t == .void || (match x.ty, t with | .slice a _, .slice b _ => a == b | _, _ => false)) "E41 the value of a block"
  | .slice p n => do
    exp A p; exp A n
    match p.ty, t with
    | .ptr x, .slice y _ | .lent x _, .slice y _ => need (x == y || match x with | .arr _ z => z == y | _ => false) "E42 the elements of a slice"
    | _, _ => .error "E42 the elements of a slice"
    need (n.ty == .u16 || n.ty == .usize) "E43 the length of a slice"
    if let .slice _ true := t then need (p.writes D F []) "W7 a slice to write through, made of what is only for reading"
  | .half a at_ => do
    exp A a
    match a.ty with
    | .slice x _ => need (if at_ then t == .ptr x else t == .u16 || t == .usize) "E44 the halves of a slice"
    | _ => .error "E44 the halves of a slice"
  | .empty => need (match t with | .list .. => true | _ => false) "E45 [] is a list"
  | .panic a => do exp A a; need (a.ty == .ptr .u8) "E46 panic shows a text"
  | .check a b _ => do
    exp A a; exp A b
    need (a.ty.int && b.ty.int && a.ty.word == t.word) "E47 a check is of integers"
  | .show_ a _ l => do exp A a; for x in l do exp A x
partial def args (A : At) (p : List Ty) (l : List TE) : R Unit := do
  need (p.length = l.length) "A1 the number of values"
  for (t, x) in p.zip l do do
    exp A x
    need (x.ty == t) "A2 a value of another type"
/-- A block that is all of a function. -/
partial def body (A : At) (b : List TS) : R Unit := do
  discard <| stmts A b
  need (A.ret == .void || TS.leaves false b) "S1 the end without a value"
partial def block (A : At) (b : List TS) : R Unit := do discard <| stmts A b
partial def stmts (A : At) : List TS → R At
  | [] => .ok A
  | s :: r => do stmts (← stmt A s) r
/-- What takes the value: a place of that type. -/
partial def fits (l e : TE) (what : String) : R Unit := need (e.ty.gives l.ty) what
partial def binds (A : At) (from_ : TE) (f : List Ty) (l : List (Nat × Nat)) : R (List Nat) := l.mapM fun (v, n) => do
  let some x := F.vars[v]? | .error "V1 no such variable"
  let some t := f[n]? | .error "S2 no such part"
  match x.lent with
  | .no => need (t.gives x.ty) "S3 the type of a name for a part"
  | m => do
    need (x.ty == .lent t (m = .write) || (match x.ty with | .lent y k => t.gives y && k = (m = .write) | _ => false)) "S4 the type of a name that lends a part"
    need from_.lasts "S5 a part lent of what has no place"
    if m = .write then from_.open_ D F
  return v
partial def stmt (A : At) (s : TS) : R At := do
  match s with
  | .update l e => do exp A l; exp A e; l.open_ D F; fits l e "S6 what is written is of another type"; return A
  | .set l e => do
    -- The count of a chain that has no turn is not begun.
    let A := match l.k with | .local v => if l.ty.int then { A with live := v :: A.live } else A | _ => A
    exp A l; exp A e
    -- Whether a name as a whole may change, the syntax says: here a chain sets those that it counts and gathers with.
    if let .local _ := l.k then pure () else l.open_ D F
    fits l e "S6 what is written is of another type"; return A
  | .init l e => do
    unless (match e.k with | .int n => e.ty.int && n = e.ty.range.2 + 1 | _ => false) do exp A e
    match l.k with
    | .local v => do
      -- A chain that counts down begins one above.
      if let .int n := e.k then if e.ty.int && n = e.ty.range.2 + 1 then return { A with live := v :: A.live }
      let some x := F.vars[v]? | .error "V1 no such variable"
      need (x.level = A.level) "V4 a variable of another function"
      need (x.ty.gives l.ty || match x.ty, l.ty with | .lent x _, .ptr y => x == y | _, _ => false) "E4 the type of a variable"
      fits l e "S7 the first value is of another type"
      return { A with live := v :: A.live }
    | .deref p => do
      exp A p
      need (match p.ty with | .ref _ => true | _ => false) "S8 only a node is begun behind an address"
      need (match e.k with | .make .. => true | _ => false) "S9 a node begins as what it is made as"
      need (match p.ty with | .ref t => e.ty == t && l.ty == t | _ => false) "S7 the first value is of another type"
      return A
    | _ => .error "S10 what begins is a variable or a node"
  | .expr e => do exp A e; return A
  | .if_ c a b => do cond A c; let B ← after A c; join B [(a, ← stmts B a), (b, ← stmts B b)]
  | .while_ c b => do cond A c; block { ← after A c with loops := A.loops + 1 } b; return A
  | .loop b s => do need (!s || !TS.breaks b) "S31 a loop that nothing leaves, with a break"; block { A with loops := A.loops + 1 } b; return A
  | .steps c _ b d => do
    let B := { A with loops := A.loops + 1 }
    let mut B := B
    if let some c := c then do cond B c; B ← after B c
    let C ← stmts B b
    block C d
    return A
  | .for_ v lo hi b => do
    -- The end is one that the name never has: `-128..128`.
    exp A lo; unless (match hi.k with | .int n => hi.ty.int && n = hi.ty.range.2 + 1 | _ => false) do exp A hi
    let some x := F.vars[v]? | .error "V1 no such variable"
    need (x.ty.int && lo.ty == x.ty && hi.ty == x.ty) "S11 the ends of a range"
    block { A with live := v :: A.live, loops := A.loops + 1 } b
    return A
  | .each p v a n b => do
    exp A a
    let some x := F.vars[p]? | .error "V1 no such variable"
    let el ← match a.ty, n with
      | .arr k t, m => do need (k = m) "S12 the length of what is gone over"; pure t
      | .slice t _, 0 => pure t
      | _, _ => .error "S13 what a for goes over"
    match x.ty with
    | .ptr t => do need (t == el) "S14 the type of an element's address"; need v.isSome "S15 an element by its value"
    | .lent t m => do
      need (el.gives t) "S14 the type of an element's address"
      if m && a.lasts then match a.ty with | .slice _ c => need c "W5 through a slice to read" | _ => a.open_ D F
    | _ => .error "S14 the type of an element's address"
    if let some v := v then need (el.gives (F.vars.getD v default).ty) "S16 the type of an element"
    block { A with live := p :: v.toList ++ A.live, loops := A.loops + 1 } b
    return A
  | .match_ e arms o full => do
    exp A e
    need (e.ty.int || e.ty == .bool) "S17 numbers are matched with a number"
    let ks : List Int := (arms.map (·.1)).flatten
    need (ks.eraseDups.length = ks.length) "S18 a key twice"
    for k in ks do need (e.ty.range.1 ≤ k && k ≤ e.ty.range.2) "S19 a key outside of its type"
    need (!full || ks.length = (e.ty.range.2 - e.ty.range.1 + 1).toNat) "S20 full, but not all keys are there"
    let mut l := []
    for a in arms do l := (a.2, ← stmts A a.2) :: l
    join A ((o, ← stmts A o) :: l)
  | .matchE e arms o full => do
    exp A e
    let .enum i a := e.ty | .error "S21 variants of what is no enum"
    let v := D.variants i a
    let ks : List Int := (arms.map (·.1)).flatten
    need (ks.eraseDups.length = ks.length) "S18 a key twice"
    for k in ks do need (0 ≤ k && k < v.length) "S22 no such variant"
    need (!full || ks.length = v.length) "S20 full, but not all keys are there"
    let mut ends := []
    for (l, bs, b) in arms do
      let mut live := A.live
      for k in l.take 1 do live := (← binds A e (v.getD k.toNat []) bs) ++ live
      -- With `|`, each name is a value of the same type in the same place in all of them.
      for k in l.drop 1 do for (x, n) in bs do
        let f0 := v.getD (l.headD 0).toNat []
        let f := v.getD k.toNat []
        need ((List.range f.length).any fun m => f[m]? == f0[n]? && ((f.take m).map (D.size Defs.deep)).sum = ((f0.take n).map (D.size Defs.deep)).sum) s!"S23 variants with | that differ in {x}"
      ends := (b, ← stmts { A with live := live } b) :: ends
    join A ((o, ← stmts A o) :: ends)
  | .break_ | .continue_ => do need (0 < A.loops) "S24 break outside of a loop"; return A
  | .return_ e => do
    match e with
    | none => need (A.ret == .void) "S25 return without a value"
    | some x => do exp A x; need (x.ty == A.ret && A.ret != .void) "S26 the type of a returned value"
    return A
  | .take e bs => do
    exp A e
    let .struct i a := e.ty | .error "S27 apart what is no struct"
    return { A with live := (← binds A e (D.fields i a) bs) ++ A.live }
  | .never | .fail => return A
  | .decl v => do
    let some x := F.vars[v]? | .error "V1 no such variable"
    need (x.level = A.level) "V4 a variable of another function"
    need (x.kind != .named || !D.points Defs.deep x.ty) "S28 a pointer without a value"
    return { A with live := v :: A.live }
  | .end_ l => return { A with live := A.live.filter (!l.contains ·) }
  | .point _ => .error "S29 only while moves is at work"
/-- Behind a choice there are the names of those ways that go on. Whether one of them has a value then, the machine asks. -/
partial def join (A : At) (l : List (List TS × At)) : R At :=
  let l := l.filter fun x => !TS.leaves true x.1
  return if l.isEmpty then A else { A with live := (l.map (·.2.live)).flatten.eraseDups }
/-- What a condition names is there behind it. -/
partial def after (A : At) (c : TE) : R At := match c.k with
  | .do_ b x => do after (← stmts A b) x
  | .bin _ a b => do after (← after A a) b
  | .un _ a | .cast a | .deref a | .field a _ | .half a _ => after A a
  | .index a i _ => do after (← after A a) i
  | _ => .ok A
partial def cond (A : At) (c : TE) : R Unit := do exp A c; need (c.ty == .bool) "S30 a condition is a bool"
end
def Fn.ok : R Unit := do
  let s ← D.sig F.id "E25 no such function"
  need (F.params = s.params.length) "A1 the number of values"
  for i in [0:F.params] do need ((F.vars.getD i default).ty == s.params.getD i .void) "F1 the type of a parameter"
  for v in F.vars do do
    D.type 0 Defs.deep v.ty
    D.fits v.ty
    need (!D.node v.ty) "F2 a node in a variable"
    need (v.ty != .void) "F3 a variable that is nothing"
    need (match v.lent, v.ty with | .no, _ => true | .read, .lent _ false => true | .write, .lent _ true => true | _, _ => false) "F4 how a name is lent"
  _root_.Ku.body D F { live := List.range F.params, loops := 0, ret := s.ret, level := 0 } F.body
  need (!s.never || TS.leaves false F.body) "F5 the end of a function that never comes back"
end Ku
