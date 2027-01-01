import Ku.NumRight
import Ku.Theorems
import Ku.Judge
/-! # What the judge knows is so

`Cov` says when a fact of the judge (`Fact`) is right for memory as it is at an event of a function: that is what every event has
to keep. Then: nothing is lost where ways meet (`has`, `join`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-! ## What names stand for -/
mutual
def same : Ty → Ty → Bool
  | .u8, .u8 | .i8, .i8 | .u16, .u16 | .i16, .i16 | .u32, .u32 | .i32, .i32 | .usize, .usize | .bool, .bool | .void, .void => true
  | .ptr a, .ptr b | .ref a, .ref b => same a b
  | .lent a m, .lent b n | .slice a m, .slice b n => m == n && same a b
  | .arr m a, .arr n b | .list m a, .list n b => m == n && same a b
  | .fn p r, .fn q s | .clo p r, .clo q s => sameL p q && same r s
  | .struct i a, .struct j b | .enum i a, .enum j b => i == j && sameL a b
  | .param m, .param n | .var m, .var n => m == n
  | _, _ => false
def sameL : List Ty → List Ty → Bool
  | [], [] => true
  | a :: p, b :: q => same a b && sameL p q
  | _, _ => false
end
mutual
theorem same_eq : ∀ a b, same a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [same, Bool.and_eq_true, beq_iff_eq] at h <;> try (first | rfl | simp at h)
  all_goals first
    | (rw [same_eq _ _ h])
    | (rw [h.1, same_eq _ _ h.2])
    | (rw [h.1, sameL_eq _ _ h.2])
    | (rw [sameL_eq _ _ h.1, same_eq _ _ h.2])
    | (rw [h])
theorem sameL_eq : ∀ a b, sameL a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [sameL, Bool.and_eq_true] at h <;> try (first | rfl | simp at h)
  rw [same_eq _ _ h.1, sameL_eq _ _ h.2]
end
def isNum (t : Ty) : Bool := t.int || match t with | .bool | .void => true | _ => false
/-- A value that leads nowhere fits this type. `H`: something in it may be missing. -/
def value (D : Defs) (H : Bool) : Nat → Val → Ty → Bool
  | 0, _, _ => false
  | _, .none, _ => H
  | _, .int _, t | _, .junk, t => isNum t
  | _, .ref 0 [] _ (some (0, 0)) _ false, .slice .. => true
  | d + 1, .tup l, .arr n u => l.length == n && l.all fun v => value D H d v u
  | d + 1, .tup l, .struct i a => l.length == (D.fields i a).length && (l.zip (D.fields i a)).all fun (v, t) => value D H d v t
  | d + 1, .list l n, .list m u => l.length == m && n ≤ l.length && l.all fun v => value D H d v u
  | d + 1, .alt n l, .enum i a => match (D.variants i a)[n]? with | some ts => l.length == ts.length && (l.zip ts).all fun (v, t) => value D H d v t | none => false
  | _, _, _ => false
/-- What is there if nobody asked: only numbers may be anything. -/
def rawOk (D : Defs) (raw : Option Shp) (t : Ty) : Bool := match raw with | none => true | some z => value D false 60 z.junk t
/-- Another variant of it is another thing: not all that is in it is numbers. What is in an enum of numbers is taken for what is asked for. -/
def hard (D : Defs) (i : Nat) (a : List Ty) : Bool := (D.variants i a).any (!·.isEmpty) && !(D.variants i a).flatten.all (D.numbers Defs.deep)
/-- One step into a type. A field of an enum, without a word of which variant, is there only in a node; one of a variant that nobody
asked for has to be a number. -/
def tySel (D : Defs) : Ty → Sel → Option Ty
  -- nobody but the library looks into a mark
  | .struct i a, .part n => if (Mean.isMark D (.struct i a)).isSome then none else (D.fields i a)[n]?
  | .enum i a, .part n => match ((D.variants i a).headD [])[n]? with
    | some u => if (D.variants i a).all fun ts => match ts[n]? with | some c => same c u | none => false then some u else none
    | none => none
  | .arr _ t, .idx _ | .list _ t, .idx _ => some t
  | .enum i a, .in_ t n raw => match ((D.variants i a)[t]?).bind (·[n]?) with
    | some u => if rawOk D raw u && (raw.isSome || hard D i a) then some u else none
    | none => none
  | _, _ => none
def tyAt (D : Defs) : Ty → List Sel → Option Ty
  | t, [] => some t
  | t, s :: r => (tySel D t s).bind (tyAt D · r)
/-- An object: its type, and whether it is a node, or a text. -/
structure Is_ where
  ty : Ty
  node : Bool := false
  text : Bool := false
/-- All objects: how many there are, and what each is. -/
structure Objs where
  n : Nat
  of : Nat → Is_
instance : CoeFun Objs fun _ => Nat → Is_ := ⟨Objs.of⟩
/-- What the types say of a program. -/
structure World where
  D : Defs
  /-- variable `x` of function `k`, also one that lies outside of it -/
  ty : Nat → Nat → Ty
  params : Nat → List Ty
  ret : Nat → Ty
  globs : Nat
  glob : Nat → Ty
  /-- there are no nodes, marks, functions as values and pointers of the source in this program: then none is in memory (`Fits`, `Mem`) -/
  bare : Bool := false
structure Ref where
  o : Nat
  way : List Sel
  w : Bool
  s : Option (Nat × Nat)
  born : Nat
  node : Bool
/-- One call of a function: what was there when it began. -/
structure Call where
  /-- so many objects were there: what was made since is its own, or of those it calls -/
  start : Nat
  /-- how many global variables there are -/
  globs : Nat
  /-- the references by which `x` of the caller leads there: `d` of them, one after the other -/
  outs : Nat → Nat → Ref → Prop
  /-- by `d` references `x` of the caller may lead to where this loan leads, and nothing turns into something else there (`Firm`), if somebody
  else put a reference there since: behind a global variable or a node lies what the tables say -/
  near : Nat → Nat → Loan → Prop
  /-- the variables of this call; the others are of somebody else -/
  mine : Nat → Bool
  /-- the places whose references are looked at here, and those of this call; of the others nobody knows whether something is there still -/
  hot : Loc → Prop
  /-- the global variables whose value from before is looked at here (`Sum.needs`): one that is set first may lead to what is gone when this begins -/
  asks : Nat → Prop
  /-- where this function has a reference to something in an enum or a list (`Sum.inner`) -/
  inner : List (Loc × Nat)
  S : World
  /-- the type of each object -/
  T : Objs
  /-- **What the caller is promised** (`Since`): the objects as they were when this call began -/
  began : List Obj := []
  /-- of these: a variable that a closure has is written by its name -/
  kept : Nat → Prop := fun _ => True
  /-- the places that are written for the caller, as this function tells it (`Sum.writes`) -/
  hit : Nat → List Sel → Prop := fun _ _ => True
  /-- where it writes by this name -/
  wrote : Loc → Nat → List Sel → Prop := fun _ _ _ => True
  /-- what it tells of what it puts somewhere (`Sum.stores`) -/
  puts : Loc → Loan → Prop := fun _ _ => True
  /-- the references that none of these writes breaks, and that lead somewhere when it begins -/
  safe : Ref → Prop := fun _ => False
/-- By `d` references `x` may lead to this place by somebody else's hands. -/
def Call.firm (g : Call) (x d : Nat) (l : Loc) : Prop := ∃ a, g.near x d a ∧ a.loc = l
variable (g : Call) (ρ : Env) (st : St)
/-- The object is one of those that `l` stands for. -/
def Is : Loc → Nat → Prop
  | .var x, o => ρ.lookup x = some o
  | .glob n, o => o = n ∧ n < g.globs
  | .out x d, o => ∃ k, g.outs x d k ∧ k.o = o
  | .node, o => ∃ b, st.objs[o]? = some b ∧ b.arena.isSome
  | .text, o => (g.T o).text = true
  -- nothing is said of programs that follow a pointer of the source
  | .raw, _ => False
/-- The step into an element of a list. -/
def cellOf (D : Defs) (t : Ty) : S := if D.numbers Defs.deep t then .elem else .cell
/-- The judge's step for this one of the machine, from a thing of this type. -/
def Stp (D : Defs) : Ty → S → Sel → Prop
  | _, .part n, .part m => n = m
  | .arr .., x, .idx _ => x = .elem
  | .list _ t, x, .idx _ => x = cellOf D t
  | .enum i _, .in_ e t n, .in_ u m raw => e = (if raw.isSome then 0 else i + 1) ∧ t = u ∧ n = m
  | _, _, _ => False
/-- Where the way of the judge ends; `b`: a slice leads there, so it is of some of the elements. -/
def endOf (D : Defs) (b : Bool) : Ty → List S
  | .list _ t => if b && !D.numbers Defs.deep t then [.run] else []
  | _ => []
/-- The way of the judge is this one, in a thing of this type. -/
def Along (D : Defs) (b : Bool) : Ty → List S → List Sel → Prop
  | t, w, [] => w = endOf D b t
  | t, x :: r, y :: s => Stp D t x y ∧ ∃ u, tySel D t y = some u ∧ Along D b u r s
  | _, [], _ :: _ => False
mutual
/-- All references in a value. -/
def refs : Val → List Ref
  -- a slice with nothing in it that was never given a value leads nowhere
  | .ref 0 [] _ (some (0, 0)) _ false => []
  | .ref o w wr s b n => [⟨o, w, wr, s, b, n⟩]
  | .tup l | .alt _ l | .own _ l | .list l _ => refsL l
  | .none | .junk | .int _ | .code .. | .mark .. => []
def refsL : List Val → List Ref
  | [] => []
  | v :: r => refs v ++ refsL r
end
mutual
/-- The functions in it, with the variables of others that they have. -/
def codesOf : Val → List (Nat × List (Nat × Nat))
  | .code k l => [(k, l)]
  | .tup l | .alt _ l | .own _ l | .list l _ => codesL l
  | .none | .junk | .int _ | .ref .. | .mark .. => []
def codesL : List Val → List (Nat × List (Nat × Nat))
  | [] => []
  | v :: r => codesOf v ++ codesL r
end
/-- What this way goes through that may be something else then: variants, by the enum, and lists of more than numbers. -/
def marksOf (D : Defs) : Ty → List Sel → List Nat
  | _, [] => []
  | t, s :: k => (match t, s with | .enum i _, .in_ _ _ raw => if raw.isSome then [] else [i] | .list _ u, .idx _ => if D.numbers Defs.deep u then [] else [CELLS] | _, _ => []) ++ match tySel D t s with | some u => marksOf D u k | none => []
/-- Where it leads by the types, also into what a slice shows. -/
def Ext (k : Ref) (e : List Sel) : Prop := e = [] ∨ ∃ i n j, k.s = some (i, n) ∧ j < n ∧ e = [.idx (i + j)]
/-- Nothing on its way may be something else then. -/
def Plain (D : Defs) (t : Ty) (k : Ref) : Prop := ∀ e, (e = [] ∨ k.s.isSome = true ∧ ∃ i, e = [.idx i]) → marksOf D t (k.way ++ e) = []
/-- What lies there may be led into only where nothing turns into something else: nobody else follows who leads there. -/
def Still : Loc → Prop | .glob _ | .node | .text => True | _ => False
/-- It leads to such a place. -/
def Firm (k : Ref) : Prop := (k.o < g.globs ∨ (g.T k.o).text = true ∨ (g.T k.o).node = true) ∧ Plain g.S.D (g.T k.o).ty k
/-- It is what this place stands for: a global variable, a text, a node. -/
def Spot : Loc → Ref → Prop
  | .glob n, k => k.o = n ∧ n < g.globs
  | .text, k => (g.T k.o).text = true
  | .node, k => (g.T k.o).node = true
  | _, _ => False
/-- What a reference shows: one thing, or some of them, one like the other. -/
def Sees (D : Defs) (t : Ty) (k : Ref) (u : Ty) : Prop := ∃ v, tyAt D t k.way = some v ∧ if k.s.isSome then ∃ e, tySel D v (.idx 0) = some e ∧ u = .arr 0 e else u = v
/-- Where the way of a loan of the tables begins. -/
def Start : Loc → Ref → Prop
  | .glob n, k => k.o = n ∧ n < g.globs ∧ k.way = [] ∧ k.s = none
  | .text, k => (g.T k.o).text = true ∧ k.way = [] ∧ k.s = none
  | .node, k => (g.T k.o).node = true ∧ Plain g.S.D (g.T k.o).ty k
  | _, _ => False
/-- This loan of the tables tells this reference. -/
def Near (a : Loan) (k : Ref) : Prop := (∃ k0 t r, Start g a.loc k0 ∧ k0.o = k.o ∧ k.way = k0.way ++ r ∧ (k0.s.isSome = true → r = [] → k.s.isSome = true) ∧
  Sees g.S.D (g.T k.o).ty k0 t ∧ Along g.S.D k.s.isSome t a.way r) ∧ insides a.way = []
/-- So it may be that `x` leads to it by somebody else's hands. -/
def ByOther (x d : Nat) (l : Loc) (k : Ref) : Prop := ∃ a, g.near x d a ∧ a.loc = l ∧ Near g a k
theorem ByOther.firm {g : Call} (h : ByOther g x d l k) : g.firm x d l := have ⟨a, h1, h2, _⟩ := h; ⟨a, h1, h2⟩
/-- Where the way of a loan begins. -/
def From : Loc → Ref → Prop
  | .var x, k => ρ.lookup x = some k.o ∧ k.way = [] ∧ k.s = none
  | .glob n, k => k.o = n ∧ n < g.globs ∧ k.way = [] ∧ k.s = none
  | .text, k => (g.T k.o).text = true ∧ k.way = [] ∧ k.s = none
  -- what lies there may have been put there by the hands of somebody else (`Firm`)
  | .out x d, k => g.outs x d k ∨ ∃ l, ByOther g x d l k ∧ 2 ≤ d ∧ Spot g l k ∧ Firm g k
  | .node, k => (g.T k.o).node = true ∧ Plain g.S.D (g.T k.o).ty k
  | .raw, _ => False
/-- The way of this loan is this one. `b`: a slice leads there. -/
def Way (l : Loan) (b : Bool) (o : Nat) (way : List Sel) : Prop := ∃ k t r, From g ρ l.loc k ∧ k.o = o ∧ way = k.way ++ r ∧ (k.s.isSome = true → r = [] → b = true) ∧
  Sees g.S.D (g.T o).ty k t ∧ Along g.S.D b t l.way r
/-- It is a place of this call alone. -/
def mineOf (g : Call) : Loc → Bool | .var x => g.mine x | _ => false
/-- This reference is told by this loan. -/
def Tells (a : Loan) (r : Ref) : Prop := Way g ρ a r.s.isSome r.o r.way ∧ (Still a.loc → insides a.way = []) ∧ (mineOf g a.loc = false → ∀ m ∈ insides a.way, (a.loc, m) ∈ g.inner)
/-- There is something where it leads; of a slice: each of its elements, also those of a list that do not count any more. -/
def Leads (r : Ref) : Prop := ∃ v, st.read { o := r.o, way := r.way } = .ok v ∧ v ≠ .none ∧ ∀ i n, r.s = some (i, n) → ∀ j, j < n → ∃ y, v.sel (.idx (i + j)) = .ok y ∧ y ≠ .none
/-- What a value is made of. -/
def parts : Val → List Val
  | .tup l | .alt _ l | .own _ l | .list l _ => l
  | _ => []
/-- Which variant it is, and one more. -/
def tagOf : Val → Nat | .alt t _ => t + 1 | _ => 0
/-- The part of it at this place: a place is named by the variant and the number of the part, whatever the step is called. -/
def down : Val → List (Nat × Nat) → Option Val
  | v, [] => some v
  | v, (c, n) :: p => if c = tagOf v then match (parts v)[n]? with | some u => down u p | none => none else none
/-- This step goes there. -/
def sits : Sel → Nat × Nat → Prop | .part n, q | .idx n, q => q.2 = n | .in_ t n _, q => q = (t + 1, n)
/-- This place is where that way leads, or in it. -/
def Covers : List Sel → List (Nat × Nat) → Prop
  | [], _ => True
  | s :: w, q :: p => sits s q ∧ Covers w p
  | _ :: _, [] => False
theorem covers_app : ∀ {a b : List Sel} {p : List (Nat × Nat)}, Covers (a ++ b) p → Covers a p
  | [], _, _, _ => by unfold Covers; trivial
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => ⟨h.1, covers_app h.2⟩
/-- The reference at this place of a value. -/
def RefAt (v : Val) (p : List (Nat × Nat)) (r : Ref) : Prop := ∃ u, down v p = some u ∧ parts u = [] ∧ r ∈ refs u
/-- This place is one where the caller's references lead, and something is written there by this name. -/
def PutAt (l : Loc) (o : Nat) (p : List (Nat × Nat)) : Prop := match l with
  | .out x d => (∃ k, g.outs x d k ∧ k.o = o ∧ Covers k.way p) ∧ ∃ w, g.wrote l o w ∧ Covers w p
  | _ => False
/-- The judge knows of this loan that it is there. -/
def HeldAt (f : List (Loc × VF)) (l : Loc) (m : Loan) : Prop := ∃ u, (l, u) ∈ f ∧ m ∈ u.loans
/-- What is put there by this name is good still. -/
def FineAt (f : List (Loc × VF)) (l : Loc) : Prop := ∀ u w, (l, u) ∈ f → u.has ≠ .bad w
/-- It leads to where nothing turns into something else, and there is something. Of nodes nothing is said here. -/
def Fast (r : Ref) : Prop := (g.T r.o).node = true ∨ (Firm g r ∧ Leads st r)
/-- It was put there since, as it is told. -/
def PutIn (f : List (Loc × VF)) (o : Nat) (p : List (Nat × Nat)) (r : Ref) : Prop := (o < g.globs ∧ Fast g st r) ∨
  ∃ l m, g.puts l m ∧ PutAt g l o p ∧ Tells g ρ m r ∧ HeldAt f l m ∧ (Fast g st r ∨ (r.o < g.start ∧ (FineAt f l → g.hot m.loc ∨ Firm g r → Leads st r)))
/-- **What is so of what was there before the call**: it is there still; where no write is told it is as it was; each reference in it is an
old one, or one that it tells to have put there; and what no told write breaks leads somewhere still. -/
structure Since (f : List (Loc × VF)) : Prop where
  old : ∀ (o : Nat) (b0 : Obj), g.began[o]? = some b0 → g.kept o → b0.arena = none → ∃ b : Obj, st.objs[o]? = some b ∧ b.arena = none ∧ b.live = b0.live ∧ (b0.val ≠ .none → b.val ≠ .none) ∧
    ((∀ w, ¬ g.hit o w) → b.val = b0.val) ∧ ∀ p r, RefAt b.val p r → RefAt b0.val p r ∨ PutIn g ρ st f o p r
  safe : ∀ r, g.safe r → r.o < g.start ∧ g.kept r.o ∧ (g.T r.o).node = false ∧ Leads st r
  size : g.began.length ≤ g.start
/-- By nodes alone it goes on to there. -/
inductive Reach : Ref → Ref → Prop
  | here : Reach r r
  | on : Reach r k → st.objs[k.o]? = some b → b.arena.isSome = true → l ∈ refs b.val → Reach r l
/-- There is something where it leads, and where those lead that lie there, as long as it goes by nodes. -/
def There (r : Ref) : Prop := ∀ k, Reach st r k → Leads st k
/-- What is known of a value is so. -/
structure Val' (v : Val) (a : VF) : Prop where
  empty : a.has = .none → v = .none
  full : a.has = .full → v ≠ .none
  loans : (∀ w, a.has ≠ .bad w) → ∀ r ∈ refs v, ∃ l ∈ a.loans, Tells g ρ l r
  codes : ∀ c ∈ codesOf v, c.1 ∈ a.codes ∧ ((∀ w, a.has ≠ .bad w) → ∀ p ∈ c.2, ∃ l ∈ a.loans, Is g ρ st l.loc p.2)
  /-- as long as nothing went wrong, all that it leads to is there -/
  good : a.has = .full ∨ a.has = .maybe → ∀ r ∈ refs v, ∃ l ∈ a.loans, Tells g ρ l r ∧ (g.hot l.loc ∨ Firm g r → There st r)
/-! ## Marks -/
/-- This reference is of a node of this arena that was made at that time or later. -/
def Of (a since : Nat) (r : Ref) : Prop := since ≤ r.o ∧ ∃ b, st.objs[r.o]? = some b ∧ b.arena = some a
def OfNode (r : Ref) : Prop := ∃ b, st.objs[r.o]? = some b ∧ b.arena.isSome
/-- What lies there. -/
def Lies (l : Loc) (v : Val) : Prop := match l with
  | .out x d => ∃ k b, g.outs x d k ∧ st.objs[k.o]? = some b ∧ b.live = true ∧ b.val.get k.way = .ok v
  | l => ∃ o b, Is g ρ st l o ∧ st.objs[o]? = some b ∧ b.live = true ∧ v = b.val
/-- The same, also where that is a global variable: this one may have got there by somebody else's hands. -/
def Lies' (l : Loc) (v : Val) : Prop := Lies g ρ st l v ∨ ∃ x d n, l = .out x d ∧ g.firm x d (.glob n) ∧ Lies g ρ st (.glob n) v
/-- The name of a variable in `sure`. -/
def nameOf : Loc → Option Nat | .var x => some x | .glob n => some (GLOB n) | _ => none
/-- What is known by a mark of arena `a` from `since` on. -/
structure Mark' (m : MF) (a since : Nat) : Prop where
  arena : m.arenas = [] ∨ ∃ l t o, (l, t) ∈ m.arenas ∧ Is g ρ st l o ∧ a = arena o t
  young : ∀ l v, l ≠ .raw → l ≠ .text → Lies g ρ st l v → ∀ r ∈ refs v, Of st a since r → l ∈ m.young
  sure : ∀ l x v, nameOf l = some x → Lies g ρ st l v → x ∈ m.sure → ∀ r ∈ refs v, OfNode st r → since ≤ r.o
/-! ## The whole -/
/-- One variable that is known not to be 0, or to be 0, says of others whether they have a value. -/
def Flag (x : Nat) : Option (List Nat) → Prop
  | none => ∀ v, st.var ρ x = .ok v → v = .none ∨ v = .int 0
  | some l => ∀ n, st.var ρ x = .ok (.int n) → n ≠ 0 → ∀ y ∈ l, ∃ v, st.var ρ y = .ok v ∧ v ≠ .none
/-- What a name for a number stands for. -/
def numOf (ν : Num.Key → Int) : Prop :=
  (∀ x n, st.var ρ x = .ok (.int n) → ν (.var x) = n) ∧ ∀ x o w wr i n b s, st.var ρ x = .ok (.ref o w wr (some (i, n)) b s) → ν (.len x) = (n : Int)
/-- The variant that was asked for last is this one still. -/
def Asked : Option (Place × List Nat × List Loc) → Prop
  | none => True
  | some (p, tags, v) => ∃ a, st.asked = some (p, a) ∧ (∃ l : Loan, l.loc ∈ v ∧ g.hot l.loc ∧ Way g ρ l false a.o a.way) ∧ (tags ≠ [] → ∃ t l, st.read a = .ok (.alt t l) ∧ t ∈ tags)
/-- What a mark is known by: the variable that it is in, or the parameter that leads there. -/
structure Cov (f : Fact) : Prop where
  size : ∀ x o, ρ.lookup x = some o → x < f.vs.size
  /-- what is said to have a value is there -/
  there : ∀ x, (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true
  vars : ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → Val' g ρ st b.val (f.vs.getD x {})
  /-- behind the references of the caller: what lay there when the function began, or what was put there since -/
  outs : ∀ x d v, g.hot (.out x d) → Lies g ρ st (.out x d) v → ∀ r ∈ refs v, ∃ a, (a = loan (.out x (min (d + 1) 3)) true ∨ ∃ u, (Loc.out x d, u) ∈ f.outs ∧ a ∈ u.loans) ∧ Tells g ρ a r ∧
    (.out x d ∉ f.stale → (f.old = true → OfNode st r → .out x d ∈ f.renew) → (∀ u w, (Loc.out x d, u) ∈ f.outs → u.has ≠ .bad w) ∧ g.hot a.loc ∨ Firm g r → There st r)
  marks : ∀ l n v k a s, l.mark = some n → Lies g ρ st l v → .mark k a s ∈ v.owned → ∃ m ∈ f.marks, m.var = n ∧ Mark' g ρ st m a s
  /-- nodes that were made here -/
  made : ∃ m ∈ f.marks, m.var = START ∧ (∀ l v, l ≠ .raw → l ≠ .text → Lies g ρ st l v → ∀ r ∈ refs v, OfNode st r → g.start ≤ r.o → l ∈ m.young) ∧
    ∀ l x v, nameOf l = some x → Lies g ρ st l v → x ∈ m.sure → ∀ r ∈ refs v, OfNode st r → g.start ≤ r.o
  classes : ∀ l v a, l ≠ .raw → l ≠ .text → Lies g ρ st l v → ∀ r ∈ refs v, Of st a g.start r → ∃ m ∈ f.marks, isClass m.var = true ∧ l ∈ m.young ∧ (m.arenas = [] ∨ ∃ l t o, (l, t) ∈ m.arenas ∧ Is g ρ st l o ∧ a = arena o t)
  flags : ∀ x l, (x, l) ∈ f.flags → Flag ρ st x l
  /-- if an arena began again, only what got another value since is known to be there -/
  stale : ∀ l v n, l = .glob n ∧ (n ∈ f.fresh ∨ g.asks n) ∨ (∃ x d, l = .out x d ∧ g.firm x d (.glob n) ∧ 2 ≤ d) → Lies g ρ st (.glob n) v → g.hot l → l ∉ f.stale →
    ∀ r ∈ refs v, (f.old = true → OfNode st r → l = .glob n ∧ n ∈ f.fresh ∨ l ∈ f.renew) → There st r
  nums : ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν
  last : f.last = [] ∨ ∃ l t o, (l, t) ∈ f.last ∧ Is g ρ st l o ∧ st.last = arena o t
  asked : Asked g ρ st f.asked
  /-- what the caller is promised of what was there before -/
  since : Since g ρ st f.outs
/-- What it is that a variable has. -/
theorem var_ok (h : st.var ρ x = .ok v) : ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true ∧ v = b.val := by
  simp only [St.var, Env.obj, bind, Got.bind] at h
  cases hx : ρ.lookup x with
  | none => rw [hx] at h; simp at h
  | some o =>
    rw [hx] at h
    simp only [St.read, St.obj, bind, Got.bind] at h
    cases hb : st.objs[o]? with
    | none => rw [hb] at h; simp at h
    | some b =>
      rw [hb] at h
      dsimp only at h
      by_cases hl : b.live = true
      · rw [ite_eq_left hl] at h
        simp only [Val.get, Got.ok.injEq] at h
        exact ⟨o, b, rfl, hb, hl, h.symm⟩
      · rw [ite_eq_right hl] at h; simp at h
/-! ## Less is known: nothing is lost where ways meet -/
variable {g ρ st}
theorem Since.fact (h : Since g ρ st f) (k : ∀ l, FineAt f' l → FineAt f l) (k' : ∀ l m, HeldAt f l m → HeldAt f' l m) : Since g ρ st f' :=
  ⟨fun o b0 h0 h1 h2 => have ⟨b, h3, h4, h5, h6, h7, h8⟩ := h.old o b0 h0 h1 h2
    ⟨b, h3, h4, h5, h6, h7, fun p r hr => (h8 p r hr).imp id (.imp id fun ⟨l, m, k1, k2, k3, k5, k6⟩ => ⟨l, m, k1, k2, k3, k' l m k5, k6.imp id fun ⟨k4, k6⟩ => ⟨k4, fun e => k6 (k l e)⟩⟩)⟩, h.safe, h.size⟩
/-- It knows of what is put behind names what it knew. -/
theorem Since.same (h : Since g ρ st f) (k : ∀ l u, (l, u) ∈ f → ∃ u', (l, u') ∈ f' ∧ (∀ m ∈ u.loans, m ∈ u'.loans) ∧ ∀ w, u.has = .bad w → ∃ w, u'.has = .bad w) : Since g ρ st f' :=
  h.fact (fun l e u w hu hw => have ⟨u', h1, _, h3⟩ := k l u hu; have ⟨w', h4⟩ := h3 w hw; e u' w' h1 h4)
    fun l _ ⟨u, hu, hm⟩ => have ⟨u', h1, h2, _⟩ := k l u hu; ⟨u', h1, h2 _ hm⟩
/-- Names may stand for something else, if what is known to be told is told still. -/
theorem Since.env (h : Since g ρ st f) (k : ∀ l m r, HeldAt f l m → Tells g ρ m r → Tells g ρ' m r) : Since g ρ' st f :=
  ⟨fun o b0 h0 h1 h2 => have ⟨b, h3, h4, h5, h6, h7, h8⟩ := h.old o b0 h0 h1 h2
    ⟨b, h3, h4, h5, h6, h7, fun p r hr => (h8 p r hr).imp id (.imp id fun ⟨l, m, k1, k2, k3, k5, k6⟩ => ⟨l, m, k1, k2, k l m r k5 k3, k5, k6⟩)⟩, h.safe, h.size⟩
/-- What was there before is as it was. -/
theorem Since.keep (h : Since g ρ st f) (k : ∀ (o : Nat) b, o < g.start → g.kept o → b.arena = none → st.objs[o]? = some b → ∃ b', st'.objs[o]? = some b' ∧ b'.arena = none ∧ b'.live = b.live ∧ b'.val = b.val)
    (ho : ∀ l u, (l, u) ∈ f → ∃ u', (l, u') ∈ f' ∧ (∀ m ∈ u.loans, m ∈ u'.loans) ∧ ∀ w, u.has = .bad w → ∃ w, u'.has = .bad w)
    (hl : ∀ r : Ref, (g.T r.o).node = false → (r.o < g.start ∧ (g.kept r.o ∨ ∃ l m, Tells g ρ m r ∧ g.hot m.loc ∧ HeldAt f l m ∧ FineAt f' l)) ∨ Firm g r → Leads st r → Leads st' r) : Since g ρ st' f' := by
  refine ⟨fun o b0 h0 h1 h2 => ?_, fun r hr => have ⟨h1, h2, h3, h4⟩ := h.safe r hr; ⟨h1, h2, h3, hl r h3 (.inl ⟨h1, .inl h2⟩) h4⟩, h.size⟩
  obtain ⟨b, h3, h4, h5, h6, h7, h8⟩ := h.old o b0 h0 h1 h2
  have lt : o < g.start := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h0).1 h.size
  obtain ⟨b', k1, k2, k3, k4⟩ := k o b lt h1 h4 h3
  refine ⟨b', k1, k2, k3.trans h5, by rw [k4]; exact h6, by rw [k4]; exact h7, fun p r hr => ?_⟩
  have fast : Fast g st r → Fast g st' r := fun h => by
    by_cases hn : (g.T r.o).node = true
    · exact .inl hn
    · exact h.imp id fun ⟨h1, h2⟩ => ⟨h1, hl r (by simpa using hn) (.inr h1) h2⟩
  refine (h8 p r (k4 ▸ hr)).imp id (.imp (.imp id fast) fun ⟨l, m, k1, k2, k3, k5, k6⟩ => ⟨l, m, k1, k2, k3, have ⟨u, h1, h2⟩ := k5; have ⟨u', h3, h4, _⟩ := ho l u h1; ⟨u', h3, h4 m h2⟩, ?_⟩)
  by_cases hn : (g.T r.o).node = true
  · exact .inl (.inl hn)
  refine k6.imp fast fun ⟨k4, k6⟩ => ⟨k4, fun e e' =>
    hl r (by simpa using hn) (e'.imp (fun e' => ⟨k4, .inr ⟨l, m, k3, e', k5, e⟩⟩) id) (k6 (fun u w hu hw => have ⟨u', h1, _, h3⟩ := ho l u hu; have ⟨w', h4⟩ := h3 w hw; e u' w' h1 h4) e')⟩
theorem has_join {a b : Has} (h : a.join b = a) : (a = .none → b = .none) ∧ (a = .full → b = .full) ∧ (a = .maybe → b = .none ∨ b = .full ∨ b = .maybe) := by
  cases a <;> cases b <;> simp_all [Has.join]
theorem val_has {a b : VF} (h1 : a.has.join b.has = a.has) (h2 : ∀ l ∈ b.loans, l ∈ a.loans) (h3 : ∀ k ∈ b.codes, k ∈ a.codes)
    (h : Val' g ρ st v b) : Val' g ρ st v a := by
  have hj := has_join h1
  have nb : (∀ w, a.has ≠ .bad w) → ∀ w, b.has ≠ .bad w := by
    intro n w e; rw [e] at h1; cases ha : a.has <;> simp_all [Has.join]
  refine ⟨fun e => h.empty (hj.1 e), fun e => h.full (hj.2.1 e), fun n r hr => ?_, fun c hc => ⟨h3 _ (h.codes c hc).1, fun n p hp => ?_⟩, fun e r hr => ?_⟩
  · obtain ⟨l, hl, ht⟩ := h.loans (nb n) r hr; exact ⟨l, h2 l hl, ht⟩
  · obtain ⟨l, hl, ht⟩ := (h.codes c hc).2 (nb n) p hp; exact ⟨l, h2 l hl, ht⟩
  · have up : (∃ l ∈ b.loans, Tells g ρ l r ∧ (g.hot l.loc ∨ Firm g r → There st r)) → ∃ l ∈ a.loans, Tells g ρ l r ∧ (g.hot l.loc ∨ Firm g r → There st r) := fun ⟨l, hl, h⟩ => ⟨l, h2 l hl, h⟩
    rcases e with e | e
    · exact up (h.good (.inl (hj.2.1 e)) r hr)
    · rcases hj.2.2 e with h5 | h5 | h5
      · rw [h.empty h5] at hr; simp [refs] at hr
      · exact up (h.good (.inl h5) r hr)
      · exact up (h.good (.inr h5) r hr)
theorem mark_has {m n : MF} (h1 : ∀ x ∈ m.arenas, x ∈ n.arenas) (h0 : m.arenas = [] → n.arenas = []) (h2 : ∀ x ∈ m.young, x ∈ n.young) (h3 : ∀ x ∈ n.sure, x ∈ m.sure) (h : Mark' g ρ st m a s) : Mark' g ρ st n a s := by
  refine ⟨?_, fun l v hr ht hl r hm ho => h2 _ (h.young l v hr ht hl r hm ho), fun l x v hn hl hx => h.sure l x v hn hl (h3 _ hx)⟩
  rcases h.arena with e | ⟨l, t, o, hm, hi⟩
  · exact .inl (h0 e)
  · exact .inr ⟨l, t, o, h1 _ hm, hi⟩
theorem all_mem {l : List α} {p : α → Bool} (h : l.all p = true) : ∀ x ∈ l, p x = true := by simpa using h
theorem sub_mem [BEq α] [LawfulBEq α] {l k : List α} (h : l.all k.contains = true) : ∀ x ∈ l, x ∈ k := by
  intro x hx; have := all_mem h x hx; simpa using this
/-- **Where ways meet**: if all of `b` is in `a`, then what `a` says is so wherever what `b` says is. -/
theorem cov_has {a b : Fact} (h : a.has b = true) (hs : a.vs.size = b.vs.size) (hb : Cov g ρ st b) : Cov g ρ st a := by
  unfold Fact.has at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvs, houts⟩, hmarks⟩, hstale⟩, hold⟩, hrenew⟩, hfresh⟩, hnums⟩, hasked⟩, hmore⟩, hlast⟩, hflags⟩ := h
  have one : ∀ (x y : VF), (x.has.join y.has == x.has && y.loans.all x.loans.contains && y.codes.all x.codes.contains && (!x.free || y.free || y.has == .none)) = true →
      ∀ v, Val' g ρ st v y → Val' g ρ st v x := by
    intro x y hxy v hv
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hxy
    refine val_has hxy.1.1.1 (sub_mem hxy.1.1.2) (sub_mem hxy.1.2) hv
  -- Each mark of `b` is one of `a`, which knows no more of it.
  have mk : ∀ m ∈ b.marks, ∃ n ∈ a.marks, n.var = m.var ∧ (m.arenas = [] → n.arenas = []) ∧ (n.arenas = [] ∨ ∀ x ∈ m.arenas, x ∈ n.arenas) ∧ (∀ x ∈ m.young, x ∈ n.young) ∧ ∀ x ∈ n.sure, x ∈ m.sure := by
    intro m hm
    have := all_mem hmarks m hm
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
    obtain ⟨n, hn, h1⟩ := this
    refine ⟨n, hn, h1.1.1.1.1, fun e => ?_, ?_, sub_mem h1.1.1.2, sub_mem h1.1.2⟩
    · rcases h1.1.1.1.2 with h2 | h2
      · exact h2
      · rw [e] at h2; simp at h2
    · rcases h1.1.1.1.2 with h2 | h2
      · exact .inl h2
      · exact .inr (sub_mem h2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact hb.size
  · intro x hx
    by_cases hn : x < b.vs.size
    · have h1 := (Array.all_eq_true (as := Array.range b.vs.size)).mp (by simpa using hvs) x (by simpa using hn)
      simp only [Array.getElem_range, Bool.and_eq_true, beq_iff_eq] at h1
      exact hb.there x (by have := (has_join h1.1.1.1).2.1 (by simpa using hx); simpa using this)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hx; simp at hx
  · intro x o c hx ho hli
    refine one _ _ ?_ _ (hb.vars x o c hx ho hli)
    have := hb.size x o hx
    have h1 := (Array.all_eq_true (as := Array.range b.vs.size)).mp (by simpa using hvs) x (by simpa using this)
    simpa using h1
  · intro x d v hot hl r hr
    obtain ⟨a', h1, h2, h3⟩ := hb.outs x d v hot hl r hr
    have up : ∀ u, (Loc.out x d, u) ∈ b.outs → ∃ w, (Loc.out x d, w) ∈ a.outs ∧ (∀ l ∈ u.loans, l ∈ w.loans) ∧ w.has.join u.has = w.has := by
      intro u hu
      have := all_mem houts _ hu
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨⟨k, w⟩, hw, rfl, h2⟩ := this
      exact ⟨w, hw, sub_mem h2.1.1.2, h2.1.1.1⟩
    have w1 : a' = loan (.out x (min (d + 1) 3)) true ∨ ∃ w, (Loc.out x d, w) ∈ a.outs ∧ a' ∈ w.loans := by
      rcases h1 with h1 | ⟨u, hu, ha⟩
      · exact .inl h1
      · obtain ⟨w, hw, h4, _⟩ := up u hu; exact .inr ⟨w, hw, h4 _ ha⟩
    refine ⟨a', w1, h2, fun q2 q3 q4 => ?_⟩
    have w3 : b.old = true → OfNode st r → .out x d ∈ b.renew := fun e ho => sub_mem hrenew _ (q3 (by simpa [e] using hold) ho)
    refine h3 (fun e => q2 (sub_mem hstale _ e)) w3 (q4.imp (fun ⟨q4,hq⟩ => ⟨fun u w hu hw => ?_,hq⟩) id)
    obtain ⟨w', hw', _, h4⟩ := up u hu
    rw [hw] at h4; have := q4 w'
    cases e : w'.has <;> rw [e] at h4 <;> simp [Has.join] at h4
    exact this _ hw' e
  · intro l n v k ar s hn hl ho
    obtain ⟨m, hm, e, h1⟩ := hb.marks l n v k ar s hn hl ho
    obtain ⟨m', hm', e', h2, h3, h4, h5⟩ := mk m hm
    refine ⟨m', hm', e'.trans e, ?_⟩
    refine ⟨?_, fun l v hr ht hl r hm ho => h4 _ (h1.young l v hr ht hl r hm ho), fun l x v hn hl hx => h1.sure l x v hn hl (h5 _ hx)⟩
    rcases h1.arena with e | ⟨l, t, o, hm, hi⟩
    · exact .inl (h2 e)
    · rcases h3 with h3 | h3
      · exact .inl h3
      · exact .inr ⟨l, t, o, h3 _ hm, hi⟩
  · obtain ⟨m, hm, e, h1, h2⟩ := hb.made
    obtain ⟨m', hm', e', _, _, h7, h8⟩ := mk m hm
    exact ⟨m', hm', e'.trans e, fun l v hr ht hl r hm ho hs => h7 _ (h1 l v hr ht hl r hm ho hs), fun l x v hn hl hx => h2 l x v hn hl (h8 _ hx)⟩
  · intro l v ar h1 h2 h3 r hr h4
    obtain ⟨m, hm, e, h6, h7⟩ := hb.classes l v ar h1 h2 h3 r hr h4
    obtain ⟨m', hm', e', h8, h9, h10, _⟩ := mk m hm
    refine ⟨m', hm', by rw [e']; exact e, h10 _ h6, ?_⟩
    rcases h7 with h7 | ⟨l, t, o, hm, hi⟩
    · exact .inl (h8 h7)
    · rcases h9 with h9 | h9
      · exact .inl h9
      · exact .inr ⟨l, t, o, h9 _ hm, hi⟩
  · intro x l hx
    have h1 := all_mem hflags _ hx
    unfold Fact.flag at h1
    by_cases hn : (b.vs.getD x {}).has = .none
    · -- It has no value there.
      have hv : ∀ v, st.var ρ x = .ok v → v = .none := by
        intro v hv
        obtain ⟨o, c, h1, h2, h3, rfl⟩ := var_ok _ _ hv
        exact (hb.vars x o c h1 h2 h3).empty hn
      cases l with
      | none => exact fun v h => .inl (hv v h)
      | some l => intro n h; cases hv _ h
    · rw [ite_eq_right (by simpa using hn)] at h1
      cases hl : b.flags.lookup x with
      | none => rw [hl] at h1; simp at h1
      | some k =>
        rw [hl] at h1
        have h2 := hb.flags x k (Num.lookup_mem hl)
        cases k with
        | none =>
          cases l with
          | none => exact h2
          | some l => intro n h hn0; rcases h2 _ h with e | e <;> cases e; exact absurd rfl hn0
        | some k =>
          cases l with
          | none => simp at h1
          | some l => intro n h hn0 y hy; exact h2 n h hn0 y (sub_mem h1 y hy)
  · intro l v n h1 h2 h3 h4 r hr h5
    refine hb.stale l v n (h1.imp (fun h => ⟨h.1, h.2.imp (sub_mem hfresh _) id⟩) id) h2 h3 (fun e => h4 (sub_mem hstale _ e)) r hr fun e ho => ?_
    have : a.old = true := by simpa [e] using hold
    rcases h5 this ho with ⟨e, hn⟩ | hn
    · exact .inl ⟨e, sub_mem hfresh _ hn⟩
    · exact .inr (sub_mem hrenew _ hn)
  · obtain ⟨ν, h1, h2⟩ := hb.nums
    exact ⟨ν, h1, Num.has_right hnums h2⟩
  · rcases hb.last with e | ⟨l, t, o, hm, hi⟩
    · simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, Bool.not_eq_true'] at hlast
      rcases hlast with h1 | h1
      · exact .inl h1
      · rw [e] at h1; simp at h1
    · simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, Bool.not_eq_true'] at hlast
      rcases hlast with h1 | h1
      · exact .inl h1
      · exact .inr ⟨l, t, o, sub_mem h1.2 _ hm, hi⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hasked
    rcases hasked with e | e
    · rw [e]; trivial
    · rw [e]; exact hb.asked
  · refine hb.since.same fun l u hu => ?_
    have := all_mem houts _ hu
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨k, v⟩, hv, rfl, h2⟩ := this
    refine ⟨v, hv, sub_mem h2.1.1.2, fun w hw => ?_⟩
    have h2 := h2.1.1.1
    rw [hw] at h2
    cases e : v.has <;> rw [e] at h2 <;> simp [Has.join] at h2
    exact ⟨_, rfl⟩
end Ku.Cover
