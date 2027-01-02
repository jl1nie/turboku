import Ku.GClearGrow
import Ku.GBare
/-! # G 24: what a function says when it is over, and what the caller knows then

`Gave` names no variable of the function: they are gone. `After` is the caller when it has got control back; `Alters` is what the judge has done
with the facts of the caller, as it stands in them. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- **What is so when a function is over**, in the words of its own call `K`. -/
structure Gave (c' : Cx) (K : Call) (t : Ty) (v : Val) (s : St) : Prop where
  mem : Mem K.S K.T s
  glob : GlobT K.S K.T
  small : s.small = false
  typ : TypCore c' K [] s
  tab : Tab c' K [] s
  old : ∀ (o : Nat) (b0 : Obj), K.began[o]? = some b0 → K.kept o → b0.arena = none → ∃ b : Obj, s.objs[o]? = some b ∧ b.live = b0.live ∧ (b0.val ≠ .none → b.val ≠ .none) ∧
    ((∀ w, ¬ K.hit o w) → b.val = b0.val) ∧ ∀ p r, RefAt b.val p r → RefAt b0.val p r ∨ Leads s r ∧ ((o < K.globs ∧ Firm K r) ∨ ∃ l m, K.puts l m ∧ PutAt K l o p ∧ Tells K [] m r)
  safe : ∀ r, K.safe r → Leads s r
  fits : Fits K.S false K.T v t
  told : ∀ r ∈ refs v, ∃ l ∈ c'.said.res.loans, Tells K [] l r ∧ Leads s r

/-- A place where the callee has put this: the judge knows of it there, in the facts `F` of the caller or in its tables. -/
def StoredAt (c : Cx) (F : Fact) (z : Loc) (m : Loan) : Prop := match z with
  | .var x => ∃ m' ∈ (F.vs.getD x {}).loans, m'.loc = m.loc ∧ m'.way = m.way
  | .out x d => ∃ m', (Loc.out x d, m') ∈ c.said.stores ∧ m'.loc = m.loc ∧ m'.way = m.way ∧ HeldAt F.outs (.out x d) m'
  | _ => True
/-- **What the judge has done with what the caller knew.** -/
structure Alters (c c' : Cx) (B : Loan → List Loan) (f F : Fact) : Prop where
  size : F.vs.size = f.vs.size
  vs : ∀ y, (∀ a ∈ (f.vs.getD y {}).loans, a ∈ (F.vs.getD y {}).loans) ∧ ((F.vs.getD y {}).has = (f.vs.getD y {}).has ∨ ∃ w, (F.vs.getD y {}).has = .bad w) ∧
    ((∀ w, (F.vs.getD y {}).has ≠ .bad w) → FreeOf c c' B (f.vs.getD y {}).loans)
  outs : ∀ l u, (l, u) ∈ f.outs → ∃ u', (l, u') ∈ F.outs ∧ (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → (∀ w, u.has ≠ .bad w) ∧ FreeOf c c' B u.loans)
  stored : ∀ p ∈ c'.said.writes, ∀ z ∈ B { loc := p.1, way := p.2.1, w := true }, ∀ m, (p.1, m) ∈ c'.said.stores → ∀ m' ∈ B m, StoredAt c F z.loc m'
  rest : F.old = f.old ∧ (∀ l, l ∈ f.stale → l ∈ F.stale) ∧ (∀ l, l ∈ F.renew → l ∈ f.renew) ∧ ∀ n, n ∈ F.fresh → n ∈ f.fresh
  flags : ∀ q ∈ F.flags, q ∈ f.flags ∧ ∀ p ∈ c'.said.writes, ∀ z ∈ B { loc := p.1, way := p.2.1, w := true }, z.loc ≠ .var q.1
  made : ∃ m ∈ F.marks, m.var = START
  last : F.last = []

section
variable {c c' : Cx} {g : Call} {k k' : Nat} {ρ ρ1 : Env} {st s : St} {f F : Fact} {d : List Nat} {l : List Nat} {vs : List Val} {used : List (Loc × List Loan)} {B : Loan → List Loan} {P : Nat → Nat → List Loan} {U : Objs} {t : Ty} {v : Val}

/-- **The caller when it has got control back.** -/
structure After (c c' : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (f : Fact) (d : List Nat) (k' : Nat) (l : List Nat) (vs : List Val) (used : List (Loc × List Loan)) (B : Loan → List Loan) (P : Nat → Nat → List Loan) (U : Objs) (t : Ty) (v : Val) (s : St) : Prop where
  enters : Enters c c' g k ρ st f d k' l vs used B
  clear : Clear c g
  puts : ∀ U, Objs.le g.T U → Puts c { g with T := U } ρ
  solo : ∀ x o, ρ.lookup x = some o → g.mine x = true
  clo : ∀ x y, cloB c (.out x y) = false
  flat : Flat c'
  form : Form B P
  pas : Passed c c'.said B
  wro : Wrote c c'.said B
  noW : WritesNoVar c'
  noS : StoresNoVar c'
  told : ∀ l0 m, (l0, m) ∈ c'.said.stores → Covers c g ρ st (firstOf l vs) m (B m)
  bare : g.S.bare = true
  kept : ∀ o, g.kept o
  typed : ∀ x d k, g.outs x d k → RefT g.S g.T k
  le : Objs.le (entryCall c c' g st l vs).T U
  gave : Gave c' { entryCall c c' g st l vs with T := U } t v s
end
end Ku.G
