import Ku.Finds
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true
set_option maxHeartbeats 1000000

def heldNext (w : W) (globs : Array VF) (nodes : VF) (a : Loan) : List Loan :=
  match a.loc with
  | .var x => (w.f.vs.getD x {}).loans
  | .glob g => (globs.getD g {}).loans
  | .out .. => (w.f.outs.filter (·.1 == a.loc)).flatMap (·.2.loans)
  | .node => nodes.loans
  | _ => []

theorem fold_un_next_mem {α β : Type} [BEq β] [LawfulBEq β] {x : β}
    (next : α → List β) (l : List α) (acc : List β) :
    x ∈ l.foldl (fun r a => un r (next a)) acc ↔ x ∈ acc ∨ ∃ a ∈ l, x ∈ next a := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons,ih,mem_un,List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨b,hb,hx⟩)
      · exact .inl h
      · exact .inr ⟨a,.inl rfl,h⟩
      · exact .inr ⟨b,.inr hb,hx⟩
    · rintro (h | ⟨b,(rfl | hb),hx⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr hx)
      · exact .inr ⟨b,hb,hx⟩

theorem reachedStep_mem {w : W} {globs : Array VF} {nodes : VF} {l : List Loan} {x : Loan} :
    x ∈ reachedStep w globs nodes l ↔ x ∈ l ∨ ∃ a ∈ l, x ∈ heldNext w globs nodes a := by
  exact fold_un_next_mem (heldNext w globs nodes) l l

theorem reached_keeps {w : W} {globs : Array VF} {nodes : VF} {x : Loan} :
    ∀ {n : Nat} {l : List Loan}, x ∈ l → x ∈ reached w globs nodes n l
  | 0, _, hx => hx
  | n+1, l, hx => by
    change x ∈ (if (reachedStep w globs nodes l).all l.contains then l else reached w globs nodes n (reachedStep w globs nodes l))
    split
    · exact hx
    · exact reached_keeps (n := n) (reachedStep_mem.mpr (.inl hx))

/-- Reachability of actual held-loan edges in the Fact used by holders. -/
inductive HeldReach (w : W) (globs : Array VF) (nodes : VF) (roots : List Loan) : Loan → Prop
  | root : a ∈ roots → HeldReach w globs nodes roots a
  | step : HeldReach w globs nodes roots a → b ∈ heldNext w globs nodes a → HeldReach w globs nodes roots b

theorem reached_covers {w : W} {globs : Array VF} {nodes : VF} {roots : List Loan} {n : Nat}
    (closed : (reachedStep w globs nodes (reached w globs nodes n roots)).all (reached w globs nodes n roots).contains = true)
    {a : Loan} (h : HeldReach w globs nodes roots a) : a ∈ reached w globs nodes n roots := by
  induction h with
  | root h => exact reached_keeps h
  | step _ hb ih => exact sub_mem closed _ (reachedStep_mem.mpr (.inr ⟨_,ih,hb⟩))

def HolderChecked (c : Cx) (w : W) (q : Loan) (how : Hit) (v : VF) : Prop :=
  (∀ l ∈ v.loans, c.hits q how false l = none) ∧
  (how ≠ .read → ∀ l, HeldReach w c.t.globs c.t.nodes v.loans l → c.hits q how false l = none)

/-- The extra fuel-cutoff rejection means successful holders checks
establish the entire transitive closure for every non-read action.
The original direct-loan property remains true for both modes. -/
theorem tri_holders_checked {c : Cx} {P : W → Prop} {q : Loan} {how : Hit} :
    Tri c P (holders q how) fun _ w => P w ∧ ∀ v ∈ w.held, HolderChecked c w q how v := by
  unfold holders
  refine by_read (by_get fun w0 => ?_)
  refine (tri_forM (Z := fun v => HolderChecked c w0 q how v) fun v _ => ?_).post fun _ w h => ⟨h.1.2,by rw [h.1.1]; exact h.2⟩
  let ls := if how == .read then v.loans else reached w0 c.t.globs c.t.nodes (w0.f.vs.size+c.t.globs.size+4) v.loans
  let closed := (reachedStep w0 c.t.globs c.t.nodes ls).all ls.contains
  let I := fun w => w = w0 ∧ P w
  have hits : Tri c I (ls.forM fun l => match c.hits q how false l with | some w => err s!"R8 done while a call, a result or a new value has something else: {w}" | none => pure ())
      fun _ w => I w ∧ ∀ l ∈ ls, c.hits q how false l = none := by
    exact tri_forM fun l _ => by
      split
      · exact tri_err
      · rename_i e; exact tri_pure fun _ h => ⟨h,e⟩
  have finish (guard : ¬ (how != .read && !closed) = true) :
      Tri c I (ls.forM fun l => match c.hits q how false l with | some w => err s!"R8 done while a call, a result or a new value has something else: {w}" | none => pure ())
        fun _ w => I w ∧ HolderChecked c w0 q how v := by
    refine hits.post fun _ w h => ⟨h.1,?_,?_⟩
    · intro a ha
      apply h.2 a
      unfold ls
      split
      · exact ha
      · exact reached_keeps ha
    · intro ne a ha
      have b : (how == .read) = false := by simpa using ne
      have hc : closed = true := (by simpa using guard : how ≠ .read → closed = true) ne
      have he : ls = reached w0 c.t.globs c.t.nodes (w0.f.vs.size+c.t.globs.size+4) v.loans := by simp [ls,b]
      apply h.2 a
      rw [he]
      unfold closed at hc
      rw [he] at hc
      exact reached_covers hc ha
  change Tri c I (do
    if how != .read && !closed then err "R8 could not complete held-loan closure"
    ls.forM fun l => match c.hits q how false l with | some w => err s!"R8 done while a call, a result or a new value has something else: {w}" | none => pure ()) _
  split
  · exact tri_bind (Q := fun _ _ => False) tri_err fun _ => hits.no
  · rename_i guard; exact finish guard

#print axioms reachedStep_mem
#print axioms reached_keeps
#print axioms reached_covers
#print axioms tri_holders_checked
end Ku.Cover
