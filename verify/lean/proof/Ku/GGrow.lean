import Ku.GWide
import Ku.Stores
/-! # G 14: what the judge does at a call forgets no loan -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- It knows of no loan less than before. -/
def Grow (m : J α) : Prop := ∀ c w, Wide w.f (m c w).2.f
theorem grow_pure {a : α} : Grow (pure a : J α) := fun _ _ => .refl
theorem grow_bind {m : J α} {k : α → J β} (h : Grow m) (h' : ∀ a, Grow (k a)) : Grow (m >>= k) := fun c w => (h c w).trans (h' _ c _)
theorem grow_read {k : Cx → J β} (h : ∀ c, Grow (k c)) : Grow ((read : J Cx) >>= k) := fun c w => h c c w
theorem grow_get {k : W → J β} (h : ∀ w, Grow (k w)) : Grow ((get : J W) >>= k) := fun c w => h w c w
theorem grow_ite {b : Prop} [Decidable b] {m m' : J α} (h : Grow m) (h' : Grow m') : Grow (if b then m else m') := by split <;> assumption
theorem grow_forIn {l : List α} {k : α → β → J (ForInStep β)} (h : ∀ a b, Grow (k a b)) : ∀ b, Grow (forIn l b k) := by
  induction l with
  | nil => intro b; rw [List.forIn_nil]; exact grow_pure
  | cons a l ih => intro b; rw [List.forIn_cons]; exact grow_bind (h a b) fun r => by cases r <;> first | exact grow_pure | exact ih _
theorem grow_mapM {l : List α} {k : α → J β} (h : ∀ a, Grow (k a)) : Grow (l.mapM k) := by
  induction l with
  | nil => exact grow_pure
  | cons a l ih => rw [List.mapM_cons]; exact grow_bind (h a) fun _ => grow_bind ih fun _ => grow_pure
theorem grow_forM {l : List α} {k : α → J PUnit} (h : ∀ a, Grow (k a)) : Grow (l.forM k) := by
  induction l with
  | nil => exact grow_pure
  | cons a l ih => exact grow_bind (h a) fun _ => ih
theorem Only.grow {m : J α} (h : Only m) : Grow m := fun c w => by rw [(h c).2]; exact .refl
theorem Mute.grow (h : Mute m) : Grow m := fun c w => by rw [h c]; exact .refl
theorem grow_upd {u : Fact → Fact} (h : ∀ f, Wide f (u f)) : Grow (upd u) := fun _ w => h w.f
theorem grow_modify {u : W → W} (h : ∀ w, (u w).f = w.f) : Grow (modify u : J PUnit) := fun _ w => by show Wide w.f (u w).f; rw [h]; exact .refl
theorem grow_marks {u : Fact → List MF} : Grow (upd fun f => { f with marks := u f }) := grow_upd fun _ => ⟨fun _ => .refl, fun _ u h => ⟨u, h, fun _ h => h⟩⟩
theorem wide_joined {f : Fact} {l : Loc} {v : VF} : Wide f { f with outs := joinKey VF.join f.outs [(l, v)] } := by
  refine ⟨fun _ => .refl, fun l' u hu => ?_⟩
  obtain ⟨u', h1, h2⟩ := (joined (a := f.outs) (k := l) (x := v)).1 l' u hu
  refine ⟨u', h1, fun a ha => ?_⟩
  rcases h2 with rfl | rfl
  · exact ha
  · exact mem_un.mpr (.inl ha)
theorem grow_mine : Grow (mine l) := by unfold mine; split <;> first | exact grow_pure | exact grow_read fun _ => grow_pure
theorem grow_ofClo : Grow (ofClo l) := by
  unfold ofClo ty; split
  · exact grow_bind (grow_read fun _ => grow_pure) fun _ => grow_pure
  · exact grow_pure
theorem grow_ty : Grow (ty x) := grow_read fun _ => grow_pure
theorem grow_vf : Grow (vf x) := fun _ _ => .refl
theorem LessV.wide (h : LessV v v') : WideV v v' := ⟨fun a ha => by rw [h.1]; exact ha, fun ⟨w, e⟩ => by
  rcases h.2.2 with h1 | ⟨w', h1⟩
  · exact ⟨w, h1.trans e⟩
  · exact ⟨w', h1⟩⟩
theorem wide_actOn {c : Cx} : Wide f (c.actOn now a how by_ busy f) := by
  have mid : ∀ f : Fact, Wide f (if busy then { f with vs := f.vs.mapIdx fun x v => c.left now a how by_ x v, outs := if how == .read then f.outs else f.outs.map fun (k, v) => (k, c.leftOut now a how v) } else f) := by
    intro f; split
    · refine ⟨fun x => LessV.wide (getD_mapIdx (fun _ => less_left) (fun _ _ => less_left) x), fun l u hu => ?_⟩
      dsimp only; split
      · exact ⟨u, hu, fun _ h => h⟩
      · exact ⟨_, List.mem_map_of_mem hu, (LessV.wide less_leftOut).1⟩
    · exact .refl
  unfold Cx.actOn
  cases hr : (how == .read)
  · simp only [hr, Bool.false_eq_true, ite_false] at mid ⊢
    have other : Wide f (c.other a.loc f) := by
      unfold Cx.other; split
      · refine ⟨fun y => ?_, fun _ u h => ⟨u, h, fun _ h => h⟩⟩
        dsimp only; split
        · rw [getD_set]; split
          · rename_i h; obtain ⟨rfl, _⟩ := h; exact ⟨fun _ h => h, fun h => h⟩
          · exact .refl
        · exact .refl
      · exact .refl
    have := other.trans (mid _)
    exact ⟨this.vs, this.outs⟩
  · simp only [hr, ite_true] at mid ⊢; exact mid f
theorem mute_holders : Mute (holders a how) := by
  unfold holders
  refine mute_read fun c => mute_get fun w => mute_forM fun v => ?_
  dsimp only
  have last : ∀ ls : List Loan, Mute (ls.forM fun l => match c.hits a how false l with | some w => err s!"R8 done while a call, a result or a new value has something else: {w}" | none => pure ()) := fun ls => mute_forM fun l => by
    split <;> first | exact mute_err | exact mute_pure
  exact mute_ite (mute_seq mute_err fun _ => last _) (last _)
theorem grow_act : Grow (act a how by_ busy) := by
  unfold act
  refine grow_bind ?_ fun _ => grow_bind mute_passed.grow fun _ => grow_read fun c => grow_get fun w => grow_bind (grow_upd fun f => wide_actOn) fun _ => grow_ite mute_holders.grow grow_pure
  unfold told; refine grow_bind grow_mine fun _ => grow_bind grow_ofClo fun _ => grow_read fun _ => grow_ite grow_pure mute_tell.grow
theorem grow_toldIn : Grow (toldIn l v) := by unfold toldIn; exact grow_bind (grow_forM fun _ => mute_passed.grow) fun _ => mute_tell.grow
theorem grow_intoVar : Grow (intoVar x v) := by
  unfold intoVar
  refine grow_bind grow_mine fun _ => ?_
  have last : Grow (upd fun f => { f with vs := f.vs.setIfInBounds x { f.vs.getD x {} with loans := un (f.vs.getD x {}).loans v.loans, codes := un (f.vs.getD x {}).codes v.codes } }) := by
    refine grow_upd fun f => ⟨fun y => ?_, fun _ u h => ⟨u, h, fun _ h => h⟩⟩
    dsimp only
    rw [getD_set]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; exact ⟨fun a ha => mem_un.mpr (.inl ha), fun h => h⟩
    · exact .refl
  split
  · refine grow_bind grow_toldIn fun _ => grow_bind (grow_forM fun m => ?_) fun _ => last
    split
    · exact grow_bind grow_mine fun _ => grow_ite mute_err.grow grow_pure
    · exact grow_pure
  · exact last
theorem grow_stays : Grow (stays l s v) := by
  unfold stays
  refine grow_bind (grow_forM fun _ => mute_passed.grow) fun _ => grow_bind (grow_forM fun m => ?_) fun _ => grow_pure
  split <;> first | exact mute_err.grow | exact mute_tell.grow | exact grow_pure
theorem grow_intoGlob : Grow (intoGlob n v b) := by
  unfold intoGlob
  refine grow_bind grow_stays fun _ => grow_bind (grow_modify fun _ => rfl) fun _ => grow_ite (grow_upd fun _ => ⟨fun _ => .refl, fun _ u h => ⟨u, h, fun _ h => h⟩⟩) grow_pure
theorem grow_intoNode : Grow (intoNode v) := by unfold intoNode; exact grow_bind grow_stays fun _ => grow_modify fun _ => rfl
theorem grow_intoOut : Grow (intoOut l v false) := by
  unfold intoOut
  refine grow_bind (grow_forM fun m => ?_) fun _ => grow_bind grow_toldIn fun _ => grow_upd fun f => wide_joined
  split <;> first | exact mute_err.grow | exact grow_pure
/-- One step of it. -/
macro "grow1" : tactic => `(tactic| first | (with_reducible exact grow_pure) | (with_reducible exact mute_err.grow) | (with_reducible exact mute_tell.grow) | (with_reducible exact grow_marks) | (with_reducible exact grow_mine) | (with_reducible exact grow_ofClo) | (with_reducible exact grow_vf) | (with_reducible exact grow_ty) | (with_reducible exact grow_act) | (with_reducible exact grow_toldIn) | (with_reducible exact grow_intoVar) | (with_reducible exact grow_intoGlob) | (with_reducible exact grow_intoNode) | (with_reducible exact grow_intoOut) | (with_reducible exact mute_passed.grow) | (with_reducible exact mute_usable.grow) | (with_reducible exact mute_looks.grow) | (with_reducible exact mute_touch.grow) | (with_reducible exact grow_modify (fun _ => rfl)) | assumption | (with_reducible refine grow_ite ?_ ?_) | (with_reducible refine grow_read (fun _ => ?_)) | (with_reducible refine grow_get (fun _ => ?_)) | (with_reducible refine grow_forIn (fun _ _ => ?_) _) | (with_reducible refine grow_forM (fun _ => ?_)) | (with_reducible refine grow_mapM (fun _ => ?_)) | (with_reducible refine grow_bind ?_ (fun _ => ?_)) | split)
theorem grow_aged : Grow (aged l y s b) := by unfold aged; dsimp only; repeat' grow1
theorem grow_agedIn : Grow (agedIn b y) := by unfold agedIn; dsimp only; repeat' grow1
theorem grow_ages : Grow (ages l) := grow_read fun _ => grow_get fun _ => grow_pure
theorem grow_allMarks : Grow allMarks := grow_get fun _ => grow_pure
theorem grow_olden : Grow (olden l g r s b) := by unfold olden; dsimp only; repeat' grow1
theorem grow_store : Grow (store l g t s false b) := by
  unfold store fit; dsimp only
  have h1 := @grow_aged; have h2 := @grow_agedIn; have h3 := @grow_allMarks; have h4 := @grow_olden
  refine grow_read fun _ => grow_bind (grow_read fun _ => grow_pure) fun _ => grow_bind h3 fun _ => grow_bind h4 fun _ => ?_
  cases l.loc <;> (simp only [Bool.false_and]; repeat' grow1) <;> first | exact h1 | exact h2
theorem grow_classes : Grow (classes l) := grow_marks

section
variable {c : Cx} {s : Sum} {fn : FunI} {args : List (Nat × Got)} {known : Bool} {lost : Loc → Bool} {as_ : Loan → J (List Loan)}
theorem grow_callWrite (h : ∀ l, Grow (as_ l)) {busy} : Grow (callWrite c s fn args known lost as_ busy) := by unfold callWrite; dsimp only; repeat' first | exact h _ | grow1
theorem grow_callMade (h : ∀ l, Grow (as_ l)) : Grow (callMade c s fn args known lost as_) := by unfold callMade; dsimp only; repeat' first | exact h _ | exact grow_classes | grow1
theorem grow_callStore (h : ∀ l, Grow (as_ l)) : Grow (callStore c s fn args known lost as_) := by
  unfold callStore; dsimp only
  repeat' first | (with_reducible exact h _) | (with_reducible exact grow_store) | (with_reducible exact grow_ages) | (with_reducible exact grow_allMarks) | grow1
theorem grow_callAge (h : ∀ l, Grow (as_ l)) : Grow (callAge c s fn args known lost as_ made) := by
  unfold callAge; dsimp only
  repeat' first | (with_reducible exact h _) | (with_reducible exact grow_aged) | (with_reducible exact grow_agedIn) | (with_reducible exact grow_ages) | (with_reducible exact grow_allMarks) | grow1
#print axioms grow_callAge
end
end Ku.G
