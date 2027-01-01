import Ku.GCallParts
/-! # G 9: a place of the callee stands for the same places each time it is looked up

`calls` turns the same place of the callee into places of the caller more than once. What comes out depends on the loans and functions that are known
alone, and whoever looks at something, or writes, leaves these as they are (`sm_actOn`): only what is still good changes. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def SmV (v v' : VF) : Prop := v'.loans = v.loans ∧ v'.codes = v.codes
def outKey (p : Loc × VF) : Loc × List Loan × List Nat := (p.1, p.2.loans, p.2.codes)
/-- The same loans and functions are known. -/
structure Sm (f f' : Fact) : Prop where
  size : f'.vs.size = f.vs.size
  vs : ∀ x, SmV (f.vs.getD x {}) (f'.vs.getD x {})
  outs : f'.outs.map outKey = f.outs.map outKey
theorem Sm.refl : Sm f f := ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem Sm.trans (h : Sm f f1) (k : Sm f1 f2) : Sm f f2 := ⟨k.size.trans h.size, fun x => ⟨(k.vs x).1.trans (h.vs x).1, (k.vs x).2.trans (h.vs x).2⟩, k.outs.trans h.outs⟩
theorem Sm.symm (h : Sm f f1) : Sm f1 f := ⟨h.size.symm, fun x => ⟨(h.vs x).1.symm, (h.vs x).2.symm⟩, h.outs.symm⟩
theorem LessV.sm (h : LessV v v') : SmV v v' := ⟨h.1, h.2.1⟩
theorem sm_other {c : Cx} : Sm f (c.other l f) := by
  unfold Cx.other; split
  · rename_i x
    dsimp only
    refine ⟨?_, fun y => ?_, rfl⟩
    · dsimp only; split <;> simp
    · dsimp only; split
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        split
        · rename_i e; subst e
          split
          · exact ⟨rfl, rfl⟩
          · rename_i h; rw [Array.getElem?_eq_none (by omega)]; exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · exact Sm.refl
/-- **What is done somewhere leaves the loans as they are.** -/
theorem sm_actOn {c : Cx} : Sm f (c.actOn now a how by_ busy f) := by
  have mid : ∀ f : Fact, Sm f (if busy then { f with vs := f.vs.mapIdx fun x v => c.left now a how by_ x v, outs := if how == .read then f.outs else f.outs.map fun (k, v) => (k, c.leftOut now a how v) } else f) := by
    intro f; split
    · refine ⟨by simp, fun x => LessV.sm (getD_mapIdx (fun _ => less_left) (fun _ _ => less_left) x), ?_⟩
      dsimp only; split
      · rfl
      · rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
        have h : SmV p.2 (c.leftOut now a how p.2) := LessV.sm less_leftOut
        simp only [Function.comp, outKey, h.1, h.2]
    · exact Sm.refl
  unfold Cx.actOn
  cases hr : (how == .read)
  · simp only [hr, Bool.false_eq_true, ite_false] at mid ⊢
    have := sm_other (f := f) (c := c) (l := a.loc) |>.trans (mid _)
    exact ⟨this.size, this.vs, this.outs⟩
  · simp only [hr, ite_true] at mid ⊢; exact mid f

/-- What it answers depends on the loans alone, and it leaves the facts as they are. -/
def Only (m : J α) : Prop := ∀ c, (∀ w w', Sm w.f w'.f → (m c w).1 = (m c w').1) ∧ ∀ w, (m c w).2.f = w.f
theorem only_pure {a : α} : Only (pure a : J α) := fun _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩
theorem only_bind {m : J α} {k : α → J β} (h : Only m) (h' : ∀ a, Only (k a)) : Only (m >>= k) := by
  intro c
  refine ⟨fun w w' e => ?_, fun w => ((h' _ c).2 _).trans ((h c).2 w)⟩
  show (k (m c w).1 c (m c w).2).1 = (k (m c w').1 c (m c w').2).1
  rw [(h c).1 w w' e]; exact (h' _ c).1 _ _ (by rw [(h c).2, (h c).2]; exact e)
theorem only_read {k : Cx → J β} (h : ∀ c, Only (k c)) : Only ((read : J Cx) >>= k) := fun c => h c c
theorem only_ite {b : Prop} [Decidable b] {m m' : J α} (h : Only m) (h' : Only m') : Only (if b then m else m') := by split <;> assumption
theorem only_mapM {l : List α} {k : α → J β} (h : ∀ a, Only (k a)) : Only (l.mapM k) := by
  induction l with
  | nil => exact only_pure
  | cons a l ih => rw [List.mapM_cons]; exact only_bind (h a) fun _ => only_bind ih fun _ => only_pure
/-- It answers nothing and leaves the facts. -/
def Mute (m : J PUnit) : Prop := ∀ c w, (m c w).2.f = w.f
theorem Mute.only (h : Mute m) : Only m := fun c => ⟨fun _ _ _ => rfl, h c⟩
theorem mute_pure : Mute (pure ()) := fun _ _ => rfl
theorem mute_err : Mute (err s) := fun _ _ => rfl
theorem mute_tell : Mute (tell t) := fun _ _ => rfl
theorem mute_read {k : Cx → J PUnit} (h : ∀ c, Mute (k c)) : Mute ((read : J Cx) >>= k) := fun c w => h c c w
theorem mute_get {k : W → J PUnit} (h : ∀ w, Mute (k w)) : Mute ((get : J W) >>= k) := fun c w => h w c w
theorem mute_seq {m : J PUnit} {k : PUnit → J PUnit} (h : Mute m) (h' : ∀ a, Mute (k a)) : Mute (m >>= k) := fun c w => (h' _ c _).trans (h c w)
theorem mute_ite {b : Prop} [Decidable b] {m m' : J PUnit} (h : Mute m) (h' : Mute m') : Mute (if b then m else m') := by split <;> assumption
theorem mute_passed : Mute (passed l) := by
  unfold passed; refine mute_get fun w => mute_ite ?_ mute_pure
  cases l <;> first | exact mute_pure | exact mute_ite mute_tell mute_pure
theorem mute_stales : Mute (stales l) := by
  unfold stales
  refine mute_seq mute_passed fun _ => mute_read fun c => mute_get fun w => mute_ite ?_ (mute_get fun w => mute_ite (mute_read fun _ => ?_) mute_pure)
  · cases l <;> first | exact mute_err | exact mute_pure
  · cases l <;> first | exact mute_pure | exact mute_get fun w => mute_ite mute_err mute_pure
theorem mute_looks : Mute (looks l) := by
  unfold looks; refine mute_seq mute_stales fun _ => ?_
  cases l <;> first | exact mute_pure | exact mute_get fun w => mute_ite mute_tell mute_pure
theorem mute_touch : Mute (touch l) := by
  intro c w; cases l <;> simp only [touch, mine, ofClo, ty] <;> (dsimp [Bind.bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, read, readThe, MonadReaderOf.read, ReaderT.read]; try split) <;> rfl
theorem mute_usable : Mute (usable x) := by
  intro c w; show ((match (w.f.vs.getD x {}).has with | .full => (pure () : J Unit) | .none => err _ | .maybe => err _ | .bad w => err _) c w).2.f = _
  cases (w.f.vs.getD x {}).has <;> rfl
theorem mute_forM {l : List α} {k : α → J PUnit} (h : ∀ a, Mute (k a)) : Mute (l.forM k) := by
  induction l with
  | nil => exact mute_pure
  | cons a l ih => exact mute_seq (h a) fun _ => ih
theorem outs_same {f f' : Fact} {l : Loc} {i : List Loan} (h : f'.outs.map outKey = f.outs.map outKey) :
    (((f.outs.filter (·.1 == l)).map (·.2)).foldl (fun l v => un l v.loans) i = ((f'.outs.filter (·.1 == l)).map (·.2)).foldl (fun l v => un l v.loans) i) ∧
    ((f.outs.filter (·.1 == l)).map (·.2)).flatMap (·.codes) = ((f'.outs.filter (·.1 == l)).map (·.2)).flatMap (·.codes) := by
  have e : ∀ L : List (Loc × VF), ∀ i, ((L.filter (·.1 == l)).map (·.2)).foldl (fun l v => un l v.loans) i = (((L.map outKey).filter (·.1 == l)).map (·.2.1)).foldl (fun l v => un l v) i := by
    intro L; induction L with
    | nil => intro i; rfl
    | cons p L ih => intro i; simp only [List.map_cons, List.filter_cons, outKey]; split <;> exact ih _
  have e' : ∀ L : List (Loc × VF), ((L.filter (·.1 == l)).map (·.2)).flatMap (·.codes) = (((L.map outKey).filter (·.1 == l)).map (·.2.2)).flatMap id := by
    intro L; induction L with
    | nil => rfl
    | cons p L ih => simp only [List.map_cons, List.filter_cons, outKey]; split <;> first | exact ih | exact congrArg (p.2.codes ++ ·) ih
  exact ⟨by rw [e, e, h], by rw [e', e', h]⟩
theorem only_inLoc : Only (inLoc l) := by
  unfold inLoc
  refine only_bind mute_touch.only fun _ => only_bind mute_looks.only fun _ => ?_
  cases l with
  | var x =>
    refine only_bind mute_usable.only fun _ => fun c => ⟨fun w w' e => ?_, fun w => rfl⟩
    exact Prod.ext (e.vs x).1.symm (e.vs x).2.symm
  | out x d =>
    intro c
    have m : ∀ vs : List VF, Mute (vs.forM fun v => match v.has with | .bad w => err s!"{w} (what {x} leads to)" | _ => pure ()) := fun vs => mute_forM fun v => by
      split <;> first | exact mute_err | exact mute_pure
    refine ⟨fun w w' e => ?_, fun w => m _ c w⟩
    obtain ⟨h1, h2⟩ := outs_same (l := .out x d) (i := [loan (.out x (min (d + 1) 3)) true]) e.outs
    exact Prod.ext h1 (by show un _ _ = un _ _; rw [h2])
  | glob n => exact only_read fun _ => only_pure
  | node => exact only_read fun _ => only_pure
  | text => exact only_pure
  | raw => exact only_pure
theorem only_ahead : Only (ahead l) := by
  unfold ahead
  refine only_bind (only_mapM fun a => ?_) fun _ => only_pure
  refine only_ite only_pure (only_bind only_inLoc fun r => ?_)
  split <;> exact only_pure
theorem only_aheadBy : ∀ {n l}, Only (aheadBy n l)
  | 0, _ => only_pure
  | _ + 1, _ => only_bind only_ahead fun _ => only_aheadBy
theorem only_aheadAll : ∀ {n l}, Only (aheadAll n l)
  | 0, _ => only_bind mute_err.only fun _ => only_pure
  | _ + 1, _ => only_bind only_ahead fun _ => only_ite only_pure only_aheadAll
theorem only_places : Only places := fun c => ⟨fun w w' e => by show 5 * (w.f.vs.size + _) + _ + 4 = 5 * (w'.f.vs.size + _) + _ + 4; rw [e.size], fun _ => rfl⟩
section
variable {args : List (Nat × Judge.Got)} {via : List Loan} {fn : FunI} {l : Loan}
theorem only_seenAs : Only (seenAs args via l) := by
  unfold seenAs aheadFrom
  split
  · exact only_pure
  · exact only_bind (only_bind only_aheadBy fun _ => only_ite (only_bind only_places fun _ => only_aheadAll) only_pure) fun _ => only_pure
  · exact only_pure
theorem only_callAs : Only (callAs args via known fn l) := by unfold callAs; exact only_ite only_pure only_seenAs
/-- The places that stand for it. -/
def seenOf (c : Cx) (f : Fact) (m : J α) : α := (m c { f := f }).1
theorem Only.tri {m : J α} (h : Only m) (sm : Sm f f') (t : Tri c (fun w => w.f = f') m Q) : Tri c (fun w => w.f = f') m fun a w => Q a w ∧ a = seenOf c f m :=
  ⟨t.mono, fun w hw ok => ⟨t.spec w hw ok, (h c).1 w { f := f } (hw ▸ sm.symm)⟩⟩
/-- Whether it is for writing makes no difference to where it is. -/
theorem seenOf_w (w : Bool) : (seenOf c f (callAs args via true fn { l with w := w })).map (fun a => (a.loc, a.way)) = (seenOf c f (callAs args via true fn l)).map fun a => (a.loc, a.way) := by
  have no : ∀ l : Loan, callAs args via true fn l = seenAs args via l := fun _ => rfl
  rw [no, no]
  obtain ⟨loc, way, w0, far, by_⟩ := l
  unfold seenAs
  cases loc with
  | out x d => show List.map _ (List.map _ _) = List.map _ (List.map _ _); rw [List.map_map, List.map_map]; rfl
  | var x => show List.map _ (List.map _ _) = List.map _ (List.map _ _); rw [List.map_map, List.map_map]; rfl
  | _ => rfl
end
#print axioms only_callAs
end Ku.G
