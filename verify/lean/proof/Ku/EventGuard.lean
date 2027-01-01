import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # What the names stand for, from one event to the next

The continuation of an event is only asked at the events that `to` names, and only with an environment in which the names
that this event binds (`binds`) stand for something and all others for what they stood for. So what is true of the
environment alone is carried along once here (`guard`) and not in each of the 23 events. -/

/-- The names that an event binds (`Fun.mine` without the parameters). -/
def binds : Do → List Nat
  | .begin_ x _ | .def_ x .. | .swap x .. | .call x .. => [x]
  | .open_ _ l _ => l.map (·.1)
  | _ => []

structure EnvStep (l : List Nat) (ρ ρ' : Env) : Prop where
  same : ∀ x, x ∉ l → ρ'.lookup x = ρ.lookup x
  keep : ∀ x o, ρ.lookup x = some o → ∃ o', ρ'.lookup x = some o'
  bound : ∀ x, x ∈ l → ∃ o, ρ'.lookup x = some o

theorem EnvStep.refl : EnvStep [] ρ ρ := ⟨fun _ _ => rfl,fun _ o h => ⟨o,h⟩,fun _ h => by cases h⟩

theorem EnvStep.trans (h : EnvStep l ρ ρ') (j : EnvStep m ρ' ρ'') : EnvStep (l ++ m) ρ ρ'' := by
  refine ⟨fun x hx => ?_,fun x o e => ?_,fun x hx => ?_⟩
  · simp only [List.mem_append,not_or] at hx
    rw [j.same x hx.2,h.same x hx.1]
  · obtain ⟨o',h'⟩ := h.keep x o e
    exact j.keep x o' h'
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨o,e⟩ := h.bound x hx; exact j.keep x o e
    · exact j.bound x hx

theorem EnvStep.new (st : St) (ρ : Env) (x : Nat) (v : Val) : EnvStep [x] ρ (Base.new st ρ x v).2 := by
  refine ⟨fun y hy => ?_,fun y o e => ?_,fun y hy => ?_⟩
  · have : (y == x) = false := by simpa using hy
    simp [Base.new,List.lookup,this]
  · by_cases h : (y == x) = true
    · exact ⟨_,by simp [Base.new,List.lookup,h]; rfl⟩
    · have h : (y == x) = false := by simpa using h
      exact ⟨o,by simp [Base.new,List.lookup,h,e]⟩
  · have : y = x := by simpa using hy
    subst this
    exact ⟨_,by simp [Base.new,List.lookup]; rfl⟩

theorem EnvStep.set (h : Base.set st ρ x v = .ok (s,ρ')) : EnvStep [x] ρ ρ' := by
  unfold Base.set at h
  split at h
  · rename_i o ho
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    cases h
    refine ⟨fun _ _ => rfl,fun _ o e => ⟨o,e⟩,fun y hy => ?_⟩
    have : y = x := by simpa using hy
    subst this; exact ⟨o,ho⟩
  · cases h; exact .new st ρ x v

theorem EnvStep.open_ {p : Place} {a : Base.At} : ∀ (l : List (Nat × Part)) {st s : St} {ρ ρ' : Env},
    l.foldlM (openE p a) (st,ρ) = .ok (s,ρ') → EnvStep (l.map (·.1)) ρ ρ'
  | [],_,_,_,_,h => by cases h; exact .refl
  | (x,q) :: l,st,s,ρ,ρ',h => by
    rw [List.foldlM_cons] at h
    obtain ⟨⟨s1,ρ1⟩,h1,h2⟩ := Got.bind_ok h
    obtain ⟨⟨v,s0⟩,_,h1⟩ := Got.bind_ok h1
    exact (EnvStep.set h1).trans (EnvStep.open_ l h2)

theorem bind_same {x : Got α} {f g : α → Got β} (h : ∀ a, x = .ok a → f a = g a) : x.bind f = x.bind g := by
  cases x with
  | ok a => exact h a rfl
  | bad => rfl
  | stop => rfl

/-- **A literal that was put into a variable just now is in it.** The judge keeps that in `Fact.lit` for the event behind it,
where the temporary goes into a named variable; of a truth value nothing else says it. -/
def Fresh (e : Base.Ev) (ρ : Env) (st : St) : Prop :=
  ∀ x n, e.what = .def_ x .same [.num (.lit n)] → e.gone = [] → e.by_ = .any → ∀ v, st.var ρ x = .ok v → v = .int n

theorem fresh_of_set (h : Base.set st ρ x v = .ok (s,ρ')) (hu : s.var ρ' x = .ok u) : u = v := by
  obtain ⟨o,b,ho,hb,_,rfl⟩ := Ku.Cover.var_ok ρ' s hu
  unfold Base.set at h
  split at h
  · rename_i o' ho'
    obtain ⟨old,_,h⟩ := Got.bind_ok h
    obtain ⟨s',hw,h⟩ := Got.bind_ok h
    cases h
    rw [ho'] at ho; cases ho
    obtain ⟨len,keep⟩ := write_objs hw
    have hi : o < (st.loses old).objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨b',h1,_,h3⟩ := keep o _ (List.getElem?_eq_getElem hi)
    rw [hb] at h1; cases h1
    rcases h3 with ⟨h3,_⟩ | ⟨_,_,h3⟩
    · exact absurd rfl h3
    · simpa [Val.set] using h3.symm
  · rename_i hn
    cases h
    have ho : o = st.objs.length := by simpa [Base.new,List.lookup] using ho.symm
    subst ho
    have hb : b = {val := v} := by simpa [Base.new] using hb.symm
    rw [hb]

/-- The two continuations that are compared: the same at everything but events, and at those that `e` leads to. -/
structure SameNext (r r' : Rest) (k : Nat) (e : Base.Ev) (ρ : Env) : Prop where
  other : ∀ t s, (∀ k i ρ, t ≠ .ev k i ρ) → r t s = r' t s
  quiet : ∀ ρ st v s, r (.vars [] ρ) st = .ok (v,s) → s = st
  next : ∀ (j t : Nat) ρ' s, e.to[j]? = some t → EnvStep (binds e.what) ρ ρ' → Fresh e ρ' s → r (.ev k t ρ') s = r' (.ev k t ρ') s

theorem SameNext.go (h : SameNext r r' k e ρ) (env : EnvStep (binds e.what) ρ ρ') (st : St) (new : Fresh e ρ' st) (i : Nat) :
    goE r k ρ' e st i = goE r' k ρ' e st i := by
  unfold goE
  split
  · rename_i t ht; exact h.next i t ρ' st ht env new
  · rfl

theorem SameNext.on (h : SameNext r r' k e ρ) (env : EnvStep (binds e.what) ρ ρ') (st : St) (new : Fresh e ρ' st) :
    onE r k e st ρ' = onE r' k e st ρ' := by
  by_cases hb : e.by_ = .any
  · have go := h.go env
    have coin : Fresh e ρ' st.coin.2 := by
      intro x n h1 h2 h3 v hv
      refine new x n h1 h2 h3 v ?_
      have : st.coin.2.objs = st.objs := by unfold St.coin; split <;> rfl
      simpa only [St.var,St.read,St.obj,this] using hv
    unfold onE
    simp only [hb]
    split
    · rfl
    · split
      · exact go st new 0
      · exact go _ coin _
  · have hg : goE r k ρ' e = goE r' k ρ' e := funext fun s => funext fun i => h.go env s (fun _ _ _ _ h3 => absurd h3 hb) i
    unfold onE
    rw [hg]

theorem SameNext.done (h : SameNext r r' k e ρ) (env : EnvStep (binds e.what) ρ ρ') (st : St) (new : Fresh e ρ' st) :
    doneE r k e st ρ' = doneE r' k e st ρ' := by
  unfold doneE
  rw [h.other (.vars e.gone ρ') st (fun _ _ _ h => by cases h)]
  refine bind_same fun (v,s) hv => h.on env _ ?_
  intro x n h1 h2 h3 u hu
  rw [← h.other (.vars e.gone ρ') st (fun _ _ _ h => by cases h),h2] at hv
  cases h.quiet _ _ _ _ hv
  exact new x n h1 h2 h3 u hu

theorem step_same {pr : Prog} {r r' : Rest} (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (h : SameNext r r' k e ρ) : step pr r n (.ev k i ρ) st = step pr r' n (.ev k i ρ) st := by
  rw [step_ev hf he,step_ev hf he]
  have noDef : (∀ x how l, e.what ≠ .def_ x how l) → ∀ ρ s, Fresh e ρ s := fun hn _ _ x n h1 => absurd h1 (hn _ _ _)
  have keep : binds e.what = [] → ∀ s, doneE r k e s ρ = doneE r' k e s ρ :=
    fun hb s => h.done (by rw [hb]; exact .refl) s (noDef (fun x how l h1 => by rw [h1] at hb; cases hb) _ _)
  have vars : ∀ l ρ s, r (.vars l ρ) s = r' (.vars l ρ) s := fun l ρ s => h.other _ s (fun _ _ _ h => by cases h)
  have call : ∀ j l vs s, r (.call j l vs) s = r' (.call j l vs) s := fun j l vs s => h.other _ s (fun _ _ _ h => by cases h)
  unfold evE
  cases hw : e.what with
  | join | either | head | out | point => exact keep (by rw [hw]; rfl) st
  | begin_ x v => exact h.done (by rw [hw]; exact .new st ρ x v) _ (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
  | def_ x how l =>
    refine bind_same fun (_,s) e0 => bind_same fun _ e1 => bind_same fun (s2,ρ2) e2 => ?_
    refine h.done (by rw [hw]; exact .set e2) _ ?_
    intro y n h1 _ _ u hu
    rw [hw] at h1; cases h1
    simp only [makes,Part.make,NumE.eval,bind,Got.bind] at e0
    cases e0
    cases e1
    exact fresh_of_set e2 hu
  | put p x =>
    refine bind_same fun (_,s) _ => bind_same fun _ _ => ?_
    dsimp only
    rw [vars]
    refine bind_same fun _ _ => bind_same fun _ _ => bind_same fun _ _ => ?_
    exact h.on (by rw [hw]; exact .refl) _ (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
  | fill p x =>
    exact bind_same fun (_,s) _ => bind_same fun _ _ => bind_same fun _ _ => keep (by rw [hw]; rfl) _
  | swap old p x =>
    refine bind_same fun (_,s) _ => bind_same fun _ _ => bind_same fun _ _ => ?_
    dsimp only
    split
    · rfl
    · refine bind_same fun _ _ => bind_same fun (s2,ρ2) e2 => ?_
      exact h.done (by rw [hw]; exact .set e2) _ (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
  | look p deep =>
    refine bind_same fun (_,s) _ => bind_same fun _ _ => ?_
    have k0 := keep (by rw [hw]; rfl)
    dsimp only
    split
    · exact bind_same fun _ _ => k0 _
    · exact k0 _
  | aim p => exact bind_same fun (_,s) _ => bind_same fun _ _ => keep (by rw [hw]; rfl) _
  | tag p => exact bind_same fun (_,s) _ => bind_same fun _ _ => keep (by rw [hw]; rfl) _
  | change p m =>
    have k0 := keep (by rw [hw]; rfl)
    refine bind_same fun (_,s) _ => bind_same fun (_,_) _ => bind_same fun v _ => ?_
    simp only [k0]
  | open_ p names apart =>
    refine bind_same fun (a,s) _ => bind_same fun _ _ => bind_same fun (s2,ρ2) e2 => ?_
    have k0 : ∀ s, doneE r k e s ρ2 = doneE r' k e s ρ2 := fun s => h.done (by rw [hw]; exact .open_ names e2) s (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
    simp only [k0]
  | check a m le sure =>
    have k0 := keep (by rw [hw]; rfl)
    refine bind_same fun (_,s) _ => bind_same fun (_,_) _ => ?_
    simp only [k0]
  | size x m =>
    have k0 := keep (by rw [hw]; rfl)
    refine bind_same fun (_,s) _ => bind_same fun v _ => ?_
    split
    · split
      · exact bind_same fun _ _ => bind_same fun _ _ => k0 _
      · split
        · exact k0 _
        · rfl
    · rfl
    · rfl
  | call x f args =>
    refine bind_same fun (_,s) _ => bind_same fun (_,_) _ => ?_
    dsimp only
    rw [call]
    refine bind_same fun _ _ => bind_same fun (s2,ρ2) e2 => ?_
    exact h.done (by rw [hw]; exact .set e2) _ (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
  | drop x =>
    have k0 := keep (by rw [hw]; rfl)
    dsimp only
    rw [vars]
    exact bind_same fun _ _ => k0 _
  | end_ l | turn l | fail l =>
    dsimp only
    rw [vars]
    exact bind_same fun _ _ => h.on (by rw [hw]; exact .refl) _ (noDef (fun _ _ _ h => by rw [hw] at h; cases h) _ _)
  | ret x => simp only [vars]

end Ku.Event.Revised
