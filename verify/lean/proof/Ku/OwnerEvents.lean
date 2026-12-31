import Ku.OwnerNames
/-! # Each event keeps the table right -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' s1 : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab} {rest : Rest} {seen : Nat → Nat → Bool} {t : Tables} {e : Ev}
/-- How what is left of a function comes out: nothing is lost, all that was there before the call is as it was, and there is a result. -/
def Aim (S : World) (s0 : Nat) (T : Objs) (st : St) (r : Got (Val × St)) : Prop := Calm r fun (v, st') => st'.lost = false ∧ Rel S T (· < s0) st st' ∧ v ≠ .none
theorem Aim.on (hl : Objs.le T U) (hm : ∀ o, o < s0 → o < T.n) (hr : Rel S T (· < s0) st s1) (h : Aim S s0 U s1 r) : Aim S s0 T st r := Calm.imp h fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, hr.trans (h2.le hl hm), h3⟩
theorem Rel.objs {P} (h : st'.objs = st.objs) : Rel S T P st st' := fun _ b _ hb => ⟨b, by rw [h]; exact hb, fun _ h => ⟨h, .rfl⟩⟩
/-- What is asked of what comes behind. -/
structure Holds (S : World) (pr : Prog) (seen : Nat → Nat → Bool) (t : Tables) (rest : Rest) : Prop where
  ev : ∀ {k i ρ st T s0 A}, Fine S T k ρ st → seen k i = true → (∃ f, pr.funs[k]? = some f ∧ f.prim = .no) → t.get k i = some A → Fr pr k ρ s0 A st → Aim S s0 T st (rest (.ev k i ρ) st)
  call : ∀ {k args vars st T}, Mem S T st → GlobT S T → FitL S T args (S.params k) → EnvT S T k vars → st.lost = false → (∀ v ∈ args, v ≠ .none) → Aim S st.objs.length T st (rest (.call k args vars) st)
  clean : ∀ {l st T}, Mem S T st → GlobT S T → (∀ v ∈ l, ∃ t, Fit_ S T v t) → st.lost = false → Calm (rest (.clean l) st) fun (_, st') => st'.lost = false ∧ Rel S T (· < st.objs.length) st st'
  vars : ∀ {k ρ st T s0 A B l}, Agree S pr k → Fine S T k ρ st → Fr pr k ρ s0 A st → Owner.clean pr k A l = some B → Calm (rest (.vars l ρ) st) fun (_, st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st'
  out : ∀ {k ρ st T s0 A y b o}, Agree S pr k → Fine S T k ρ st → Fr pr k ρ s0 A st → ρ.lookup y = some o → y ∉ mine pr k → (∀ b, st.objs[o]? = some b → b.val ≠ .none) → own S (S.ty k y) = true →
    Calm (rest (.vars [(y, b)] ρ) st) fun (_, st') => Fr pr k ρ s0 A st' ∧ Rel S T (fun q => q < s0 ∧ q ≠ o) st st' ∧ ∀ c, st'.objs[o]? = some c → c.live = true → c.val = .none
/-- All that is so where one event is. -/
structure Here (S : World) (pr : Prog) (seen : Nat → Nat → Bool) (t : Tables) (rest : Rest) (k : Nat) (e : Ev) (B : Tab) : Prop where
  keeps : Keeps S pr seen rest
  holds : Holds S pr seen t rest
  next : Next pr seen k e
  agree : Agree S pr k
  to : ∀ i ∈ e.to, ∃ C, t.get k i = some C ∧ le pr k B C = true
theorem Fr.lt (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) (e : ρ.lookup y = some o) : o < st.objs.length := by rw [hf.mem.size]; exact (hf.env _ _ e).1
theorem go_own (hh : Here S pr seen t rest k e B) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 B st) : Aim S s0 T st (goE rest k ρ e st i) := by
  unfold goE; split
  · rename_i j hj; have hj := List.mem_of_getElem? hj
    obtain ⟨C, h1, h2⟩ := hh.to j hj
    exact hh.holds.ev hf (hh.next.2 j hj) hh.next.1 h1 (h.weak h2)
  · trivial
theorem Fr.same (h : Fr pr k ρ s0 A st) (hs : Same st s1) (hl : s1.lost = st.lost) : Fr pr k ρ s0 A s1 := ⟨hl.trans h.lost, h.out, h.inj, by rw [hs.objs]; exact h.le, by rw [hs.objs]; exact h.sees⟩
theorem Aim.same (hs : Same st s1) (h : Aim S s0 T s1 r) : Aim S s0 T st r := Calm.imp h fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, .trans (.same hs) h2, h3⟩
theorem on_own (hh : Here S pr seen t rest k e B) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 B st) : Aim S s0 T st (onE rest k e st ρ) := by
  have coin : ∀ {i}, Aim S s0 T st (goE rest k ρ e st.coin.2 i) := .same same_coin (go_own hh (hf.same same_coin) (h.same same_coin lost_coin))
  unfold onE; split
  · dsimp only; split
    · split
      · exact go_own hh hf h
      · split
        · exact coin
        · exact calm_eval.bind fun (n, s1) h1 h2 => Aim.same (eval_same h1) (go_own hh (hf.same (eval_same h1)) (h.same (eval_same h1) h2))
    · exact go_own hh hf h
  · refine calm_find.bind fun (a, s1) h1 h2 => calm_read.bind fun w _ _ => ?_
    split
    · exact Aim.same (find_same h1) (go_own hh (hf.same (find_same h1)) (h.same (find_same h1) h2))
    · bad
    · bad
  · split
    · trivial
    · split
      · exact go_own hh hf h
      · exact coin
theorem vars_own (hh : Here S pr seen t rest k e B) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 A st) (hc : clean pr k A l = some C) :
    Calm (rest (.vars l ρ) st) fun (_, s1) => ∃ U, Objs.le T U ∧ Fine S U k ρ s1 ∧ Fr pr k ρ s0 C s1 ∧ Rel S T (· < s0) st s1 :=
  (hh.holds.vars hh.agree hf h hc).imp fun (_, s1) h1 ⟨h2, h3⟩ => by obtain ⟨U, k1, k2⟩ := hh.keeps.vars hf h1; exact ⟨U, k1, k2, h2, h3⟩
theorem done_own (hh : Here S pr seen t rest k e B) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 A st) (hc : clean pr k A e.gone = some B) : Aim S s0 T st (doneE rest k e st ρ) :=
  (vars_own hh hf h hc).bind fun (_, s1) _ ⟨_, k1, k2, k3, k4⟩ => Aim.on k1 (lt_of h hf) k4 (on_own hh k2 k3)
theorem ends_own (h : Fr pr k ρ s0 A st) (ha : Agree S pr k) (hf : Fine S T k ρ st) (ho : over S pr k A l = true) : Fr pr k ρ s0 A (ρ.ends st l) ∧ ∀ {P : Nat → Prop}, Rel S T P st (ρ.ends st l) := by
  have key : ∀ q : List Nat, (∀ o ∈ q, ∃ x ∈ l, ρ.lookup x = some o) → q.foldl (fun st o => match st.objs[o]? with | some b => if b.live then st.loses b.val else st | none => st) st = st := by
    intro q; induction q with
    | nil => intro _; rfl
    | cons o q ih =>
      intro hq
      obtain ⟨x, hx, e⟩ := hq o (List.mem_cons_self ..)
      have : (match st.objs[o]? with | some b => if b.live then st.loses b.val else st | none => st) = st := by
        split
        · rename_i b hb; split
          · rename_i hl
            refine loses_free ?_
            have h1 := List.all_eq_true.mp ho x hx
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
            obtain ⟨h1, h2⟩ := h1; have h1 := agree_of h1
            have hv := hf.mem.fits o b hb; rw [(hf.env x o e).2.1] at hv
            by_cases hs : pr.solo k x = true
            · rcases h2 with h2 | ⟨h2, h3⟩
              · rw [hs] at h2; simp at h2
              · have := h.sees x (owner_of h2) hs o b e hb hl; rw [h3] at this; rw [show b.val = .none from this]; rfl
            · exact free_owned hv (by rw [← h1]; simpa using hs)
          · rfl
        · rfl
      rw [List.foldl_cons, this]; exact ih fun o ho => hq o (List.mem_cons_of_mem _ ho)
  have he : ρ.ends st l = st.kill fun i _ => (l.filterMap fun x => ρ.lookup x).contains i := by
    unfold Env.ends; dsimp only
    exact congrArg (fun s => St.kill s _) (key _ fun o ho => by obtain ⟨x, h1, h2⟩ := List.mem_filterMap.mp ho; exact ⟨x, h1, h2⟩)
  rw [he]
  exact ⟨h.rel ha hf .kill h.lost, .kill⟩
theorem hands_own {l : List Nat} (h : Fr pr k ρ s0 A st) (hf : Fine S T k ρ st) (hp : hands S pr k A l = some B) (hv : ∀ v ∈ vs, v ≠ .none) :
    Calm (l.foldlM (argE (pr.solo k) ρ) (vs, st)) fun (vs', st') => Fr pr k ρ s0 B st' ∧ Rel S T (· < s0) st st' ∧ ∀ v ∈ vs', v ≠ .none := by
  induction l generalizing A st vs with
  | nil => simp only [hands, Option.some.injEq] at hp; subst hp; exact ⟨h, .refl, hv⟩
  | cons x l ih =>
    simp only [hands, Option.bind_eq_some_iff] at hp; obtain ⟨A1, h1, h2⟩ := hp
    refine Calm.bind (P := fun (vs', s1) => Fine S T k ρ s1 ∧ Fr pr k ρ s0 A1 s1 ∧ Rel S T (· < s0) st s1 ∧ ∀ v ∈ vs', v ≠ .none) ?_ fun (vs', s1) _ ⟨k1, k2, k3, k4⟩ => (ih k2 k1 h2 k4).imp fun _ _ ⟨k5, k6, k7⟩ => ⟨k5, k3.trans k6, k7⟩
    exact (hand_own h hf h1).bind fun (v, s1) h3 ⟨k1, k2, k3, _⟩ => ⟨(hand_keeps hf h3).1, k1, k2, fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hv w hw
      · rw [List.mem_singleton.mp hw]; exact k3⟩
theorem calm_whole {l : List Val} : Calm (st.whole n l) Any := by
  have map : ∀ {l : List Nat} {f : Nat → Got Val}, (∀ i, Calm (f i) Any) → Calm (l.mapM f) Any := by
    intro l f hf
    have : ∀ acc, Calm (List.mapM.loop f l acc) Any := by
      induction l with
      | nil => intro acc; exact trivial
      | cons a l ih => intro acc; exact (hf a).bind fun _ _ _ => ih _
    exact this []
  induction n generalizing l with
  | zero => exact trivial
  | succ n ih =>
    cases l with
    | nil => exact trivial
    | cons v l =>
      unfold St.whole; split
      all_goals first
        | bad
        | exact ih
        | exact calm_read.bind fun _ _ _ => ih
        | exact (map fun _ => calm_read).bind fun _ _ _ => ih
/-- Nothing was there, or what was there has no owner by its type. -/
theorem was_free (hf : Fine S T k ρ st) (ha : AdrM S T a q) (hq : own S q.1 = false) (hb : q.2.1 = false) : (match st.read a with | .ok w => w | _ => .none : Val).owned = [] := by
  obtain ⟨u, b, m⟩ := q; dsimp only at hq hb; subst hb
  split
  · rename_i w h; exact free_owned (mem_read hf.mem h ha.at_) hq
  · rfl
theorem free_write {P} (ha : AdrM S T a (u, false, m)) (hq : own S u = false) (h : st.write a v = .ok st') : Rel S T P st st' :=
  .write h fun hw ho => by rw [AdrM.top ha hw, hq] at ho; simp at ho
/-- A variable outside of this closure gets another value. -/
theorem Fr.other (h : Fr pr k ρ s0 A st) (ho : o < s0) (ok : st.write { o := o } v = .ok st') : Fr pr k ρ s0 A st' := by
  obtain ⟨hlen, _, v', _, _, _, h4⟩ := write_each ok
  refine ⟨(lost_write ok).trans h.lost, h.out, h.inj, by rw [hlen]; exact h.le, fun y hy hs q c e1 e2 e3 => ?_⟩
  have hlt : q < st.objs.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp e2).1
  obtain ⟨c', h5, h6, h7⟩ := h4 q _ (List.getElem?_eq_getElem hlt)
  rw [e2] at h5; cases h5
  have : s0 ≤ q := (h.out y q e1).mp hy
  rw [h7, ite_eq_right (by dsimp only; omega)]
  exact h.sees y hy hs q _ e1 (List.getElem?_eq_getElem hlt) (h6 e3)
theorem own_slice : own S (.slice u m) = false := by
  unfold own Defs.own; rw [show Defs.deep = 59 + 1 from rfl, Defs.some_]; simp [Defs.isOwn, Defs.inside]
end Ku.Owner
