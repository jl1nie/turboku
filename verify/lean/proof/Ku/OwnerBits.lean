import Ku.Owner
/-! # Pieces for one owner: what has no owner by its type, and what leaves owners as they are -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' : St} {ρ : Env}
/-! ## What comes out calm -/
theorem Calm.bind {m : Got α} {f : α → Got β} (h : Calm m P) (k : ∀ a, m = .ok a → P a → Calm (f a) Q) : Calm (m.bind f) Q := by
  cases m with
  | ok a => exact k a rfl h
  | bad w => exact h
  | stop => trivial
theorem Calm.imp {m : Got α} (h : Calm m P) (k : ∀ a, m = .ok a → P a → Q a) : Calm m Q := by
  cases m with
  | ok a => exact k a rfl h
  | bad w => exact h
  | stop => trivial
theorem Calm.ok {a : α} {Q : α → Prop} (h : Q a) : Calm (.ok a) Q := h
theorem Calm.stop {Q : α → Prop} : Calm .stop Q := trivial
theorem Calm.ite [Decidable c] {a b : Got α} (h1 : c → Calm a Q) (h2 : ¬c → Calm b Q) : Calm (if c then a else b) Q := by split; exact h1 ‹_›; exact h2 ‹_›
theorem Calm.get {m : Got α} (h : Calm m Q) (e : m = .ok a) : Q a := by rw [e] at h; exact h
macro "bad" : tactic => `(tactic| (exact ⟨by simp, by simp⟩))
abbrev Any {α : Type} : α → Prop := fun _ => True
/-! ## What has no owner by its type -/
theorem some_more {D : Defs} {p : Ty → Bool} : ∀ {d t}, D.some_ p d t = false → D.some_ p (d + 1) t = false := by
  intro d; induction d with
  | zero => intro t h; simp [Defs.some_] at h
  | succ d ih =>
    intro t h
    rw [Defs.some_] at h ⊢
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
    exact ⟨h.1, fun u hu => by simpa using ih (by simpa using h.2 u hu)⟩
theorem own_in (h : own S t = false) (hu : u ∈ S.D.inside t) : own S u = false := by
  have h : S.D.some_ S.D.isOwn (59 + 1) t = false := h
  rw [Defs.some_] at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  exact some_more (by simpa using h.2 u hu)
theorem own_is (h : own S t = false) : S.D.isOwn t = false := by
  have h : S.D.some_ S.D.isOwn (59 + 1) t = false := h
  rw [Defs.some_] at h; simp only [Bool.or_eq_false_iff] at h; exact h.1
theorem ownedL_nil {l : List Val} (h : ∀ v ∈ l, v.owned = []) : ownedL l = [] := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [ownedL, h v (List.mem_cons_self ..), ih fun v hv => h v (List.mem_cons_of_mem _ hv)]; rfl
theorem free_owned (h : Fit_ S T v t) (ho : own S t = false) : v.owned = [] := by
  induction h with
  | none | int | junk | lent | shared | slice | zero | raw | code => rfl
  | own h => have := own_is ho; rw [h.2] at this; simp at this
  | mark h =>
    have := own_is ho; simp only [Mean.isMark] at h; split at h
    · rename_i e; simp only [Defs.isOwn] at this; simp only [this] at e; simp at e
    · simp at h
  | tup hl h ih =>
    refine ownedL_nil fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn this (own_in ho (List.mem_of_getElem? this))
  | arr _ h ih => exact ownedL_nil fun v hv => ih v hv (own_in ho (List.mem_singleton.mpr rfl))
  | list _ hk h ih =>
    refine ownedL_nil fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    by_cases e : v = .none
    · subst e; rfl
    · exact ih n v (.inl e) hn (own_in ho (List.mem_singleton.mpr rfl))
  | alt ht hl h ih =>
    refine ownedL_nil fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn this (own_in ho (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ht, List.mem_of_getElem? this⟩))
theorem loses_free (h : v.owned = []) : st.loses v = st := by simp [St.loses, h]
/-! ## Looking -/
theorem calm_nth (h : w = .shape ∨ w = .outside) : Calm (nth l n w) Any := by
  unfold nth; split
  · trivial
  · rcases h with rfl | rfl <;> bad
theorem calm_sel {v : Val} : Calm (v.sel s) Any := by
  unfold Val.sel; repeat' split
  all_goals first | exact calm_nth (.inl rfl) | exact calm_nth (.inr rfl) | trivial | bad
theorem calm_get {v : Val} : Calm (v.get w) Any := by
  induction w generalizing v with
  | nil => trivial
  | cons s w ih => exact calm_sel.bind fun _ _ _ => ih
theorem calm_obj : Calm (st.obj o) Any := by unfold St.obj; repeat' split
                                             all_goals first | trivial | bad
theorem calm_read : Calm (st.read a) Any := calm_obj.bind fun _ _ _ => calm_get
theorem calm_env : Calm (ρ.obj x) Any := by unfold Env.obj; split; trivial; bad
theorem calm_var : Calm (st.var ρ x) Any := calm_env.bind fun _ _ _ => calm_read
theorem calm_count : Calm (count v) Any := by unfold count; split <;> first | trivial | bad
/-- What was lost before is what is lost now. -/
abbrev Lost (st : St) {α : Type} : α × St → Prop := fun q => q.2.lost = st.lost
theorem lost_coin : st.coin.2.lost = st.lost := by unfold St.coin; split <;> rfl
theorem lost_any : st.any.2.lost = st.lost := by unfold St.any; exact lost_coin
theorem lost_saw : (st.saw a).lost = st.lost := by unfold St.saw; repeat' split
                                                   all_goals rfl
theorem lost_sees : (st.sees a v).lost = st.lost := by unfold St.sees; split; exact lost_saw.trans lost_saw; exact lost_saw
theorem calm_num : Calm (st.num v) (Lost st) := by unfold St.num; split <;> first | exact lost_any | rfl | bad
theorem calm_at : Calm (st.at_ ρ more a l) (Lost st) := by
  induction l generalizing st a with
  | nil => exact rfl
  | cons s l ih =>
    have to : ∀ {s1 : St} {b}, s1.lost = st.lost → Calm (s1.at_ ρ more b l) (Lost st) := fun h => ih.imp fun _ _ e => e.trans h
    have fin : ∀ {m : Nat} {b}, Calm (if m = 0 then .stop else st.coin.2.at_ ρ more b l) (Lost st) := .ite (fun _ => .stop) fun _ => to lost_coin
    have ask : ∀ {s1 : St} {c : Prop} [Decidable c] {s : Bool} {b}, s1.lost = st.lost → Calm (if c then s1.at_ ρ more b l else if s = true then .bad .outside else .stop) (Lost st) :=
      fun h => .ite (fun _ => to h) fun _ => .ite (fun _ => by bad) fun _ => .stop
    cases s with
    | part n => exact ih
    | in_ => exact ih
    | to =>
      refine Calm.bind calm_read fun v _ _ => ?_
      split; exact ih; bad; bad
    | elem i =>
      cases i with
      | near =>
        simp only [St.at_, bind]; split
        · exact calm_read.bind fun _ _ _ => calm_count.bind fun _ _ _ => fin
        · exact ih
      | any =>
        refine Calm.bind calm_read fun v _ _ => ?_
        dsimp only; split
        · exact fin
        · exact calm_count.bind fun _ _ _ => fin
      | last =>
        refine Calm.bind calm_read fun v _ _ => ?_
        have go : ∀ {f n : Nat}, Calm (match v with | .list l' n' => if n' < l'.length then st.at_ ρ more { a with way := a.way ++ [.idx (f + n')], s := .none } l else .stop | _ => .bad .shape) (Lost st) := by
          intro f n; split; exact .ite (fun _ => ih) fun _ => .stop; bad
        dsimp only; split
        · rename_i s _; exact go (f := s.1) (n := 0)
        · exact calm_count.bind fun _ _ _ => go (f := 0) (n := 0)
      | lit k s =>
        refine Calm.bind calm_read fun v _ _ => ?_
        dsimp only; split
        · exact ask rfl
        · exact calm_count.bind fun _ _ _ => ask rfl
      | var x s =>
        refine Calm.bind calm_read fun v _ _ => ?_
        dsimp only; split
        · exact calm_var.bind fun _ _ _ => calm_num.bind fun _ _ e => ask e
        · exact calm_count.bind fun _ _ _ => calm_var.bind fun _ _ _ => calm_num.bind fun _ _ e => ask e
theorem calm_place : Calm (st.place ρ p more) (Lost st) := by
  simp only [St.place, bind]; split
  · exact calm_env.bind fun _ _ _ => calm_at
  · exact calm_at
theorem calm_find : Calm (st.find ρ known p) (Lost st) := by unfold St.find; repeat' split
                                                             all_goals first | exact calm_at | exact calm_place
theorem lost_ops : (ops st op x y).2.lost = st.lost := by
  unfold ops; dsimp only; repeat' split
  all_goals first | rfl | exact lost_any | exact lost_coin
theorem calm_eval {e : NumE} : Calm (e.eval st ρ) (Lost st) := by
  induction e generalizing st with
  | any => exact lost_any
  | lit => exact rfl
  | at_ p => exact calm_place.bind fun _ _ h => calm_read.bind fun _ _ _ => calm_num.bind fun _ _ h2 => (lost_saw.trans h2).trans h
  | len p =>
    refine calm_place.bind fun _ _ h => calm_read.bind fun _ _ _ => ?_
    split; exact h; exact calm_count.bind fun _ _ _ => h
  | cut lo hi a ih => exact ih.bind fun _ _ h => h
  | bin op a b iha ihb =>
    unfold NumE.eval; simp only [bind]
    split <;> rename_i e <;> try (injection e; done)
    all_goals first | (cases e; done) | (injection e with e1 e2 e3; subst e1 e2 e3)
    all_goals refine iha.bind fun q _ h => ?_
    all_goals first
      | exact .ite (fun _ => h) fun _ => (ihb (st := q.2)).bind fun _ _ h2 => Calm.ok (h2.trans h)
      | exact .ite (fun _ => .stop) fun _ => (ihb (st := q.2)).imp fun _ _ h2 => h2.trans h
      | (refine Calm.bind ihb fun _ _ h2 => ?_; exact (lost_ops.trans h2).trans h)
/-! ## Writing -/
theorem calm_set {v : Val} : Calm (v.set w x) Any := by
  induction w generalizing v with
  | nil => trivial
  | cons s w ih =>
    unfold Val.set; repeat' split
    all_goals first | trivial | bad | exact calm_sel.bind fun _ _ _ => ih.bind fun _ _ _ => trivial
theorem lost_write (h : st.write a v = .ok st') : st'.lost = st.lost := by
  simp only [St.write, bind] at h; obtain ⟨b, _, h⟩ := Got.bind_ok h; obtain ⟨v', _, h⟩ := Got.bind_ok h; cases h; rfl
theorem calm_write : Calm (st.write a v) fun st' => st'.lost = st.lost := by
  have : Calm (st.write a v) Any := calm_obj.bind fun _ _ _ => calm_set.bind fun _ _ _ => trivial
  exact this.imp fun _ h _ => lost_write h
/-- Inside of nothing nothing is put. -/
theorem set_some {y : Val} (h : y.set (s :: w) x = .ok v') : y ≠ .none ∧ v' ≠ .none := by
  unfold Val.set at h
  have one : ∀ {m : Got Val} {g : Val → Got Val} {k : Val → Val}, (m.bind fun y => (g y).bind fun y => .ok (k y)) = .ok v' → ∃ y, v' = k y := by
    intro m g k h; obtain ⟨_, _, h⟩ := Got.bind_ok h; obtain ⟨z, _, h⟩ := Got.bind_ok h; exact ⟨z, (ok_inj h).symm⟩
  repeat' split at h
  all_goals first | (simp at h; done) | (obtain ⟨z, rfl⟩ := one h; exact ⟨by simp, by simp⟩) | (cases h; exact ⟨by simp, by simp⟩)
/-- What a write does to each object. -/
theorem write_each (h : st.write a v = .ok st') : st'.objs.length = st.objs.length ∧ ∃ b v', st.objs[a.o]? = some b ∧ b.live = true ∧ b.val.set a.way v = .ok v' ∧
    ∀ (o : Nat) (b1 : Obj), st.objs[o]? = some b1 → ∃ c : Obj, st'.objs[o]? = some c ∧ (c.live = true → b1.live = true) ∧ c.val = if o = a.o then v' else b1.val := by
  simp only [St.write, bind] at h; obtain ⟨b, hb, h⟩ := Got.bind_ok h; obtain ⟨v', hv, h⟩ := Got.bind_ok h; cases h
  have h1 : st.objs[a.o]? = some b ∧ b.live = true := by
    unfold St.obj at hb; split at hb
    · rename_i c e; split at hb
      · rename_i l; cases hb; exact ⟨e, l⟩
      · simp at hb
    · simp at hb
  have hlt := (List.getElem?_eq_some_iff.mp h1.1).1
  refine ⟨by dsimp only; split <;> simp, b, v', h1.1, h1.2, hv, fun o b1 h2 => ?_⟩
  have key : ∃ c : Obj, (st.objs.set a.o { b with val := v', log := (a.way, st.now + 1) :: b.log })[o]? = some c ∧ (c.live = true → b1.live = true) ∧ c.val = if o = a.o then v' else b1.val := by
    by_cases e : o = a.o
    · subst e; rw [h1.1] at h2; cases h2
      exact ⟨_, List.getElem?_set_self hlt, fun h => h, by simp⟩
    · exact ⟨b1, by rw [List.getElem?_set_ne (fun h => e h.symm)]; exact h2, fun h => h, by simp [e]⟩
  dsimp only; split
  · obtain ⟨c, k1, k2, k3⟩ := key
    refine ⟨_, by rw [List.getElem?_map, k1]; rfl, ?_, ?_⟩
    · dsimp only; split; simp; exact k2
    · have : ∀ {p : Prop} [Decidable p], (if p then { c with live := false } else c : Obj).val = c.val := by intro p _; split <;> rfl
      exact this.trans k3
  · exact key
theorem Rel.refl {P} : Rel S T P st st := fun _ b _ h => ⟨b, h, fun _ h => ⟨h, .rfl⟩⟩
theorem Rel.trans {P} (h : Rel S T P st s1) (k : Rel S T P s1 st') : Rel S T P st st' := fun o b hp hb => by
  obtain ⟨c, h1, h2⟩ := h o b hp hb; obtain ⟨d, h3, h4⟩ := k o c hp h1
  exact ⟨d, h3, fun ho hl => by obtain ⟨l1, e1⟩ := h4 ho hl; obtain ⟨l2, e2⟩ := h2 ho l1; exact ⟨l2, e2.trans e1⟩⟩
theorem Rel.imp {P Q : Nat → Prop} (h : Rel S T P st st') (k : ∀ o, Q o → P o) : Rel S T Q st st' := fun o b hp => h o b (k o hp)
theorem Rel.le {P} (hl : Objs.le T U) (hm : ∀ o, P o → o < T.n) (h : Rel S U P st st') : Rel S T P st st' := fun o b hp hb => by
  obtain ⟨c, h1, h2⟩ := h o b hp hb; exact ⟨c, h1, fun ho => h2 (by rw [hl.2 _ (hm o hp)]; exact ho)⟩
theorem Rel.same {P} (h : Same st st') : Rel S T P st st' := fun _ b _ hb => ⟨b, by rw [h.objs]; exact hb, fun _ h => ⟨h, .rfl⟩⟩
/-- A write to what has no owner, or one that puts something where something was. -/
theorem Rel.write {P} (h : st.write a v = .ok st') (hw : a.way = [] → own S (T a.o).ty = true → ∀ b, st.objs[a.o]? = some b → (b.val = .none ↔ v = .none)) : Rel S T P st st' := fun o b _ hb => by
  obtain ⟨_, b0, v', h1, _, h3, h4⟩ := write_each h
  obtain ⟨c, h5, h6, h7⟩ := h4 o b hb
  refine ⟨c, h5, fun ho hl => ⟨h6 hl, ?_⟩⟩
  rw [h7]; split
  · rename_i e; subst e; rw [h1] at hb; cases hb
    cases hq : a.way with
    | nil => rw [hq] at h3; cases h3; exact hw hq ho _ h1
    | cons s w => rw [hq] at h3; have := set_some h3; exact ⟨fun e => absurd e this.1, fun e => absurd e this.2⟩
  · exact .rfl
/-- The variable itself gets another value: all others stay. -/
theorem Rel.var {P} (h : st.write { o := o } v = .ok st') (hp : ∀ q, P q → q ≠ o) : Rel S T P st st' := fun q b hq hb => by
  obtain ⟨_, b0, v', h1, _, h3, h4⟩ := write_each h
  obtain ⟨c, h5, h6, h7⟩ := h4 q b hb
  exact ⟨c, h5, fun _ hl => ⟨h6 hl, by rw [h7, ite_eq_right (hp q hq)]⟩⟩
theorem Rel.push {P} (h : st'.objs = st.objs ++ [b]) : Rel S T P st st' := fun o c _ hc => ⟨c, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc, fun _ h => ⟨h, .rfl⟩⟩
theorem Rel.kill {P} {p : Nat → Obj → Bool} : Rel S T P st (st.kill p) := fun o b _ hb =>
  ⟨if p o b then { b with live := false } else b, by simp only [St.kill, List.getElem?_mapIdx, hb, Option.map], fun _ => by split; simp; exact fun h => ⟨h, .rfl⟩⟩
theorem Rel.anew {b : Bool} {P} {p : Nat → Obj → Bool} : Rel S T P st (if b then st.kill p else st) := by
  split
  · exact .kill
  · exact fun _ b _ hb => ⟨b, hb, fun _ h => ⟨h, .rfl⟩⟩
/-- A write where an arena may begin again: as the write, and then some nodes are gone. -/
theorem calm_writeAnew {b : Bool} {f : St → Got β} (h : ∀ s', st.write a v = .ok s' → s'.lost = st.lost →
    Calm (f (if b then s'.kill fun _ c => c.arena.any (· / 256 == a.o) else s')) Q) : Calm ((st.writeAnew b a v).bind f) Q := by
  unfold St.writeAnew
  cases e : st.write a v with
  | ok s' =>
    have := calm_write (st := st) (a := a) (v := v)
    rw [e] at this; exact h s' e this
  | bad w => have := calm_write (st := st) (a := a) (v := v); rw [e] at this; exact this
  | stop => trivial
end Ku.Owner
