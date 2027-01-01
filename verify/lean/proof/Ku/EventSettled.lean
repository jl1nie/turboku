import Ku.EventNew
import Ku.EventEnds
import Ku.Writes
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A scalar destination must not receive naked junk. Non-numeric values
may contain junk in their individual numeric fields. -/
def ScalarReady (t : Ty) (v : Val) : Prop :=
  (t.int = true ∨ t = .bool) → v ≠ .junk

theorem scalar_ready_none (t : Ty) : ScalarReady t .none := by intro _ h; cases h
theorem scalar_ready_ref (t : Ty) : ScalarReady t (.ref o w wr sl b nd) := by intro _ h; cases h
theorem scalar_ready_int (t : Ty) : ScalarReady t (.int n) := by intro _ h; cases h

theorem settled_read (h : Settled g ρ st) (ho : ρ.lookup x = some o)
    (hb : st.objs[o]? = some b) (hl : b.live = true)
    (ht : (g.T o).ty.int = true ∨ (g.T o).ty = .bool) : b.val ≠ .junk := by
  intro e
  apply h x o ho ht
  simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl,Val.get,bind,Got.bind,e]

theorem settled_iff_objects : Settled g ρ st ↔
    ∀ x o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true →
      ScalarReady (g.T o).ty b.val := by
  constructor
  · intro h x o b ho hb hl ht; exact settled_read h ho hb hl ht
  · intro h x o ho ht eq
    simp only [St.var,Env.obj,ho,bind,Got.bind,St.read,Val.get] at eq
    split at eq
    · rename_i b hb
      have hv : b.val = .junk := by injection eq
      unfold St.obj at hb
      split at hb
      · split at hb
        · rename_i e hl
          cases hb
          exact h x o _ ho e hl ht hv
        · cases hb
      · cases hb
    · cases eq
    · cases eq

theorem val_set_not_junk {v u out : Val} {w : List Sel}
    (h : v.set w u = .ok out) (ready : w = [] → u ≠ .junk) : out ≠ .junk := by
  cases w with
  | nil =>
    cases h
    exact ready rfl
  | cons a w =>
    simp only [Val.set, bind] at h
    split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨_,_,h⟩ := Got.bind_ok h
         obtain ⟨_,_,h⟩ := Got.bind_ok h
         cases h; simp; done)
      | skip
    · split at h
      · obtain ⟨_,_,h⟩ := Got.bind_ok h
        obtain ⟨_,_,h⟩ := Got.bind_ok h
        cases h; simp
      · split at h <;> cases h <;> simp

/-- Successful writes never resurrect a dead object. -/
theorem write_live_back {st s : St} {a : Base.At} {v : Val} {i : Nat} {b b' : Obj}
    (hw : st.write a v = .ok s) (hb : st.objs[i]? = some b)
    (hb' : s.objs[i]? = some b') (live : b'.live = true) : b.live = true := by
  simp only [St.write,bind] at hw
  obtain ⟨u,hu,hw⟩ := Got.bind_ok hw
  obtain ⟨v',_,hw⟩ := Got.bind_ok hw
  cases hw
  have hu' : st.objs[a.o]? = some u ∧ u.live = true := by
    unfold St.obj at hu
    split at hu
    · split at hu
      · rename_i h h'; cases hu; exact ⟨h,h'⟩
      · simp at hu
    · simp at hu
  by_cases eq : i = a.o
  · subst i
    rw [hu'.1] at hb; cases hb; exact hu'.2
  · dsimp only at hb'
    split at hb'
    · simp only [List.getElem?_map,List.getElem?_set_ne (Ne.symm eq),hb,Option.map_some,Option.some.injEq] at hb'
      split at hb'
      · cases hb'; simp at live
      · cases hb'; exact live
    · simp [List.getElem?_set_ne (Ne.symm eq),hb] at hb'
      cases hb'; exact live

theorem Settled.write {g : Call} {ρ : Env} {st s : St} {a : Base.At} {v : Val}
    (h : Settled g ρ st) (hw : st.write a v = .ok s)
    (ready : ∀ x, ρ.lookup x = some a.o → a.way = [] → ScalarReady (g.T a.o).ty v) : Settled g ρ s := by
  rw [settled_iff_objects] at h ⊢
  intro x o b' ho hb' hbl ht
  have bound : o < st.objs.length := by rw [← (write_objs hw).1]; exact (List.getElem?_eq_some_iff.mp hb').1
  have hb := List.getElem?_eq_getElem bound
  obtain ⟨b'',hb'',_,hval⟩ := (write_objs hw).2 _ _ hb
  rw [hb'] at hb''; cases hb''
  rcases hval with ⟨_,eq⟩ | ⟨rfl,_,eq⟩
  · rw [eq]
    exact h x o _ ho hb (write_live_back hw hb hb' hbl) ht
  · exact val_set_not_junk eq (fun hw => ready x ho hw ht)

/-- Grown extends the object type table; existing variable types stay fixed. -/
theorem Settled.grown_same_vars {g g' : Call} {ρ : Env} {st s : St}
    (h : Settled g ρ st) (grow : Grown g g')
    (bound : ∀ x o, ρ.lookup x = some o → o < g.T.n)
    (vars : ∀ x, s.var ρ x = st.var ρ x) : Settled g' ρ s := by
  obtain ⟨U,rfl,le⟩ := grow
  intro x o ho ht
  rw [vars]
  exact h x o ho (by simpa only [le.2 _ (bound x o ho)] using ht)

theorem Settled.new_env {g g' : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    (h : Settled g ρ st) (grow : Grown g g')
    (bound : ∀ y o, ρ.lookup y = some o → o < g.T.n)
    (size : g.T.n = st.objs.length)
    (ready : ScalarReady (g'.T st.objs.length).ty v) :
    Settled g' (newEnv ρ st x) (newSt st v) := by
  rw [settled_iff_objects] at h ⊢
  intro y o b ho hb hl ht
  by_cases e : y = x
  · subst y
    rw [new_lookup_self] at ho; cases ho
    rw [new_obj_self] at hb; cases hb
    exact ready ht
  · rw [new_lookup_other e] at ho
    have hbound := bound y o ho
    rw [new_obj_old (by omega)] at hb
    obtain ⟨U,rfl,le⟩ := grow
    exact h y o b ho hb hl (by simpa only [le.2 _ hbound] using ht)

theorem Settled.kill (h : Settled g ρ st) (p : Nat → Obj → Bool) :
    Settled g ρ (st.kill p) := by
  rw [settled_iff_objects] at h ⊢
  intro x o b ho hb hl ht
  simp only [St.kill,List.getElem?_mapIdx] at hb
  cases e : st.objs[o]? with
  | none => simp [e] at hb
  | some b0 =>
    simp only [e,Option.map_some,Option.some.injEq] at hb
    split at hb
    · cases hb; simp at hl
    · cases hb; exact h x o _ ho e hl ht

theorem Settled.ends (h : Settled g ρ st) (l : List Nat) :
    Settled g ρ (ρ.ends st l) :=
  (Settled.kill h _).same (ends_same_kill st ρ l)

theorem Settled.back (h : Settled g ρ st) : Settled g ρ (st.back a since) := Settled.kill h _

theorem Settled.set_existing {g : Call} {ρ : Env} {st s : St} {x o : Nat} {v : Val}
    (h : Settled g ρ st) (ho : ρ.lookup x = some o)
    (hw : Base.set st ρ x v = .ok (s,ρ))
    (ready : ScalarReady (g.T o).ty v) : Settled g ρ s := by
  simp only [Base.set,ho,bind] at hw
  obtain ⟨w,_,hw⟩ := Got.bind_ok hw
  obtain ⟨s',hs,hw⟩ := Got.bind_ok hw
  cases hw
  exact Settled.write (h.same same_loses) hs (fun _ _ _ => ready)

#print axioms settled_iff_objects
#print axioms Settled.write
#print axioms Settled.new_env
end Ku.Event.Revised
