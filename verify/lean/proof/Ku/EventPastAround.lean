import Ku.EventPastDefLendSome
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- A successful actual read of an indexed slot implies that the
parent was a countable array/list, even if its logical count is zero. -/
theorem read_idx_parent {st : St} {o n : Nat} {w : List Sel} {v : Val}
    (h : st.read {o := o,way := w ++ [.idx n]} = .ok v) :
    ∃ u k, st.read {o := o,way := w} = .ok u ∧ count u = .ok k := by
  unfold St.read at h ⊢
  simp only [bind] at h ⊢
  obtain ⟨b,hb,hr⟩ := Got.bind_ok h
  rw [get_app] at hr
  obtain ⟨u,hu,hsel⟩ := Got.bind_ok hr
  have hs : u.sel (.idx n) = .ok v := by
    cases e : u.sel (.idx n) <;> simp_all [Val.get,bind,Got.bind]
  have cnt : ∃ k, count u = .ok k := by
    cases u <;> simp [Val.sel] at hs <;> exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := cnt
  exact ⟨u,k,by simp [hb,hu,Got.bind],hk⟩

theorem last_index_shape {w : List Sel} {n : Nat} (h : w.getLast? = some (.idx n)) :
    w = w.dropLast ++ [.idx n] := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases w with
    | nil => simp at h; subst a; rfl
    | cons b w =>
      have e := ih (by simpa using h)
      rw [List.dropLast_cons_cons]
      exact congrArg (List.cons a) e

/-- Exact `around` computation used by .rest and .other. The logical
count may differ from the backed array length; in particular count zero
is not a failure here. -/
def actualAround (st : St) (a : Base.At) : Base.Got (Option (List Sel × Nat)) :=
  match a.way.getLast? with
  | some (.idx _) => do .ok (some (a.way.dropLast, ← count (← st.read {o := a.o,way := a.way.dropLast})))
  | _ => .ok none

theorem around_exists {st : St} {a : Base.At} {v : Val} (h : st.read a = .ok v) :
    ∃ z, actualAround st a = .ok z := by
  unfold actualAround
  split
  · rename_i n he
    have shape := last_index_shape he
    have hr : st.read {o := a.o,way := a.way.dropLast ++ [.idx n]} = .ok v := by
      have e : a.way.dropLast ++ [.idx n] = a.way := shape.symm
      simpa [St.read,e] using h
    obtain ⟨u,k,hu,hk⟩ := read_idx_parent hr
    exact ⟨some (a.way.dropLast,k),by simp [hu,hk,bind,Got.bind]⟩
  · exact ⟨none,rfl⟩

/-- Actual iterator part execution cannot fail at the parent/count
calculation. Its chosen reference's type and semantic loan remain E/I
obligations; this only establishes the machine prefix and memory frame. -/
theorem lend_around_machine_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {p : Place} {r : Found} {t : Ty} {b wr : Bool} {as : View}
    (ht : TypCore c g ρ st) (find : Finds g ρ st p r t b)
    (kind : as = .other ∨ as = .rest) :
    Safe (Part.make st ρ none (.lend p wr as)) fun (_,s) => Same st s := by
  rcases find with stop | ⟨a,s,hs,hp,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · obtain ⟨v,hv⟩ := found_read_core (ht.same hs) fnd
    obtain ⟨z,hz⟩ := around_exists hv
    rcases kind with rfl | rfl
    · simp only [Part.make,St.find,hp,hv,bind,Got.bind]
      change Safe ((actualAround s a).bind fun z => match z with
        | some (u,n) => if n = 0 then .ok (Val.ref a.o a.way wr none (match a.since with | some t => t | _ => s.now) false,s.coin.2) else .ok (Val.ref a.o (u ++ [.idx (s.coin.1 % n)]) wr none (match a.since with | some t => t | _ => s.now) false,s.coin.2)
        | none => .ok (Val.ref a.o a.way wr none (match a.since with | some t => t | _ => s.now) false,s.coin.2)) _
      rw [hz]
      cases z with
      | none => exact hs.trans same_coin
      | some z => obtain ⟨u,n⟩ := z; simp only [Got.bind]; split <;> exact hs.trans same_coin
    · simp only [Part.make,St.find,hp,hv,bind,Got.bind]
      change Safe ((actualAround s a).bind fun z => .ok (match z with
        | some (u,n) => Val.ref a.o u wr (some (s.coin.1 % (n+1),s.coin.2.coin.1 % (n - s.coin.1 % (n+1) + 1))) (match a.since with | some t => t | _ => s.now) false
        | none => Val.ref a.o a.way wr a.s (match a.since with | some t => t | _ => s.now) false,s.coin.2.coin.2)) _
      rw [hz]
      exact (hs.trans same_coin).trans same_coin

#print axioms read_idx_parent
#print axioms last_index_shape
#print axioms around_exists
#print axioms lend_around_machine_safe_core
end Ku.Event.Revised
