import Ku.EventMorePlace
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- An actual write at the count, nested at any typed list location,
sets precisely that slot and leaves the original count unchanged. -/
theorem list_slot_set_get {v v' x : Val} {w : List Sel} {l : List Val} {k : Nat}
    (read : v.get w = .ok (.list l k)) (bound : k < l.length)
    (write : v.set (w ++ [.idx k]) x = .ok v') :
    v'.get w = .ok (.list (l.set k x) k) := by
  induction w generalizing v v' with
  | nil =>
    cases read
    simp only [List.nil_append,Val.set,Val.sel,bind,Got.bind] at write
    have hn : nth l k .outside = .ok l[k] := by simp [nth,List.getElem?_eq_getElem bound]
    rw [hn] at write
    simpa [Got.bind,Val.set,Val.get] using write.symm
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok read
    simp only [List.cons_append] at write
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    all_goals try
      (simp only [Val.set,hu,bind,Got.bind] at write
       obtain ⟨u',hset,ee⟩ := Got.bind_ok write
       cases ee
       simp only [Val.get,Val.sel]
       rw [nth_set hu]
       simp only [ite_true,Got.bind]
       exact ih hget hset)
    all_goals
      rename_i t l0 tag j raw
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at write
        obtain ⟨u',hset,ee⟩ := Got.bind_ok write
        cases ee
        simp only [Val.get,Val.sel,he,ite_true]
        rw [nth_set hu]
        simp only [ite_true,Got.bind]
        exact ih hget hset
      · cases raw with
        | none => simp [Val.sel,he] at hu
        | some r =>
          simp [Val.sel,he] at hu
          subst u
          have hh := (junk_no_list r).get hget
          cases hh

#print axioms list_slot_set_get
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual machine write at the count produces a nonempty next slot
of the same list. The type of that slot follows from the write's type
preservation and the old list path; no post-More premise is used. -/
theorem list_slot_write {st s : St} {a : Base.At} {l : List Val} {k : Nat} {x : Val}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x := by
  obtain ⟨obj,hobj,hl,hget⟩ := read_get read
  obtain ⟨obj',hobj',_,he⟩ := (write_objs write).2 a.o obj hobj
  have lasts := nested_write_lasts write (by simp)
  have hl' := (lasts a.o obj obj' hobj hobj').trans hl
  rcases he with ⟨bad,_⟩ | ⟨_,_,hw⟩
  · exact (bad rfl).elim
  · have new := list_slot_set_get hget bound hw
    exact ⟨by simp [St.read,St.obj,hobj',hl',bind,Got.bind,new],
      List.getElem?_set_self bound⟩

theorem list_slot_write_fit {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {x : Val} {t : Ty}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s)
    (typ : Typ c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x ∧ Fits g.S false g.T x t := by
  obtain ⟨hr,hk⟩ := list_slot_write read bound write
  obtain ⟨obj,hobj,hl,hget⟩ := read_get hr
  have notRootNone : obj.val ≠ .none := by
    intro e
    rw [e] at hget
    cases aa : a.way with
    | nil => simp [aa,Val.get] at hget
    | cons y ys => cases y <;> simp [aa,Val.get,Val.sel,Got.bind] at hget
  have hf := get_fits ((typ.typed.fits _ _ hobj).resolve_left notRootNone) ty hget (by intro e; cases e)
  cases hf with
  | list h1 h2 h3 => exact ⟨hr,hk,h3 _ _ (.inl notNone) hk⟩

#print axioms list_slot_write
#print axioms list_slot_write_fit
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A successful write to a nonempty selector path cannot change any
other root value or live bit. -/
theorem nested_write_other_root {st s : St} {a : Base.At} {v : Val}
    (write : st.write a v = .ok s) (nested : a.way ≠ []) (other : o ≠ a.o) :
    s.read {o := o} = st.read {o := o} := by
  have size := (write_objs write).1
  by_cases bound : o < st.objs.length
  · have ho : st.objs[o]? = some st.objs[o] := List.getElem?_eq_getElem bound
    obtain ⟨b',hb',_,hv⟩ := (write_objs write).2 o _ ho
    have hl := nested_write_lasts write nested o _ b' ho hb'
    rcases hv with ⟨_,hv⟩ | ⟨bad,_,_⟩
    · simp only [St.read,St.obj,ho,hb',hl,bind]; split <;> simp [Got.bind,hv]
    · exact (other bad).elim
  · have ho : st.objs[o]? = none := List.getElem?_eq_none (by omega)
    have hs : s.objs[o]? = none := List.getElem?_eq_none (by omega)
    simp [St.read,St.obj,ho,hs,bind,Got.bind]

theorem place_root_after {ρ : Env} {st s : St} {p : Place} {a : Base.At}
    (bare : p.way = [])
    (hp : st.place ρ p = .ok (a,st)) :
    s.place ρ p = .ok (a,s) := by
  cases p with
  | mk root way =>
    simp only at bare
    subst way
    cases root with
    | var x =>
      cases hv : ρ.lookup x <;> simp [St.place,Env.obj,hv,St.at_,bind,Got.bind] at hp ⊢
      exact hp
    | glob o =>
      simp [St.place,St.at_,bind,Got.bind] at hp ⊢
      exact hp

theorem root_ref_not_list {st : St} {a : Base.At} {o : Nat} {l : List Val} {k : Nat}
    (hr : st.read {o := o} = .ok (.ref z w wr sl born nd))
    (hl : st.read a = .ok (.list l k)) : o ≠ a.o := by
  intro eq
  subst o
  obtain ⟨obj,hobj,hlive,hget⟩ := read_get hr
  obtain ⟨obj',hobj',_,hget'⟩ := read_get hl
  rw [hobj] at hobj'; cases hobj'
  simp only [Val.get,Got.ok.injEq] at hget
  rw [hget] at hget'
  cases hway : a.way with
  | nil => simp [hway,Val.get] at hget'
  | cons y ys => cases y <;> simp [hway,Val.get,Val.sel,Got.bind] at hget'

/-- The common lowering of l.push(x) through a temporary reference:
a single dereference from a variable or global, with no other selector.
The written slot is in a different object from the reference root,
therefore evaluating the list place after the write gives the same
address. -/
theorem place_one_deref_after {ρ : Env} {st s : St} {p : Place} {a : Base.At} {x : Val}
    {l : List Val} {k : Nat}
    (way : p.way = [.to]) (hp : st.place ρ p = .ok (a,st))
    (hr : st.read a = .ok (.list l k))
    (write : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    s.place ρ p = .ok (a,s) := by
  obtain ⟨o,root,h0⟩ := place_ok hp
  rw [way] at h0
  simp only [St.at_,bind] at h0
  obtain ⟨v,hv,h0⟩ := Got.bind_ok h0
  cases v <;> try (simp at h0; done)
  rename_i z w wr sl born nd
  have other : o ≠ a.o := root_ref_not_list hv hr
  have he := nested_write_other_root write (by simp) (show o ≠ a.o from other)
  have hv' : s.read {o := o} = .ok (.ref z w wr sl born nd) := he.trans hv
  rcases root with ho | ⟨r,ho,hx⟩
  · simp only [St.place,ho,way,bind,Got.bind,St.at_,hv']
    have eq := (Prod.mk.inj (Got.ok.inj h0)).1
    simp [eq]
  · simp only [St.place,ho,way,Env.obj,hx,bind,Got.bind,St.at_,hv']
    have eq := (Prod.mk.inj (Got.ok.inj h0)).1
    simp [eq]

/-- Establish More for the result of the actual last-slot write,
given the place-replay lemma. Root and one-dereference places discharge
replay above; longer paths still require the frame argument. -/
theorem more_of_list_slot_write {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : Typ c g ρ s) (live : Live S g k ρ s d)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p)
    (stable : MorePlace p) (idx : ∀ i, .elem i ∈ p.way → okIdx c i)
    (replay : s.place ρ p = .ok (a,s)) : More g ρ s f := by
  obtain ⟨hr,hx,hfit⟩ := list_slot_write_fit read bound write typ ty notNone
  intro q eq
  rw [hm] at eq; cases eq
  refine ⟨stable,fun s' hs => ⟨a,l.set n x,n,room,t,x,?_,?_,ty,?_,hx,notNone,hfit⟩⟩
  · exact (place_stable_replay (stable_steps_of_live live typ stable.no_random idx) hs replay).1
  · simpa only [St.read,St.obj,hs] using hr
  · simpa using bound

#print axioms nested_write_other_root
#print axioms place_root_after
#print axioms root_ref_not_list
#print axioms place_one_deref_after
#print axioms more_of_list_slot_write
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- For a root list or a temporary reference to a list, actual put
constructs More with no assumption about post-write address replay. -/
theorem more_of_simple_put {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (place : st.place ρ p = .ok (a,st)) (simple : p.way = [] ∨ p.way = [.to])
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : Typ c g ρ s) (live : Live S g k ρ s d)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p) : More g ρ s f := by
  have stable : MorePlace p := by
    rcases simple with h | h
    · left; simp [PartSteps,h]
    · exact .inr ⟨[],h,by simp [PartSteps]⟩
  have idx : ∀ i, .elem i ∈ p.way → okIdx c i := by
    rcases simple with h | h <;> intro i hi <;> simp [h] at hi
  refine more_of_list_slot_write read bound write typ live ty notNone hm stable idx ?_
  rcases simple with h | h
  · exact place_root_after h place
  · exact place_one_deref_after h place read write

#print axioms more_of_simple_put
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_more_after {ρ : Env} {st s : St} {p : Place} {a : Base.At} {x : Val}
    {l : List Val} {k : Nat}
    (more : MorePlace p) (hp : st.place ρ p = .ok (a,st))
    (hr : st.read a = .ok (.list l k))
    (write : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    s.place ρ p = .ok (a,s) := by
  rcases more with parts | ⟨w,way,parts⟩
  · exact (place_parts_replay parts hp).1
  · obtain ⟨o,root,h0⟩ := place_ok hp
    rw [way] at h0
    simp only [St.at_,bind] at h0
    obtain ⟨v,hv,h0⟩ := Got.bind_ok h0
    cases v <;> try (simp at h0; done)
    rename_i z ws wr sl born nd
    have other : o ≠ a.o := root_ref_not_list hv hr
    have he := nested_write_other_root write (by simp) (show o ≠ a.o from other)
    have hv' : s.read {o := o} = .ok (.ref z ws wr sl born nd) := he.trans hv
    have path := (at_parts_replay parts h0 (s := s)).1
    rcases root with ho | ⟨r,ho,hx⟩
    · simp only [St.place,ho,way,bind,Got.bind,St.at_,hv']
      exact path
    · simp only [St.place,ho,way,Env.obj,hx,bind,Got.bind,St.at_,hv']
      exact path

/-- The strong I shape removes the post-place assumption in the
general actual put-last proof. No restriction to root/simple deref. -/
theorem more_of_put_last {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (place : st.place ρ p = .ok (a,st)) (shape : MorePlace p)
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : Typ c g ρ s) (live : Live S g k ρ s d)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p) : More g ρ s f :=
  more_of_list_slot_write read bound write typ live ty notNone hm shape
    (fun i hi => (shape.no_index i hi).elim) (place_more_after shape place read write)

#print axioms place_more_after
#print axioms more_of_put_last
end Ku.Event.Revised
