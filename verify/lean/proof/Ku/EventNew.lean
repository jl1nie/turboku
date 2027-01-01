import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! F: transporting facts across allocation of a fresh variable. The
environment grows at its front and the memory list grows at its end. -/

abbrev newSt (st : St) (v : Val) : St := { st with objs := st.objs ++ [{val := v}] }

abbrev newEnv (ρ : Env) (st : St) (x : Nat) : Env := (x,st.objs.length) :: ρ

theorem new_lookup_self (ρ : Env) (st : St) (x : Nat) :
    (newEnv ρ st x).lookup x = some st.objs.length := by simp [newEnv]

theorem new_lookup_other {ρ : Env} {st : St} {x y : Nat} (h : y ≠ x) :
    (newEnv ρ st x).lookup y = ρ.lookup y := by simp [List.lookup, show (y == x) = false by simpa using h]

theorem new_lookup_forward {ρ : Env} {st : St} {x y o : Nat}
    (fresh : ρ.lookup x = none) (h : ρ.lookup y = some o) :
    (newEnv ρ st x).lookup y = some o := by
  have hn : y ≠ x := by rintro rfl; rw [fresh] at h; cases h
  rw [new_lookup_other hn, h]

theorem new_obj_old {st : St} {v : Val} {o : Nat} (h : o < st.objs.length) :
    (newSt st v).objs[o]? = st.objs[o]? := by
  simp [List.getElem?_append, h]

theorem new_obj_self (st : St) (v : Val) :
    (newSt st v).objs[st.objs.length]? = some {val := v} := by
  simp

theorem new_obj_forward {st : St} {v : Val} {o : Nat} {b : Obj}
    (h : st.objs[o]? = some b) : (newSt st v).objs[o]? = some b := by
  rw [new_obj_old (List.getElem?_eq_some_iff.mp h).1, h]

theorem new_node_back {st : St} {v : Val} {o : Nat} {b : Obj}
    (h : (newSt st v).objs[o]? = some b) (hn : b.arena.isSome = true) :
    st.objs[o]? = some b := by
  by_cases hl : o < st.objs.length
  · rwa [new_obj_old hl] at h
  · have ho := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_cons, List.length_nil] at ho
    have e : o = st.objs.length := by omega
    subst o
    rw [new_obj_self] at h
    cases h
    cases hn

theorem new_read {st : St} {v u : Val} {a : Base.At}
    (h : st.read a = .ok u) : (newSt st v).read a = .ok u := by
  unfold St.read at h ⊢
  simp only [bind] at h ⊢
  obtain ⟨b,hb,hu⟩ := Got.bind_ok h
  have hs : st.objs[a.o]? = some b ∧ b.live = true := by
    unfold St.obj at hb
    split at hb
    · split at hb
      · rename_i e hl; cases hb; exact ⟨e,hl⟩
      · simp at hb
    · simp at hb
  simp [St.obj, new_obj_forward hs.1, hs.2, Base.Got.bind, hu]

theorem new_is {g : Call} {ρ : Env} {st : St} {v : Val}
    {x : Nat} {l : Loc} {o : Nat} (fresh : ρ.lookup x = none)
    (h : Is g ρ st l o) : Is g (newEnv ρ st x) (newSt st v) l o := by
  cases l <;> try exact h
  · exact new_lookup_forward fresh h
  · obtain ⟨b,hb,hn⟩ := h
    exact ⟨b,new_obj_forward hb,hn⟩

theorem new_from {g : Call} {ρ : Env} {st : St} {x : Nat}
    {l : Loc} {k : Ref} (fresh : ρ.lookup x = none) (h : From g ρ l k) :
    From g (newEnv ρ st x) l k := by
  cases l <;> try exact h
  exact ⟨new_lookup_forward fresh h.1,h.2⟩

theorem new_way {g : Call} {ρ : Env} {st : St} {x : Nat}
    {l : Loan} {b : Bool} {o : Nat} {w : List Sel}
    (fresh : ρ.lookup x = none) (h : Way g ρ l b o w) :
    Way g (newEnv ρ st x) l b o w := by
  obtain ⟨k,t,r,hf,ho,hw,hs,ht,ha⟩ := h
  exact ⟨k,t,r,new_from fresh hf,ho,hw,hs,ht,ha⟩

theorem new_tells {g : Call} {ρ : Env} {st : St} {x : Nat} {l : Loan} {r : Ref}
    (fresh : ρ.lookup x = none) (h : Tells g ρ l r) :
    Tells g (newEnv ρ st x) l r :=
  ⟨new_way fresh h.1,h.2⟩

theorem new_reach_back {st : St} {v : Val} {r k : Ref}
    (h : Reach (newSt st v) r k) : Reach st r k := by
  induction h with
  | here => exact .here
  | on _ hb hn hr ih => exact .on ih (new_node_back hb hn) hn hr

theorem new_there {st : St} {v : Val} {r : Ref} (h : There st r) :
    There (newSt st v) r := by
  intro k hk
  obtain ⟨u,hu,hn,hs⟩ := h k (new_reach_back hk)
  exact ⟨u,new_read hu,hn,hs⟩

theorem new_val {g : Call} {ρ : Env} {st : St} {v u : Val} {x : Nat} {A : VF}
    (fresh : ρ.lookup x = none) (h : Val' g ρ st u A) :
    Val' g (newEnv ρ st x) (newSt st v) u A := by
  refine ⟨h.empty,h.full,?_,?_,?_⟩
  · intro nb r hr
    obtain ⟨l,hl,ht⟩ := h.loans nb r hr
    exact ⟨l,hl,new_tells fresh ht⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := h.codes k hk
    exact ⟨h1,fun nb p hp => by
      obtain ⟨l,hl,hi⟩ := h2 nb p hp
      exact ⟨l,hl,new_is fresh hi⟩⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,new_tells fresh ht,fun h0 => new_there (hg h0)⟩

/-- G/I: all old environment/table addresses are in old memory. Allocation
does not manufacture a new value behind a previously named address. -/
theorem new_since {g : Call} {ρ : Env} {st : St} {v : Val} {O O' : List (Loc × VF)} (h : Since g ρ st O)
    (ho : ∀ l u, (l,u) ∈ O → ∃ u', (l,u') ∈ O' ∧ LessV u u') : Since g ρ (newSt st v) O' :=
  h.keep (fun o b _ _ h1 h2 => ⟨b,new_obj_forward h2,h1,rfl,rfl⟩)
    (fun l u hu => have ⟨u',h1,h2⟩ := ho l u hu; ⟨u',h1,by rw [h2.1]; exact fun _ h => h,fun w e => h2.2.2.elim (fun e' => ⟨w,e'.trans e⟩) id⟩)
    fun _ _ _ _ ⟨u,hu,hn,hs⟩ => ⟨u,new_read hu,hn,hs⟩

structure NewBoundary (g : Call) (ρ : Env) (st : St) : Prop where
  vars : ∀ x o, ρ.lookup x = some o → o < st.objs.length
  outs : ∀ x d k, g.outs x d k → k.o < st.objs.length
  globs : g.globs ≤ st.objs.length

theorem new_var_eq {g : Call} {ρ : Env} {st : St} {v : Val} {x y : Nat}
    (bound : NewBoundary g ρ st) (hy : y ≠ x) :
    (newSt st v).var (newEnv ρ st x) y = st.var ρ y := by
  simp only [St.var, Env.obj, new_lookup_other hy]
  cases hl : ρ.lookup y with
  | none => rfl
  | some o =>
    simp only [bind, Base.Got.bind, St.read, St.obj, new_obj_old (bound.vars y o hl)]

theorem new_out_back {g : Call} {ρ : Env} {st : St} {v u : Val}
    {x y d : Nat} (bound : NewBoundary g ρ st)
    (h : Lies g (newEnv ρ st x) (newSt st v) (.out y d) u) :
    Lies g ρ st (.out y d) u := by
  obtain ⟨k,b,hk,ho,hl,hv⟩ := h
  exact ⟨k,b,hk,by rwa [new_obj_old (bound.outs y d k hk)] at ho,hl,hv⟩

theorem new_glob_back {g : Call} {ρ : Env} {st : St} {v u : Val}
    {x n : Nat} (bound : NewBoundary g ρ st)
    (h : Lies g (newEnv ρ st x) (newSt st v) (.glob n) u) :
    Lies g ρ st (.glob n) u := by
  obtain ⟨o,b,hi,ho,hl,hv⟩ := h
  have hh : o < st.objs.length := by obtain ⟨rfl,h⟩ := hi; exact Nat.lt_of_lt_of_le h bound.globs
  exact ⟨o,b,hi,by rwa [new_obj_old hh] at ho,hl,hv⟩

theorem new_ofNode {st : St} {v : Val} {r : Ref} (h : OfNode (newSt st v) r) :
    OfNode st r := by
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,new_node_back hb hn,hn⟩

end Ku.Event
