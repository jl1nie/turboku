import Ku.EventMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def StableSteps (ρ : Env) (st : St) (w : List Step) : Prop :=
  (∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near) ∧
  ∀ x sure, .elem (.var x sure) ∈ w → st.var ρ x ≠ .ok .junk

theorem stable_steps_of_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {w : List Step} (live : Live S g k ρ st d) (ty : Typ c g ρ st)
    (static : ∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near)
    (idx : ∀ i, .elem i ∈ w → okIdx c i) : StableSteps ρ st w := by
  refine ⟨static,?_⟩
  intro x sure hx h
  cases ho : ρ.lookup x with
  | none => simp [St.var,Env.obj,ho,bind,Got.bind] at h
  | some o =>
    have ht := idx (.var x sure) hx
    exact live.settled x o ho (.inl (by rw [(ty.vars x o ho).1]; exact ht)) h

/-- A successful exact path does not consume any oracle value. Replaying
it against the same object memory finds exactly the same address and
leaves the new state unchanged. -/
theorem at_stable_replay {st s end_ : St} {ρ : Env} {a b : Base.At} {w : List Step}
    {more : Bool} (stable : StableSteps ρ st w) (same : s.objs = st.objs)
    (h : st.at_ ρ more a w = .ok (b,end_)) :
    s.at_ ρ more a w = .ok (b,s) ∧ end_ = st := by
  induction w generalizing a st s end_ with
  | nil =>
    cases h
    exact ⟨rfl,rfl⟩
  | cons x w ih =>
    have tail : StableSteps ρ st w := ⟨fun q hq => stable.1 q (List.mem_cons_of_mem _ hq),
      fun y h hy => stable.2 y h (List.mem_cons_of_mem _ hy)⟩
    have rd : ∀ a, s.read a = st.read a := by intro a; simp only [St.read,St.obj,same]
    have rv : ∀ x, s.var ρ x = st.var ρ x := by intro x; simp only [St.var,rd]
    have ask : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {sure : Bool},
        (if cond then st.at_ ρ more a' w else if sure then .bad .outside else .stop) = .ok (b,end_) →
        (if cond then s.at_ ρ more a' w else if sure then .bad .outside else .stop) = .ok (b,s) ∧ end_ = st := by
      intro cond _ a' sure he
      by_cases hc : cond
      · rw [ite_eq_left hc] at he ⊢
        exact ih tail same he
      · rw [ite_eq_right hc] at he
        split at he <;> cases he
    have last : ∀ {cond : Prop} [Decidable cond] {a' : Base.At},
        (if cond then st.at_ ρ more a' w else .stop) = .ok (b,end_) →
        (if cond then s.at_ ρ more a' w else .stop) = .ok (b,s) ∧ end_ = st := by
      intro cond _ a' he
      exact ask (sure := false) he
    cases x with
    | part n => exact ih tail same h
    | in_ => exact ih tail same h
    | to =>
      simp only [St.at_,bind] at h ⊢
      obtain ⟨v,hv,h⟩ := Got.bind_ok h
      rw [rd,hv]
      simp only [Got.bind]
      cases v <;> try cases h
      exact ih tail same h
    | elem i =>
      cases i with
      | any => exact ((stable.1 _ (List.mem_cons_self ..)).1 rfl).elim
      | near => exact ((stable.1 _ (List.mem_cons_self ..)).2 rfl).elim
      | _ =>
        all_goals
          simp only [St.at_,bind] at h ⊢
          obtain ⟨v,hv,h⟩ := Got.bind_ok h
          rw [rd,hv]; simp only [Got.bind]
          cases hs : a.s <;> simp only [hs] at h ⊢
        all_goals first
          | (obtain ⟨ct,hct,h⟩ := Got.bind_ok h
             rw [hct]
             simp only [Got.bind] at h ⊢)
          | (rename_i pair
             cases pair
             simp only [Got.bind] at h ⊢)
        all_goals try dsimp only at h ⊢
        all_goals try exact ask h
        all_goals try (cases v <;> (try dsimp only at h ⊢) <;> try cases h <;> exact last h)
        all_goals try exact last h
        all_goals
          obtain ⟨u,hu,h⟩ := Got.bind_ok h
          rw [rv,hu]; try simp only [Got.bind]
          obtain ⟨⟨z,s0⟩,hz,h⟩ := Got.bind_ok h
          cases u <;> try cases hz
        all_goals first
          | exact (stable.2 _ _ (List.mem_cons_self ..) hu).elim
          | (simp only [St.num]; exact ask h)

#print axioms stable_steps_of_live
#print axioms at_stable_replay
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_stable_replay {st s end_ : St} {ρ : Env} {p : Place} {a : Base.At}
    {more : Bool} (stable : StableSteps ρ st p.way) (same : s.objs = st.objs)
    (h : st.place ρ p more = .ok (a,end_)) :
    s.place ρ p more = .ok (a,s) ∧ end_ = st := by
  obtain ⟨o,root,hpath⟩ := place_ok h
  obtain ⟨hs,he⟩ := at_stable_replay stable same hpath
  refine ⟨?_,he⟩
  rcases root with ho | ⟨x,ho,hx⟩
  · simp [St.place,ho,bind,Got.bind,hs]
  · simp [St.place,ho,Env.obj,hx,bind,Got.bind,hs]

/-- The ListPlaceExact obligation of a shrinking change follows from an
actual successful read and I's selector condition, not from the new
length or a poststate hypothesis. -/
theorem exact_list_of_read {st end_ : St} {ρ : Env} {p : Place} {a : Base.At}
    {l : List Val} {k : Nat} (stable : StableSteps ρ st p.way)
    (place : st.place ρ p = .ok (a,end_)) (read : end_.read a = .ok (.list l k)) :
    ListPlaceExact ρ st p := by
  have eq := (place_stable_replay stable rfl place).2
  subst end_
  refine ⟨a,l,k,fun s same => ⟨(place_stable_replay stable same place).1,?_⟩⟩
  simpa only [St.read,St.obj,same] using read

theorem More.exact_of_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {d : List Nat} {p : Place} (h : More g ρ st f) (hm : f.more = some p)
    (live : Live S g k ρ st d) (ty : Typ c g ρ st) : ListPlaceExact ρ st p := by
  obtain ⟨clean,hw⟩ := h p hm
  obtain ⟨a,l,n,room,t,v,hp,hr,ht,hb,hv,hn,hfit⟩ := hw st rfl
  exact exact_list_of_read (stable_steps_of_live live ty clean.no_random (fun i hi => (clean.no_index i hi).elim)) hp hr

#print axioms place_stable_replay
#print axioms exact_list_of_read
#print axioms More.exact_of_live
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A put ending in .last first resolves exactly the ordinary prefix
place, then selects the slot at its list count. The machine's more flag
does not widen any index in that prefix. -/
theorem at_last_append_exact (st : St) (ρ : Env) (a : Base.At) (w : List Step)
    (stable : ∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near) :
    st.at_ ρ true a (w ++ [.elem .last]) =
      (st.at_ ρ false a w).bind (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
  induction w generalizing st a with
  | nil => rfl
  | cons x w ih =>
    have tail : ∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near :=
      fun q hq => stable q (List.mem_cons_of_mem _ hq)
    have hn : (w ++ [Step.elem Idx.last]).isEmpty = false := by cases w <;> rfl
    have branch : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {sure : Bool} {s : St},
        (if cond then s.at_ ρ true a' (w ++ [.elem .last]) else if sure then .bad .outside else .stop) =
        (if cond then s.at_ ρ false a' w else if sure then .bad .outside else .stop).bind
          (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
      intro cond _ a' sure s
      by_cases hc : cond
      · rw [ite_eq_left hc,ite_eq_left hc]
        exact ih s a' tail
      · rw [ite_eq_right hc,ite_eq_right hc]
        cases sure <;> rfl
    have last : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {s : St},
        (if cond then s.at_ ρ true a' (w ++ [.elem .last]) else .stop) =
        (if cond then s.at_ ρ false a' w else .stop).bind
          (fun (a,s) => s.at_ ρ true a [.elem .last]) :=
      by intro cond inst a0 s0; exact branch (sure := false)
    cases x with
    | part j => exact ih _ _ tail
    | in_ j k r => exact ih _ _ tail
    | to =>
      simp only [List.cons_append,St.at_,bind]
      cases h : st.read a <;> simp only [Got.bind]
      rename_i v
      cases v <;> try rfl
      exact ih _ _ tail
    | elem i =>
      cases i with
      | any => exact ((stable _ (List.mem_cons_self ..)).1 rfl).elim
      | near => exact ((stable _ (List.mem_cons_self ..)).2 rfl).elim
      | var x sure =>
        simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
        cases h : st.read a <;> simp only [Got.bind]
        rename_i v
        cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals cases hvar : st.var ρ x <;> try rfl
        all_goals try dsimp only
        all_goals
          rename_i v'
          cases hnum : st.num v' <;> try rfl
          try dsimp only
          exact branch
      | _ =>
        all_goals
          simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
          cases h : st.read a <;> simp only [Got.bind]
          rename_i v
          cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals try exact branch
        all_goals try (cases v <;> try dsimp only <;> try rfl <;> exact last)
        all_goals exact last

#print axioms at_last_append_exact
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_last_append {st : St} {ρ : Env} {p : Place}
    (stable : MorePlace p) :
    st.place ρ {p with way := p.way ++ [.elem .last]} true =
      (st.place ρ p false).bind (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => exact at_last_append_exact st ρ {o := o} way stable.no_random
    | var x =>
      simp only [St.place,bind]
      cases h : ρ.obj x <;> simp only [Got.bind]
      exact at_last_append_exact _ _ _ _ stable.no_random

/-- For the actual last selector of a non-bare list, it points exactly
at count and does not change the state. -/
theorem last_slot {st s : St} {ρ : Env} {a b : Base.At}
    (none : a.s = Option.none)
    (h : st.at_ ρ true a [.elem .last] = .ok (b,s)) :
    ∃ l k, st.read a = .ok (.list l k) ∧ k < l.length ∧
      b = {a with way := a.way ++ [.idx k],s := Option.none} ∧ s = st := by
  simp only [St.at_,bind,none] at h
  obtain ⟨v,hv,h⟩ := Got.bind_ok h
  cases v <;> try cases h
  rename_i l k
  simp only [count,Got.bind,Nat.zero_add] at h
  by_cases hk : k < l.length
  · rw [ite_eq_left hk] at h
    cases h
    exact ⟨l,k,hv,hk,rfl,rfl⟩
  · rw [ite_eq_right hk] at h
    cases h

/-- Put's resolved address is the first empty slot of the ordinary list
location. The caller supplies the non-bare type/shape fact for the
prefix, not an assumed write or new invariant. -/
theorem put_last_address {st s : St} {ρ : Env} {p : Place} {b : Base.At}
    (stable : MorePlace p)
    (nonbare : ∀ a t, st.place ρ p = .ok (a,t) → a.s = none)
    (h : st.place ρ {p with way := p.way ++ [.elem .last]} true = .ok (b,s)) :
    ∃ a t l k, st.place ρ p = .ok (a,t) ∧ t.read a = .ok (.list l k) ∧
      k < l.length ∧ b = {a with way := a.way ++ [.idx k],s := none} ∧ s = t := by
  rw [place_last_append stable] at h
  obtain ⟨⟨a,t⟩,hp,hl⟩ := Got.bind_ok h
  obtain ⟨l,k,hr,hb,he,hs⟩ := last_slot (nonbare a t hp) hl
  exact ⟨a,t,l,k,hp,hr,hb,he,hs⟩

#print axioms place_last_append
#print axioms last_slot
#print axioms put_last_address
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A pure sequence of field selectors reads neither a value nor the
oracle, and is independent even of object memory. -/
theorem at_parts_replay {st s end_ : St} {ρ : Env} {a b : Base.At} {w : List Step}
    {more : Bool} (parts : PartSteps w) (h : st.at_ ρ more a w = .ok (b,end_)) :
    s.at_ ρ more a w = .ok (b,s) ∧ end_ = st := by
  induction w generalizing a with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨n,rfl⟩ := parts x (List.mem_cons_self ..)
    exact ih (fun q hq => parts q (List.mem_cons_of_mem _ hq)) h

theorem place_parts_replay {st s end_ : St} {ρ : Env} {a : Base.At} {p : Place}
    (parts : PartSteps p.way) (h : st.place ρ p = .ok (a,end_)) :
    s.place ρ p = .ok (a,s) ∧ end_ = st := by
  obtain ⟨o,root,hpath⟩ := place_ok h
  obtain ⟨hs,he⟩ := at_parts_replay (s := s) parts hpath
  refine ⟨?_,he⟩
  rcases root with ho | ⟨x,ho,hx⟩
  · simp [St.place,ho,bind,Got.bind,hs]
  · simp [St.place,ho,Env.obj,hx,bind,Got.bind,hs]

/-- Exact replay of a compiler-generated pending place needs no Live
or numerical premise at all, only the strong static shape. -/
theorem more_place_replay {st s end_ : St} {ρ : Env} {a : Base.At} {p : Place}
    (more : MorePlace p) (same : s.objs = st.objs) (h : st.place ρ p = .ok (a,end_)) :
    s.place ρ p = .ok (a,s) ∧ end_ = st :=
  place_stable_replay ⟨more.no_random,fun x sure h => (more.no_index (.var x sure) h).elim⟩ same h

theorem exact_list_more_shape {st end_ : St} {ρ : Env} {a : Base.At} {p : Place}
    {l : List Val} {k : Nat} (more : MorePlace p)
    (place : st.place ρ p = .ok (a,end_)) (read : end_.read a = .ok (.list l k)) :
    ListPlaceExact ρ st p :=
  exact_list_of_read ⟨more.no_random,fun x sure h => (more.no_index (.var x sure) h).elim⟩ place read

#print axioms at_parts_replay
#print axioms place_parts_replay
#print axioms more_place_replay
#print axioms exact_list_more_shape
end Ku.Event.Revised
