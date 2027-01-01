import Ku.EventBranches
import Ku.EventTagEdges
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def flagPass (ρ : Env) (st : St) (p : Nat × Bool) : Bool :=
  match st.var ρ p.1 with
  | .ok (.int m) => (m != 0) == p.2
  | .ok .none | .bad _ | .stop => false
  | _ => p.2

def mustFlags (f : Fact) (l : List (Nat × Bool)) := l.map fun (x,yes) =>
  if yes then f.flags.lookup x else none

def neverFlags (f : Fact) (l : List (Nat × Bool)) : Bool :=
  (mustFlags f l).any (· == some none) ||
  l.any fun (x,_) => (f.vs.getD x {}).has == .none

def haveFlags (f : Fact) (l : List (Nat × Bool)) : List Nat :=
  l.map (·.1) ++ ((mustFlags f l).filterMap fun | some (some l) => some l | _ => none).flatten

def promote (vs : Array VF) (x : Nat) : Array VF := vs.modify x fun v =>
  if v.has == .maybe then {v with has := .full} else v

def flagFact (f : Fact) (l : List (Nat × Bool)) : Fact :=
  {f with vs := (haveFlags f l).foldl promote f.vs}

theorem flag_pass_full {ρ : Env} {st : St} {x : Nat} {b : Bool}
    (h : flagPass ρ st (x,b) = true) :
    ∃ v, st.var ρ x = .ok v ∧ v ≠ .none := by
  unfold flagPass at h
  cases he : st.var ρ x with
  | bad _ => simp [he] at h
  | stop => simp [he] at h
  | ok v => cases v <;> simp_all

theorem var_not_none {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat}
    (h : Cov g ρ st f) (hv : ∃ v, st.var ρ x = .ok v ∧ v ≠ .none) :
    (f.vs.getD x {}).has ≠ .none := by
  obtain ⟨v,hv,hne⟩ := hv
  obtain ⟨o,b,ho,hb,hl,rfl⟩ := var_ok ρ st hv
  exact fun h' => hne ((h.vars x o b ho hb hl).empty h')

/-- I: a true tested flag named in flags has a concrete nonzero integer.
Only this typing/settled condition is needed, not any branch Cov. -/
def FlagTyped (ρ : Env) (st : St) (f : Fact) (l : List (Nat × Bool)) : Prop :=
  ∀ x m, (x,true) ∈ l → f.flags.lookup x = some m →
    flagPass ρ st (x,true) = true → ∃ n, st.var ρ x = .ok (.int n) ∧ n ≠ 0

theorem must_lookup {f : Fact} {l : List (Nat × Bool)} {m : Option (List Nat)}
    (h : some m ∈ mustFlags f l) : ∃ x, (x,true) ∈ l ∧ f.flags.lookup x = some m := by
  obtain ⟨⟨x,y⟩,hx,he⟩ := List.mem_map.mp h
  cases y <;> simp_all
  exact ⟨x,hx,he⟩

theorem flags_never_false {g : Call} {ρ : Env} {st : St} {f : Fact} {l : List (Nat × Bool)}
    (h : Cov g ρ st f) (pass : l.all (flagPass ρ st) = true)
    (typed : FlagTyped ρ st f l) : neverFlags f l = false := by
  unfold neverFlags
  simp only [Bool.or_eq_false_iff]
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h'
    obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h'
    have he' : m = some none := by simpa using he
    subst m
    obtain ⟨x,hx,hm⟩ := must_lookup hm
    obtain ⟨n,hn,hnz⟩ := typed x none hx hm (List.all_eq_true.mp pass _ hx)
    rcases h.flags x none (Num.lookup_mem hm) (.int n) hn with h0 | h0
    · cases h0
    · cases h0; exact hnz rfl
  · apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨⟨x,b⟩,hx,hh⟩ := List.any_eq_true.mp he
    exact var_not_none h (flag_pass_full (List.all_eq_true.mp pass _ hx)) (by simpa using hh)

theorem flags_have_full {g : Call} {ρ : Env} {st : St} {f : Fact} {l : List (Nat × Bool)}
    (h : Cov g ρ st f) (pass : l.all (flagPass ρ st) = true)
    (typed : FlagTyped ρ st f l) :
    ∀ y ∈ haveFlags f l, ∃ v, st.var ρ y = .ok v ∧ v ≠ .none := by
  intro y hy
  rcases List.mem_append.mp hy with h1 | h1
  · obtain ⟨⟨x,b⟩,hx,he⟩ := List.mem_map.mp h1
    subst y
    exact flag_pass_full (List.all_eq_true.mp pass _ hx)
  · obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp h1
    obtain ⟨m,hm,he⟩ := List.mem_filterMap.mp hys
    cases m with
    | none => cases he
    | some m =>
      cases m with
      | none => cases he
      | some ys' =>
        cases he
        obtain ⟨x,hx,hm⟩ := must_lookup hm
        obtain ⟨n,hn,hnz⟩ := typed x (some ys) hx hm (List.all_eq_true.mp pass _ hx)
        exact h.flags x (some ys) (Num.lookup_mem hm) n hn hnz y hy

theorem getD_promote {vs : Array VF} (x y : Nat) :
    (promote vs x).getD y {} =
      if x = y ∧ y < vs.size ∧ (vs.getD y {}).has = .maybe then
        {vs.getD y {} with has := .full} else vs.getD y {} := by
  unfold promote
  simp only [Array.getD,Array.size_modify]
  split
  · rename_i h
    have hm := Array.getElem_modify (xs := vs) (j := x) (i := y)
      (f := fun v : VF => if v.has == .maybe then {v with has := .full} else v) (by simpa using h)
    by_cases he : x = y <;> simp [he,h] at hm ⊢ <;> exact hm
  · rename_i h
    simp [h]

theorem promote_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (x : Nat) (full : ∃ v, st.var ρ x = .ok v ∧ v ≠ .none) :
    At c g ρ st {f with vs := promote f.vs x} := by
  obtain ⟨v,hv,ne⟩ := full
  obtain ⟨o,b,ho,hb,hl,rfl⟩ := var_ok ρ st hv
  refine ⟨?_,h.typ,h.tab⟩
  refine {h.cov with size := ?_, there := ?_, vars := ?_}
  · simpa [promote] using h.cov.size
  · intro y hy
    simp only [getD_promote] at hy
    split at hy
    · rename_i H
      have eq : x = y := H.1
      subst y
      exact ⟨o,b,ho,hb,hl⟩
    · exact h.cov.there y hy
  · intro y o' b' hy hb' hl'
    simp only [getD_promote]
    split
    · rename_i H
      obtain ⟨rfl,_,hm⟩ := H
      rw [ho] at hy; cases hy
      rw [hb] at hb'; cases hb'
      have h0 := h.cov.vars x o b ho hb hl
      refine ⟨?_,fun _ => ne,(fun _ => h0.loans (fun w e => by rw [hm] at e; cases e)),(fun k hk => ⟨(h0.codes k hk).1,fun _ => (h0.codes k hk).2 (fun w e => by rw [hm] at e; cases e)⟩),fun _ => h0.good (.inr hm)⟩
      intro hh
      cases hh
    · exact h.cov.vars y o' b' hy hb' hl'

theorem promote_all {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (l : List Nat)
    (full : ∀ y ∈ l, ∃ v, st.var ρ y = .ok v ∧ v ≠ .none) :
    At c g ρ st {f with vs := l.foldl promote f.vs} := by
  induction l generalizing f with
  | nil => exact h
  | cons x xs ih =>
    exact ih (promote_at h x (full x (by simp))) (fun y hy => full y (by simp [hy]))

theorem flag_fact_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {l : List (Nat × Bool)}
    (h : At c g ρ st f) (hpass : l.all (flagPass ρ st) = true)
    (typed : FlagTyped ρ st f l) : At c g ρ st (flagFact f l) :=
  promote_all h (haveFlags f l) (flags_have_full h.cov hpass typed)

#print axioms flags_never_false
#print axioms flags_have_full
#print axioms promote_at
#print axioms flag_fact_at
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def whenFact (c : Cx) (f : Fact) (l : List (Nat × Bool)) (n : NumE) (j : Nat) : Option Fact :=
  if j > 0 then
    if l.isEmpty && c.nums then (Num.learn f.nums n false).map fun s => { f with nums := s }
    else some f
  else if neverFlags f l then none
  else (if c.nums then Num.learn f.nums n true else some f.nums).bind fun s =>
    some {flagFact f l with nums := s}

set_option maxHeartbeats 2000000 in
theorem goes_when {c : Cx} {i : Nat} {w : W} {l : List (Nat × Bool)} {all : Bool} {n : NumE}
    (hb : (c.f.evs.getD i default).by_ = .when l all n)
    (he : (judgeAfter c i w).ends = false) :
    (goes c i w).2 = ((c.f.evs.getD i default).to.mapIdx fun j t => (j,t)).filterMap
      (fun (j,t) => (whenFact c (judgeAfter c i w).f l n j).map (t,·)) := by
  unfold goes
  dsimp only
  have h0 : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2).ends = false := he
  simp only [h0,Bool.false_eq_true,ite_false,hb]
  simp only [judgeAfter]
  generalize hW : (((does (c.f.evs.getD i default) (c.f.gone.map (·.getD i []))).run c).run
    {w with gone := [], ends := false, now := i} |>.2) = v
  cases (c.f.evs.getD i default).what
  all_goals
    congr 1
    funext a
    obtain ⟨j,t⟩ := a
    unfold whenFact neverFlags mustFlags flagFact haveFlags promote
    split
    · split
      · cases Num.learn _ _ _ <;> rfl
      · rfl
    · split
      · rfl
      · split <;> try rfl
        cases Num.learn _ _ _ <;> rfl

theorem pick_zero_pass {e : Ev} {ρ : Env} {st s : St} {l : List (Nat × Bool)} {all : Bool} {n : NumE}
    (hb : e.by_ = .when l all n) (hp : pick e ρ st = .ok (0,s)) :
    l.all (flagPass ρ st) = true := by
  by_cases hn : l.all (flagPass ρ st) = true
  · exact hn
  · exfalso
    simp only [pick,hb] at hp
    have eq : (l.all fun x => match st.var ρ x.1 with
      | .ok (.int m) => (m != 0) == x.2
      | .ok .none | .bad _ | .stop => false
      | _ => x.2) ≠ true := hn
    split at hp
    · contradiction
    · cases hp

/-- I needs numerical evidence only if the actual chosen edge learns
something. This is much smaller than assuming the outgoing Cov. -/
def PickNumber (c : Cx) (ρ : Env) (e : Ev) (f : Fact)
    (l : List (Nat × Bool)) (n : NumE) : Prop :=
  ∀ g st j s, At c g ρ st f → pick e ρ st = .ok (j,s) →
    c.nums = true → (j = 0 ∨ l = []) →
    ∃ ν v, numOf ρ st ν ∧ Num.Holds f.nums ν ∧ Num.Ev ν n v ∧
      decide (v ≠ 0) = (j == 0)

theorem pick_number_any {c : Cx} {ρ : Env} {e : Ev} {f : Fact} {l : List (Nat × Bool)} :
    PickNumber c ρ e f l .any := by
  intro g st j s h _ _ _
  obtain ⟨ν,hν,hh⟩ := h.cov.nums
  refine ⟨ν,if j = 0 then 1 else 0,hν,hh,trivial,?_⟩
  by_cases h : j = 0 <;> simp [h]

theorem at_nums {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {sn : Num.State}
    (h : At c g ρ st f) (hn : ∃ ν, numOf ρ st ν ∧ Num.Holds sn ν) :
    At c g ρ st {f with nums := sn} :=
  ⟨{h.cov with nums := hn},h.typ,h.tab⟩

theorem selected_when {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev} {l : List (Nat × Bool)}
    {all : Bool} {n : NumE}
    (hb : e.by_ = .when l all n)
    (hj : (c.f.evs.getD i default).by_ = .when l all n)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (fine : Num.fine n = true)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (typed : ∀ g st, At c g ρ st (judgeAfter c i w).f → Settled g ρ st →
      FlagTyped ρ st (judgeAfter c i w).f l)
    (numbers : PickNumber c ρ e (judgeAfter c i w).f l n) :
    SelectedRule c i w ρ e := by
  intro g st j s t h settled hp hm
  have hs := pick_safe h guard
  rw [hp] at hs
  have hfact : ∃ f, whenFact c (judgeAfter c i w).f l n j = some f ∧ At c g ρ st f := by
    unfold whenFact
    by_cases hj0 : j = 0
    · subst j
      have hp0 := pick_zero_pass hb hp
      have hn := flags_never_false h.cov hp0 (typed g st h settled)
      have hprom := flag_fact_at h hp0 (typed g st h settled)
      simp only [Nat.lt_irrefl,ite_false,hn,Bool.false_eq_true]
      cases hc : c.nums with
      | false =>
        refine ⟨_,rfl,?_⟩
        exact at_nums hprom h.cov.nums
      | true =>
        obtain ⟨ν,v,hν,hh,hv,hyes⟩ := numbers g st 0 s h hp hc (.inl rfl)
        have hyes' : decide (v ≠ 0) = true := hyes
        obtain ⟨sn,hn,hsn⟩ := Num.learn_right n _ true v hh fine hv hyes'
        simp only [ite_true,hn]
        exact ⟨_,rfl,at_nums hprom ⟨ν,hν,hsn⟩⟩
    · have hj' : j > 0 := by omega
      rw [ite_eq_left hj']
      by_cases hn : (l.isEmpty && c.nums) = true
      · rw [ite_eq_left hn]
        simp only [Bool.and_eq_true,List.isEmpty_iff] at hn
        obtain ⟨ν,v,hν,hh,hv,hyes⟩ := numbers g st j s h hp hn.2 (.inr hn.1)
        have hyes' : decide (v ≠ 0) = false := hyes.trans (by simp [hj0])
        obtain ⟨sn,hn,hsn⟩ := Num.learn_right n _ false v hh fine hv hyes'
        rw [hn]
        exact ⟨_,rfl,at_nums h ⟨ν,hν,hsn⟩⟩
      · rw [ite_eq_right hn]
        exact ⟨_,rfl,h⟩
  obtain ⟨f,hf,ha⟩ := hfact
  refine ⟨f,?_,ha.same hs⟩
  rw [goes_when hj he,ht]
  apply List.mem_filterMap.mpr
  have lt := (List.getElem?_eq_some_iff.mp hm).1
  refine ⟨(j,t),List.mem_mapIdx.mpr ⟨j,lt,?_⟩,?_⟩
  · exact congrArg (fun t => (j,t)) (List.getElem?_eq_some_iff.mp hm).2
  · simp [hf]

#print axioms goes_when
#print axioms pick_zero_pass
#print axioms pick_number_any
#print axioms selected_when
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem flag_typed_of {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {l : List (Nat × Bool)} (h : At c g ρ st f) (settled : Settled g ρ st)
    (types : ∀ x m, (x,true) ∈ l → f.flags.lookup x = some m →
      (c.f.types.getD x .void).int = true ∨ c.f.types.getD x .void = .bool) :
    FlagTyped ρ st f l := by
  intro x m hx hm hp
  obtain ⟨v,hv,hne⟩ := flag_pass_full hp
  obtain ⟨o,b,ho,he,hl,hvv⟩ := var_ok ρ st hv
  have fit := (h.typ.typed.fits o b he).resolve_left (fun hn => hne (hvv.trans hn))
  rw [(h.typ.vars x o ho).1,← hvv] at fit
  have shape : v = .junk ∨ ∃ n, v = .int n := by
    rcases types x m hx hm with hn | hn
    · exact int_fits fit hn
    · rw [hn] at fit
      cases fit <;> simp_all
      exact .inr ⟨_,hvv.symm⟩
  rcases shape with rfl | ⟨n,rfl⟩
  · exact (settled x o ho (by rw [(h.typ.vars x o ho).1]; exact types x m hx hm) hv).elim
  · unfold flagPass at hp
    simp only [hv] at hp
    refine ⟨n,hv,?_⟩
    simpa using hp


/-- For the actual selected edge, the flag shape follows from its
static numeric/bool type and the Settled supplied by Live. -/
theorem selected_when_of_types {c : Cx} {i : Nat} {w : W} {ρ : Env} {e : Ev}
    {l : List (Nat × Bool)} {all : Bool} {n : NumE}
    (hb : e.by_ = .when l all n)
    (hj : (c.f.evs.getD i default).by_ = .when l all n)
    (ht : (c.f.evs.getD i default).to = e.to)
    (he : (judgeAfter c i w).ends = false)
    (fine : Num.fine n = true)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (types : ∀ x m, (x,true) ∈ l → (judgeAfter c i w).f.flags.lookup x = some m →
      (c.f.types.getD x .void).int = true ∨ c.f.types.getD x .void = .bool)
    (numbers : PickNumber c ρ e (judgeAfter c i w).f l n) :
    SelectedRule c i w ρ e :=
  selected_when hb hj ht he fine guard (fun _ _ h settled => flag_typed_of h settled types) numbers

#print axioms selected_when_of_types

/-- Actual evaluation when a numerical guard is used, even in the
presence of flags. If the false edge was selected by a failed flag, the
judge does not learn the numerical expression. -/
theorem pick_number_eval {c : Cx} {ρ : Env} {e : Ev} {f : Fact}
    {l : List (Nat × Bool)} {n : NumE}
    (hb : e.by_ = .when l false n) (notAny : n ≠ .any)
    (guard : GuardRule c ρ e f)
    (counts : ∀ g st ν, At c g ρ st f → numOf ρ st ν → Num.Holds f.nums ν → Counts ρ st ν) :
    PickNumber c ρ e f l n := by
  intro g st j s h hp _ learning
  have pass : l.all (flagPass ρ st) = true := by
    rcases learning with rfl | rfl
    · exact pick_zero_pass hb hp
    · rfl
  rcases guard g st h l false n hb with he | ⟨v,s',hs,he,hev⟩
  · simp only [pick,hb] at hp
    split at hp
    · simp only [Bool.false_eq_true,ite_false] at hp
      cases n <;> simp_all [bind,Got.bind]
    · rename_i hh
      exact (hh pass).elim
  · have hp' : pick e ρ st = .ok ((if v = 0 then 1 else 0),s') := by
      simp only [pick,hb]
      split
      · simp only [Bool.false_eq_true,ite_false]
        cases n <;> simp_all [bind,Got.bind]
      · rename_i hh
        exact (hh pass).elim
    rw [hp'] at hp
    cases hp
    obtain ⟨ν,hν,hh⟩ := h.cov.nums
    refine ⟨ν,v,hν,hh,hev ν hν (counts g st ν h hν hh),?_⟩
    by_cases h : v = 0 <;> simp [h]
#print axioms flag_typed_of
#print axioms pick_number_eval
end Ku.Event.Revised
