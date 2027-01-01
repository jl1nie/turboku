import Ku.FirstPlaces
import Ku.FTagMore

/-! # Where an accepted event goes on

`guard` and `selected` of every site, for an event that goes on somewhere, and for one that goes by a number. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (p : Loaded) (C : Cert)

/-- What the judge knows before the event, as `does` sees it. -/
def start (k i : Nat) : W := reset (at_ C k i) i

/-- The way on is one that the judge goes on with: it knows of no reason to stop there, and a number that it is chosen by can be had. -/
def wayOk (k i : Nat) : Bool :=
  let e := mev p C k i
  let w := after p C k i
  (e.to.isEmpty && isAny e.by_) || (!w.ends && match e.by_ with
    | .any => true
    | .when [] false .any => true
    | .when [] false n => !w.f.old && numFit (cx p C k) w.f [] n && lensFit (cx p C k) w.f.nums && decide (Ok (cx p C k) (num n (cx p C k) {f := w.f}).2)
    | _ => false)
end

section
variable {p : Loaded} {C : Cert}

theorem out_of {c : Cx} {f : Fact} {n : NumE} (old : f.old = false) (fit : numFit c f [] n = true) (ok : Ok c (num n c {f}).2)
    {g : Call} {ρ : Env} {s : St} (ha : AtCore c g ρ s f) (settled : Settled g ρ s) : Ku.Cover.Out ρ s n :=
  have h := num_fit (b := []) ha (fun _ h => by cases h) n fit
  (num_ready (w := {f}) ha.tab ha.typ settled h.1 (num_ready_all old n) ha.cov ok).2

theorem way_guard {k i : Nat} (h : wayOk p C k i = true) (ρ : Env) :
    CoreGuardRule (cx p C k) ρ (mev p C k i) (after p C k i).f := by
  intro g s ha settled l all n hb
  simp only [wayOk,hb,isAny,Bool.and_false,Bool.false_or,Bool.and_eq_true] at h
  have h2 := h.2
  cases l with
  | cons => cases h2
  | nil =>
    cases all with
    | true => cases h2
    | false =>
      by_cases known : n = .any
      · subst known; exact .inr ⟨_,_,same_any,rfl,fun _ _ _ => trivial⟩
      · have h2 : (!(after p C k i).f.old && numFit (cx p C k) (after p C k i).f [] n && lensFit (cx p C k) (after p C k i).f.nums &&
            decide (Ok (cx p C k) (num n (cx p C k) {f := (after p C k i).f}).2)) = true := by cases n <;> first | exact h2 | exact absurd rfl known
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h2
        exact out_of h2.1.1.1 h2.1.1.2 h2.2 ha settled

theorem way_selected {k i : Nat} (h : wayOk p C k i = true) (ρ : Env) :
    CoreSelectedRule (cx p C k) i (at_ C k i) ρ (mev p C k i) := by
  intro g st j s t ha settled hp ht
  have to : (mev p C k i).to ≠ [] := by intro e; rw [e] at ht; cases ht
  have guard := way_guard h ρ g st ha settled
  simp only [wayOk,Bool.or_eq_true,List.isEmpty_iff,to,false_and,false_or,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨ends,h2⟩ := h
  have same : (((cx p C k).f.evs.getD i default)).by_ = (mev p C k i).by_ := rfl
  have tos : (((cx p C k).f.evs.getD i default)).to = (mev p C k i).to := rfl
  cases hb : (mev p C k i).by_ with
  | any => exact selected_any_core hb (same.trans hb) rfl ends g st j s t ha settled hp ht
  | tag => rw [hb] at h2; cases h2
  | «when» l all n =>
    rw [hb] at h2
    cases l with
    | cons => cases h2
    | nil =>
      cases all with
      | true => cases h2
      | false =>
        have lt := (List.getElem?_eq_some_iff.mp ht).1
        by_cases known : n = .any
        · subst known
          simp only [Ku.Event.Revised.pick,hb,List.all_nil,Bool.false_eq_true,ite_true,ite_false,Got.ok.injEq,Prod.mk.injEq] at hp
          obtain ⟨_,rfl⟩ := hp
          refine ⟨_,?_,same_coin.cov ha.cov⟩
          rw [goes_when_empty (same.trans hb) ends rfl,tos]
          exact List.mem_filterMap.mpr ⟨(j,t),List.mem_mapIdx.mpr ⟨_,lt,by simp [← (List.getElem?_eq_some_iff.mp ht).2]⟩,rfl⟩
        have h2 : (!(after p C k i).f.old && numFit (cx p C k) (after p C k i).f [] n && lensFit (cx p C k) (after p C k i).f.nums &&
            decide (Ok (cx p C k) (num n (cx p C k) {f := (after p C k i).f}).2)) = true := by cases n <;> first | exact h2 | exact absurd rfl known
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h2
        obtain ⟨⟨⟨old,fit⟩,lens⟩,ok⟩ := h2
        rcases guard _ _ _ hb with e1 | ⟨v,s',same',e1,hn⟩
        · have : Ku.Event.Revised.pick (mev p C k i) ρ st = .stop := by
            cases n <;> simp_all [Ku.Event.Revised.pick,bind,Got.bind]
          rw [this] at hp; cases hp
        · rw [pick_when_eval hb known e1] at hp
          cases hp
          obtain ⟨ν,hν,hh,hc⟩ := counts_of ha lens
          have hyes : decide (v ≠ 0) = ((if v = 0 then 1 else 0 : Nat) == 0) := by by_cases h : v = 0 <;> simp [h]
          have fine := (num_fit (b := []) ha (fun _ h => by cases h) n fit).2
          obtain ⟨sn,hsn,hnew⟩ := Num.learn_right n _ _ v hh fine (hn ν hν hc) hyes
          refine ⟨{(judgeAfter (cx p C k) i (at_ C k i)).f with nums := sn},?_,same'.cov {ha.cov with nums := ⟨ν,hν,hnew⟩}⟩
          rw [goes_when_empty (same.trans hb) ends rfl,tos]
          apply List.mem_filterMap.mpr
          refine ⟨((if v = 0 then 1 else 0),t),List.mem_mapIdx.mpr ⟨_,lt,?_⟩,?_⟩
          · simp [← (List.getElem?_eq_some_iff.mp ht).2]
          · simp [hsn]

end
end Ku.First
