import Ku.FirstOpen
import Ku.FirstDefSites

/-! # What is in a variable gets names, in an accepted program: one name after the other, where no part is taken out -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- What is known of numbers when `x` has its part. -/
def openNums (c : Cx) (was : Num.State) (x : Nat) (q : Part) (now : Num.State) : Bool :=
  numsEither c was (fun _ => none) x .same [] now || match q with | .num (.cut lo hi _) => decide (lo ≤ hi) && carriesKey (.var x) lo hi was now | _ => false

theorem open_nums {c : Cx} {was now : Num.State} {x : Nat} {q : Part} {g g' : Call} {ρ ρ' : Env} {s s' : St} {v : Val} {ν : Num.Key → Int} {T : Objs} {S : World}
    (check : openNums c was x q now = true) (set : ValSet g g' ρ ρ' s s' x v) (old : numOf ρ s ν) (holds : Num.Holds was ν) (ready : ScalarReady (handTy c x) v)
    (fit : Fits S false T v (handTy c x)) (cut : ∀ lo hi e, q = .num (.cut lo hi e) → lo ≤ hi → ∃ n, v = .int n ∧ lo ≤ n ∧ n ≤ hi) : ∃ ν', numOf ρ' s' ν' ∧ Num.Holds now ν' := by
  simp only [openNums,Bool.or_eq_true] at check
  rcases check with h | h
  · have key : ∀ was, Num.Holds was ν → numsFit c was (fun _ => none) x .same [] now = true → ∃ ν', numOf ρ' s' ν' ∧ Num.Holds now ν' := fun was holds h => by
      refine nums_set set old holds ready fit (fun K z _ => ⟨fun q h => ?_,fun e h => by cases h⟩) h
      unfold reach at h; split at h <;> cases h
    rcases (Bool.or_eq_true _ _).mp h with e | e
    · exact key _ holds e
    · exact key _ (lose_right holds) e
  · split at h
    · rename_i lo hi e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨n,rfl,h1,h2⟩ := cut lo hi e rfl h.1
      exact ⟨_,set.counted (.inl ⟨rfl,rfl⟩) old,carries_key holds ⟨h1,h2⟩ h.2⟩
    · cases h

theorem cut_between {lo hi n : Int} (h : lo ≤ hi) : lo ≤ lo + (n - lo) % (hi - lo + 1) ∧ lo + (n - lo) % (hi - lo + 1) ≤ hi := by
  have h1 := Int.emod_nonneg (n - lo) (b := hi - lo + 1) (by omega)
  have h2 := Int.emod_lt_of_pos (n - lo) (b := hi - lo + 1) (by omega)
  omega

section
variable (S : World) (c : Cx) (k : Nat) (m : Fun) (e : Ev) (d : List Nat) (y : Nat) (r : Found) (holds marks : List Nat)

/-- What is asked of a name that gets its part when it has it, in the judge's `w`. -/
def boundConds (x : Nat) (q : Part) (v : VF) (w w' : W) : List (String × Bool) :=
  let t := handTy c x
  [("itself", x != y), ("slot", (writesSlot e.what).contains x && assignSiteCheck c.f m e d w.f && arenaNamesCheck w.f), ("arena", !arenaTy c.D t), ("mark", !marky c.D t), ("loans", blandLoans v),
   ("marks", marksFit (some x) w.f w'.f), ("numbers", openNums c w.f.nums x q w'.f.nums)]

def nameConds (x : Nat) (q : Part) (w : W) : List (String × Bool) :=
  let get := openGetW c r marks x q w
  let next := openNextW c r holds marks x q w
  [("part", openPart S c k w y q (handTy c x)), ("complaint", decide (Ok c (part q true c w).2) && decide (Ok c next))] ++ boundConds c m e d y x q (part q true c w).1.v get next

def namesFit : List (Nat × Part) → W → Bool
  | [],_ => true
  | (x,q)::l,w => (nameConds S c k m e d y r holds marks x q w).all (·.2) && namesFit l (openNextW c r holds marks x q w)

/-- For whoever looks for the reason. -/
def namesWhy : List (Nat × Part) → W → List String
  | [],_ => []
  | (x,q)::l,w => ((nameConds S c k m e d y r holds marks x q w).filter (!·.2)).map (·.1) ++ namesWhy l (openNextW c r holds marks x q w)
end

section
variable {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {w : W} {y o : Nat} {m : Fun} {e : Ev} {r : Found} {holds marks : List Nat}

/-- What a name has got is as the judge says of marks and numbers. -/
theorem bound_after {x : Nat} {q : Part} {v : Val} {A : VF} {w : W} {G : Judge.Got} (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (near : NearOk c g ρ) (b : Bland st v)
    (ready : ScalarReady (handTy c x) v) (fit : Fits g.S false g.T v (handTy c x)) (cut : ∀ lo hi e, q = .num (.cut lo hi e) → lo ≤ hi → ∃ n, v = .int n ∧ lo ≤ n ∧ n ≤ hi)
    (f : (boundConds c m e d y x q A w (gets x G c w).2).all (·.2) = true) : AssignAfterContracts c g k ρ st w x v G := by
  simp only [boundConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at f
  obtain ⟨_,_,arena,_,_,marks,nums⟩ := f
  obtain ⟨ν,h1,h2⟩ := ha.cov.nums
  refine ⟨near.entry,.inl arena,fun ho => ?_,fun s' hs => ?_⟩
  · have set := val_new (k := k) (x := x) live b
    exact ⟨marks_val set ha.cov marks,open_nums nums set h1 h2 ready fit cut⟩
  · obtain ⟨o,ho⟩ : ∃ o, ρ.lookup x = some o := by
      cases ho : ρ.lookup x with
      | some o => exact ⟨o,rfl⟩
      | none => simp only [Base.set,ho] at hs; cases hs
    have set := val_old live b (by rw [ha.typ.D,(ha.typ.vars x o ho).1]; exact arena) ho hs
    exact ⟨marks_val set ha.cov marks,open_nums nums set h1 h2 ready fit cut⟩

theorem var_asks (live : Live S g k ρ st d) (ho : ρ.lookup y = some o) : AskT g.S g.T k (some (⟨.var y,[]⟩,{o})) := by
  intro p' a' eq q hq
  cases eq
  exact place_adr live.fine.mem live.fine.env live.fine.glob hq (st' := st) (more := false) (by simp [St.place,Env.obj,ho,St.at_,bind,Got.bind])

theorem names_rules {L : List Nat} {ρ0 : Env} (world : ∀ x, S.ty k x = handTy c x) (near : ∀ ρ', (∀ z, z ∉ L → ρ'.lookup z = ρ0.lookup z) → ∀ g', Grown g g' → NearOk c g' ρ')
    {l : List (Nat × Part)} (sub : ∀ x ∈ l, x.1 ∈ L) (cur : ∀ z, z ∉ L → ρ.lookup z = ρ0.lookup z) (fit : namesFit S c k m e d y r holds marks l w = true) (ho : ρ.lookup y = some o)
    (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) : OpenNamesRules S c g k d m e ⟨.var y,[]⟩ {o} r holds marks l w ρ st := by
  induction l generalizing w ρ st with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨x,q⟩ := z
    simp only [namesFit,Bool.and_eq_true,nameConds,List.all_append] at fit
    obtain ⟨⟨f1,f2⟩,rest⟩ := fit
    have f2' := f2
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,boundConds,Bool.not_eq_true',bne_iff_ne,ne_eq,List.contains_iff_mem] at f1 f2'
    obtain ⟨part_,okP,okN⟩ := f1
    obtain ⟨ne,⟨⟨slot,site⟩,names⟩,_,mark,loans,_,_⟩ := f2'
    refine ⟨slot,okP,okN,⟨site,names⟩,fun g' gr ha live => ⟨by rw [live.world]; exact world x,open_part part_ ho asked,fun v s hm ha' live' => ?_⟩,fun v s s' ρ' hm hs => ?_⟩
    · have run := open_part part_ ho asked ha live (var_asks live ho) okP
      rw [hm] at run
      obtain ⟨_,_,said,fits,ready,full⟩ := run
      have near' := near ρ cur g' gr
      have ha2 : AtCore c g' ρ s (openGetW c r marks x q w).f := openMarksW_core ha'
      refine bound_after (q := q) ha2 live' near' (bland_of ha'.typ near' fits said full mark loans) ready fits ?_ f2
      rintro lo hi e rfl le
      unfold openPart at part_
      split at part_ <;> first | (cases part_; done) | (rename_i eq; cases eq; done) | skip
      rename_i eq; cases eq
      unfold Part.make at hm
      obtain ⟨⟨a,s1⟩,_,hm⟩ := Got.bind_ok hm
      obtain ⟨u,_,hm⟩ := Got.bind_ok hm
      obtain ⟨⟨n,s2⟩,_,hm⟩ := Got.bind_ok hm
      cases hm
      exact ⟨_,rfl,cut_between le⟩
    · have same := same_make part_ hm
      refine ih (fun z hz => sub z (List.mem_cons_of_mem _ hz)) (fun z hz => ?_) rest ?_ fun a h => asked a ?_
      · rw [set_lookup hs (fun e => hz (by rw [e]; exact sub (x,q) (by simp)))]; exact cur z hz
      · rw [set_lookup hs (fun e => ne e.symm)]; exact ho
      · rw [← same.asked,← set_asked_same hs]; exact h
end
end Ku.First
