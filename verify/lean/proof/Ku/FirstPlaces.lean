import Ku.FirstRight
import Ku.EventIntSite

/-! # Places and numbers of an accepted event are there

What a site asks of a place (`ReadType`, `FindReady`) and of a number (`NumTy`, `NumPlaces`, `Num.fine`, `Counts`), from checks that are
computed from the judge's facts and the types. Nothing here speaks of one event. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-! ## The checks -/
section
variable (c : Cx) (f : Fact) (b : List Nat)

def idxFit : Idx → Bool | .var x _ => (c.f.types.getD x .void).int | .last => false | _ => true
def wayFit (l : List Step) : Bool := l.all fun | .elem i => idxFit c i | _ => true
/-- It is one of the variables that have a value or a slot here, or a global one. -/
def rootFit : Root → Bool
  | .var x => (f.vs.getD x {}).has == .full || b.contains x
  | .glob n => decide (0 < n ∧ n ≤ c.D.globals.size)
def tyOf (p : Place) : Option (Ty × Bool) := wayTy c.D (rootTy c p.root,false) p.way
def placeFit (p : Place) : Bool := rootFit c f b p.root && wayFit c p.way && (tyOf c p).isSome

def numFit : NumE → Bool
  | .any | .lit _ => true
  | .at_ p => placeFit c f b p && (match tyOf c p with | some (t,false) => t.int || (match t with | .bool => true | _ => false) | _ => false)
  | .len p => placeFit c f b p && (match tyOf c p with | some (.slice ..,false) | some (.arr ..,false) | some (.list ..,false) => true | _ => false)
  | .bin _ x y => numFit x && numFit y
  | .cut lo hi x => decide (lo ≤ hi) && numFit x

def lenFit : Num.Key → Bool
  | .var _ => true
  | .len x => match c.f.types.getD x .void with | .slice .. => true | _ => false
/-- What is known of numbers says how many are in a slice, but not how many are in an array or a list that a variable has. -/
def lensFit (s : Num.State) : Bool := s.span.all (fun q => lenFit c q.1) && s.gap.all fun q => lenFit c q.1.1 && lenFit c q.1.2
end

section
variable {c : Cx} {f : Fact} {b : List Nat} {g : Call} {ρ : Env} {st : St}

theorem idx_fit {i : Idx} (h : idxFit c i = true) : okIdx c i := by
  cases i with
  | last => cases h
  | var x s => exact h
  | _ => trivial

theorem way_fit {l : List Step} (h : wayFit c l = true) : ∀ i, .elem i ∈ l → okIdx c i := fun i hi => by
  have := List.all_eq_true.mp h _ hi
  exact idx_fit this

theorem root_fit {r : Root} (ha : AtCore c g ρ st f) (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (h : rootFit c f b r = true) : Rooted g ρ r := by
  cases r with
  | var x =>
    simp only [rootFit,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with h | h
    · obtain ⟨o,_,ho,_⟩ := ha.cov.there x h; exact ⟨o,ho⟩
    · exact names x h
  | glob n =>
    simp only [rootFit,decide_eq_true_eq] at h
    exact ⟨h.1,Nat.lt_of_le_of_lt h.2 ha.typ.rooms⟩

theorem place_fit {p : Place} (ha : AtCore c g ρ st f) (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (h : placeFit c f b p = true) :
    ∃ t d, tyOf c p = some (t,d) ∧ ReadType c g ρ p t d := by
  simp only [placeFit,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨⟨t,d⟩,e⟩ := Option.isSome_iff_exists.mp h3
  exact ⟨t,d,e,root_fit ha names h1,by rw [ha.typ.D]; exact e,way_fit h2⟩

theorem find_ready {p : Place} (h : f.old = false) : FindReady c g ρ st f p := .before_reset h

theorem num_fit (ha : AtCore c g ρ st f) (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) :
    ∀ e, numFit c f b e = true → NumTy c g ρ e ∧ Num.fine e = true
  | .any,_ => ⟨trivial,rfl⟩
  | .lit _,_ => ⟨trivial,rfl⟩
  | .at_ p,h => by
    simp only [numFit,Bool.and_eq_true] at h
    obtain ⟨t,d,e,r,w,i⟩ := place_fit ha names h.1
    have h2 := h.2
    rw [e] at h2
    cases d with
    | true => cases h2
    | false =>
      refine ⟨⟨r,i,t,w,?_⟩,rfl⟩
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact .inl h2
      · cases t <;> first | exact .inr rfl | cases h2
  | .len p,h => by
    simp only [numFit,Bool.and_eq_true] at h
    obtain ⟨t,d,e,r,w,i⟩ := place_fit ha names h.1
    have h2 := h.2
    rw [e] at h2
    cases d with
    | true => cases t <;> cases h2
    | false =>
      refine ⟨⟨r,i,t,w,?_⟩,rfl⟩
      cases t <;> first
        | exact .inl ⟨_,_,rfl⟩
        | exact .inr ⟨_,_,.inl rfl⟩
        | exact .inr ⟨_,_,.inr rfl⟩
        | cases h2
  | .bin _ x y,h => by
    simp only [numFit,Bool.and_eq_true] at h
    have a := num_fit ha names x h.1
    have b := num_fit ha names y h.2
    exact ⟨⟨a.1,b.1⟩,by simp [Num.fine,a.2,b.2]⟩
  | .cut lo hi x,h => by
    simp only [numFit,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := num_fit ha names x h.2
    exact ⟨a.1,by simp [Num.fine,a.2,h.1]⟩

theorem num_ready_all (h : f.old = false) : ∀ e, NumPlaces (FindReady c g ρ st f) e
  | .any | .lit _ => trivial
  | .at_ _ | .len _ => find_ready h
  | .bin _ x y => ⟨num_ready_all h x,num_ready_all h y⟩
  | .cut _ _ x => num_ready_all h x

/-! ## How many there are -/

/-- `ν`, and for what is in an array or a list how many there are. -/
def fixLen (ρ : Env) (st : St) (ν : Num.Key → Int) : Num.Key → Int
  | .len x => match st.var ρ x with | .ok v => (match count v with | .ok k => (k : Int) | _ => ν (.len x)) | _ => ν (.len x)
  | k => ν k

theorem fix_counts (ν : Num.Key → Int) : Counts ρ st (fixLen ρ st ν) := by
  intro x v k hv hc; simp only [fixLen,hv,hc]

theorem fix_num {ν : Num.Key → Int} (h : numOf ρ st ν) : numOf ρ st (fixLen ρ st ν) := by
  refine ⟨h.1,fun x o w wr i n b s hv => ?_⟩
  simp only [fixLen,hv,count]; exact h.2 x o w wr i n b s hv

theorem fix_same (ha : AtCore c g ρ st f) (ν : Num.Key → Int) {k : Num.Key} (h : lenFit c k = true) : fixLen ρ st ν k = ν k := by
  cases k with
  | var x => rfl
  | len x =>
    simp only [lenFit] at h
    cases hv : st.var ρ x with
    | stop => simp only [fixLen,hv]
    | bad w => simp only [fixLen,hv]
    | ok v =>
      have hc : ∀ n, count v ≠ .ok n := by
        intro n hc
        obtain ⟨o,b,ho,hb,_,rfl⟩ := Ku.Cover.var_ok ρ st hv
        rcases ha.typ.typed.fits o b hb with e | fit
        · rw [e] at hc; cases hc
        · rw [(ha.typ.vars x o ho).1] at fit
          generalize c.f.types.getD x .void = t at fit h
          generalize b.val = u at fit hc
          cases fit <;> first | (cases hc; done) | cases h
      simp only [fixLen,hv]

theorem counts_of (ha : AtCore c g ρ st f) (h : lensFit c f.nums = true) : ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν ∧ Counts ρ st ν := by
  obtain ⟨ν,h1,h2⟩ := ha.cov.nums
  simp only [lensFit,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨_,fix_num h1,⟨fun q hq => ?_,fun q hq => ?_⟩,fix_counts ν⟩
  · rw [fix_same ha ν (h.1 q hq)]; exact h2.1 q hq
  · rw [fix_same ha ν (h.2 q hq).1,fix_same ha ν (h.2 q hq).2]; exact h2.2 q hq

end
end Ku.First
