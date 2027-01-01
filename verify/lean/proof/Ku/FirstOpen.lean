import Ku.FirstDef
import Ku.FOpenMore
import Ku.EventFactEq

/-! # What is in a variable gets names, in an accepted program: the parts

`openPart` is what is computed for one part; each of them lies one step below the variable `y` that is looked into. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

def single : Option (Place × List Nat × List Loc) → Place → Nat → Bool
  | some (q,[i],_),p,j => q == p && i == j
  | _,_,_ => false

/-- The step is one into a field. In an enum it is asked for that its variant is known. -/
def fieldStep (w : W) (y : Nat) : Step → Bool
  | .part _ => true
  | .in_ i _ none => single w.f.asked ⟨.var y,[]⟩ i
  | _ => false

def bareTy : Option (Ty × Bool) → Option Ty | some (u,false) => some u | _ => none

/-- The type of a part that lies one step below `y`. -/
def below (c : Cx) (w : W) (y : Nat) : Place → Option Ty
  | ⟨.var z,[s]⟩ => if z = y ∧ (w.f.vs.getD y {}).has = .full ∧ fieldStep w y s = true then bareTy (stepTy c.D (handTy c y,false) s) else none
  | _ => none

def scalarTy (t : Ty) : Bool := t.int || isBool t

theorem scalarTy_or {t : Ty} : scalarTy t = true ↔ (t.int = true ∨ t = .bool) := by cases t <;> simp [scalarTy,isBool,Ty.int]

/-- A part that is taken out or copied. -/
def openTake (c : Cx) (w : W) (y : Nat) (r : Place) (mv : Bool) (t : Ty) : Bool :=
  let w' := (Ku.Judge.there r true c w).2
  (match below c w y r with | some u => same u t | none => false) && (mv || !c.D.own t) && !fns c.D t && decide (Ok c w') && !w'.f.old && !scalarTy t

def openNum (c : Cx) (w : W) (y : Nat) (r : Place) (t : Ty) : Bool := (match below c w y r with | some u => u.int | none => false) && scalarTy t

def openPart (S : World) (c : Cx) (k : Nat) (w : W) (y : Nat) (q : Part) (t : Ty) : Bool := match q with
  | .num (.cut _ _ (.at_ r)) => openNum c w y r t
  | .take r false => openTake c w y r false t
  | .lend r wr as => (match below c w y r with | some u => (match as with | .one => true | .all | .cut => (match u with | .arr .. | .list .. => true | _ => false) | _ => false) | none => false) &&
      Shape.part S k t (.lend r wr as) && views S.D t && (part q true c w).2.f.nums.has w.f.nums && !scalarTy t
  | _ => false

section
variable {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {w : W} {y o : Nat}

theorem same_make {t : Ty} {st s : St} {ρ : Env} {K : Option (Place × Base.At)} {q : Part} {v : Val} (h : openPart S c k w y q t = true) (hm : q.make st ρ K = .ok (v,s)) : Same st s := by
  unfold openPart at h
  split at h
  · unfold Part.make at hm
    obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
    obtain ⟨u,_,hm⟩ := Got.bind_ok hm
    obtain ⟨⟨n,s2⟩,h2,hm⟩ := Got.bind_ok hm
    cases hm
    refine ((find_same h1).trans ?_).trans same_saw
    unfold St.num at h2; split at h2 <;> cases h2
    · exact Same.rfl_
    · exact same_any
  · unfold Part.make at hm
    obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
    obtain ⟨u,_,hm⟩ := Got.bind_ok hm
    split at hm
    · cases hm
    · simp only [Bool.false_eq_true,ite_false] at hm
      split at hm
      · cases hm; exact (find_same h1).trans same_saw
      · cases hm
  · rename_i r wr as
    simp only [Bool.and_eq_true] at h
    have h := h.1.1.1.1
    unfold Part.make at hm
    obtain ⟨⟨a,s1⟩,h1,hm⟩ := Got.bind_ok hm
    obtain ⟨u,_,hm⟩ := Got.bind_ok hm
    have e1 := find_same h1
    cases as with
    | one => cases hm; exact e1
    | all => obtain ⟨_,_,hm⟩ := Got.bind_ok hm; cases hm; exact e1
    | cut => obtain ⟨_,_,hm⟩ := Got.bind_ok hm; cases hm; exact (e1.trans same_coin).trans same_coin
    | _ => exfalso; revert h; cases below c w y r <;> intro h <;> cases h
  · cases h

/-- What lies below is found from where `y` is. -/
theorem below_known {r : Place} {u : Ty} (ha : AtCore c g ρ st w.f) (h : below c w y r = some u) (ho : ρ.lookup y = some o)
    (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) :
    (Ok c (Ku.Judge.there r true c w).2 → OpenKnownRead g ρ st ⟨.var y,[]⟩ {o} r (Ku.Judge.there r true c w).1 u) ∧
    (Ok c (find r true c w).2 → FindsFrom g ρ st (some (⟨.var y,[]⟩,{o})) r (find r true c w).1 u false) ∧ r.way ≠ [] ∧ r.root = .var y := by
  obtain ⟨root,way⟩ := r
  cases root with
  | glob n => cases h
  | var z =>
  rcases way with _ | ⟨s,_ | ⟨s2,way⟩⟩
  · cases h
  · simp only [below] at h
    split at h
    · rename_i e
      obtain ⟨rfl,full,b⟩ := e
      have ty : stepTy g.S.D (rootTy c (.var z),false) s = some (u,false) := by
        rw [ha.typ.D]
        show stepTy c.D (handTy c z,false) s = _
        revert h; generalize stepTy c.D (handTy c z,false) s = q; intro h
        unfold bareTy at h; split at h <;> cases h; rfl
      have root := open_found_var (a := {o}) ha full ho rfl rfl
      have noTo : s ≠ .to := by rintro rfl; cases b
      have idx : ∀ i, s = .elem i → okIdx c i := by rintro i rfl; cases b
      have tag : ∀ i n, s = .in_ i n none → ∃ l, st.read {o} = .ok (.alt i l) := by
        rintro i n rfl
        simp only [fieldStep] at b
        unfold single at b
        split at b
        · rename_i q j v p' i' e1
          simp only [Bool.and_eq_true,beq_iff_eq] at b
          obtain ⟨rfl,rfl⟩ := b
          have h := ha.cov.asked
          rw [e1] at h
          obtain ⟨a,e,_,tag⟩ := h
          obtain ⟨t,l,h1,h2⟩ := tag (by simp)
          rw [asked a e] at h1
          simp only [List.mem_singleton] at h2
          exact ⟨l,h2 ▸ h1⟩
        · cases b
      exact ⟨open_known_root_step_core ha root noTo ty idx tag,open_known_find_step_core ha root noTo ty idx tag,by simp,rfl⟩
    · cases h
  · cases h

theorem scalar_ready_not {t : Ty} {v : Val} (h : scalarTy t = false) : ScalarReady t v := by
  intro hi _
  rw [scalarTy_or.mpr hi] at h; cases h

theorem open_take {r : Place} {mv : Bool} {t : Ty} (h : openTake c w y r mv t = true) (ho : ρ.lookup y = some o)
    (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) : OpenTakenRule S c g k d ρ st ⟨.var y,[]⟩ {o} r mv t w := by
  intro ha live ok
  simp only [openTake,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨see,own⟩,fn⟩,okT⟩,old⟩,sc⟩ := h
  cases e : below c w y r with
  | none => rw [e] at see; cases see
  | some u =>
    rw [e] at see
    have hu : u = t := same_eq _ _ see
    subst hu
    obtain ⟨known,_,way,_⟩ := below_known ha e ho asked
    have codes : ∀ b s v, st.find ρ (some (⟨.var y,[]⟩,{o})) r = .ok (b,s) → s.read b = .ok v → codesOf v = [] := by
      intro b s v hf hr
      rcases known okT with h | ⟨b',s',_,h,fnd⟩
      · rw [h] at hf; cases hf
      · rw [h] at hf; cases hf
        obtain ⟨v',h1,_,h2⟩ := (fnd.resolve_right (by simp)).here
        rw [hr] at h1; cases h1
        have bare : b.s = none := by cases e : b.s <;> simp_all
        rw [bare] at h2
        exact plain_no_codes h2.2 (by rw [ha.typ.D]; exact fn)
    refine open_taken_rule (known okT) way own okT (fun _ b s v hf hr => ⟨swap_gather_before_reset old,?_⟩) (fun v _ => scalar_ready_not sc) ha live ok
    intro k hk; rw [codes b s v hf hr] at hk; cases hk

theorem open_num {r : Place} {t : Ty} {lo hi : Int} (h : openNum c w y r t = true) (ho : ρ.lookup y = some o)
    (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) (okT : Ok c (part (.num (.cut lo hi (.at_ r))) true c w).2) (ha : AtCore c g ρ st w.f) :
    ∃ u : Ty, u.int = true ∧ (t.int = true ∨ t = .bool) ∧ OpenKnownRead g ρ st ⟨.var y,[]⟩ {o} r (Ku.Judge.there r true c w).1 u := by
  simp only [openNum,Bool.and_eq_true] at h
  cases e : below c w y r with
  | none => rw [e] at h; cases h.1
  | some u =>
    rw [e] at h
    refine ⟨u,h.1,scalarTy_or.mp h.2,(below_known ha e ho asked).1 ?_⟩
    have fact : (part (.num (.cut lo hi (.at_ r))) true c w).2 = (Ku.Judge.there r true c w).2 := by
      unfold part
      simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
      cases Ku.Judge.there r true c w <;> rfl
    exact fact ▸ okT

theorem open_part {q : Part} {t : Ty} (h : openPart S c k w y q t = true) (ho : ρ.lookup y = some o)
    (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) : OpenPartRule S c g k d ρ st ⟨.var y,[]⟩ {o} q t w := by
  intro ha live ask ok
  unfold openPart at h
  split at h
  · obtain ⟨u,h1,h2,h3⟩ := open_num h ho asked ok ha
    exact open_part_num_rule h3 h1 h2 ha live ask ok
  · have own : c.D.own t = false := by
      simp only [openTake,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or] at h; exact h.1.1.1.1.2
    exact open_part_copy_rule own (open_take h ho asked) ha live ask ok
  · rename_i r wr as
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨see,shape⟩,view⟩,nums⟩,sc⟩ := h
    cases e : below c w y r with
    | none => rw [e] at see; cases see
    | some u =>
      rw [e] at see
      have okF : Ok c (find r true c w).2 :=
        (tri_lend_suffix_core (c := c) (f := w.f) (p := r) (w := wr) (as := as) (r := (find r true c w).1)).mono _ ok
      have seen : Seeable as false u := by
        cases as <;> first | exact .inl rfl | (cases see; done) | skip
        all_goals cases u <;> first | (cases see; done) | exact .inr ⟨by simp,_,_,.inl rfl⟩ | exact .inr ⟨by simp,_,_,.inr (.inl rfl)⟩
      have world := live.world
      obtain ⟨ν,h1,h2⟩ := ha.cov.nums
      have sc' : ¬ (t.int = true ∨ t = .bool) := fun z => by rw [scalarTy_or.mpr z] at sc; cases sc
      exact open_part_lend_rule (b := false) ((below_known ha e ho asked).2.1 okF) seen (by rw [world]; exact shape) (by rw [world]; exact view)
        ⟨by simpa using fun z => sc' (.inl z),fun z => sc' (.inr z)⟩ ⟨ν,h1,Num.has_right nums h2⟩ ha live ask ok
  · cases h
end
end Ku.First
