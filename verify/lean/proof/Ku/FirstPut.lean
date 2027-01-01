import Ku.FirstDef
import Ku.FSwap

/-! # A value goes into a place, in an accepted program: `put`

First into a variable that is there already (`y = x`); `putConds` is what is computed for it. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-! ## What is given away -/

theorem own_void (D : Defs) : D.own .void = false := by
  unfold Defs.own; rfl

/-- The machine and the judge say the same of who has an owner in it. -/
theorem solo_own (p : Loaded) (C : Cert) {k : Nat} (hk : k < p.fs.size) (x : Nat) : (pr p C).solo k x = (cx p C k).D.own (handTy (cx p C k) x) := by
  unfold Prog.solo
  rw [pr_fn hk]
  simp only [Option.elim,mfun]
  rw [Bool.eq_iff_iff,List.contains_iff_mem,List.mem_filter,List.mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  by_cases lt : x < (fn p k).types.size
  · exact lt
  · have e : handTy (cx p C k) x = .void := by
      show (fn p k).types.getD x .void = .void
      simp [Array.getD,lt]
    rw [e,own_void] at h; cases h

theorem hand_value {st s : St} {ρ : Env} {x : Nat} {own : Bool} {v : Val} (h : st.hand ρ x own = .ok (v,s)) : st.var ρ x = .ok v ∧ v ≠ .none ∧
    (v.owned = [] → own = false → s = st) := by
  simp only [St.hand,bind] at h
  obtain ⟨u,hu,h⟩ := Got.bind_ok h
  split at h
  · cases h
  · rename_i hn
    have ne : ∀ {w : Val}, u = w → w ≠ .none := by rintro w rfl e; rw [e] at hn; exact hn rfl
    split at h
    · cases h; exact ⟨hu,ne rfl,fun _ _ => rfl⟩
    · rename_i hc
      obtain ⟨_,_,h⟩ := Got.bind_ok h
      obtain ⟨_,_,h⟩ := Got.bind_ok h
      cases h
      exact ⟨hu,ne rfl,fun e1 e2 => by simp [e1,e2] at hc⟩

/-- A copy of it, as a part. -/
theorem take_make {st : St} {ρ : Env} {x : Nat} {v : Val} (hv : st.var ρ x = .ok v) (ne : v ≠ .none) (own : v.owned = []) :
    ∃ s, makes st ρ [.take ⟨.var x,[]⟩ false] = .ok ([v],s) := by
  simp only [St.var,bind] at hv
  obtain ⟨o,ho,hv⟩ := Got.bind_ok hv
  simp only [makes,Part.make,St.find,bind,place_var,ho,Got.bind,hv]
  cases v <;> first | exact absurd rfl ne | simp [own]

/-- A value that is on its way is carried past what is cleaned up: this is G's, as `CleanOk`. -/
def CarryOk (p : Loaded) (C : Cert) (G : Calls) : Prop := ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g w v t A, Reached p C k i → G.entry k g ρ →
    PutCarryCleanCore (S p) (cx p C k) k rest g ρ st w (mev p C k i).gone v t A (dead C k i)

theorem own_key {c : Cx} {x : Nat} {K : Num.Key} (h : keyOf c x = some K) : c.D.own (handTy c x) = false := by
  unfold keyOf at h
  show c.D.own (c.f.types.getD x .void) = false
  generalize c.f.types.getD x .void = t at h
  cases t <;> first | (cases h; done) | rfl

theorem uncounted_of {c : Cx} {x : Nat} {v : Val} {S : World} {T : Objs} (fit : Fits S false T v (c.f.types.getD x .void)) (h : keyOf c x = none) : Uncounted v := by
  unfold keyOf at h
  generalize c.f.types.getD x .void = t at fit h
  cases fit with
  | none h => cases h
  | int hn | junk hn =>
    exfalso
    rcases hn with hn | rfl | rfl
    · cases t <;> first | (cases hn; done) | cases h
    · cases h
    · cases h
  | slice => cases h
  | zero => cases h
  | code => exact ⟨by simp,by simp⟩
  | _ => exact ⟨by simp,by simp⟩

section
variable (p : Loaded) (C : Cert) (k i x : Nat)

/-- The value in the hand, and what is known when the clean-up is over. -/
def putG : Judge.Got := (putHand (cx p C k) (start C k i) x).1
def putC : W := putCleanW (cx p C k) (start C k i) x (mev p C k i).gone

/-- What all forms of it ask for: who gives the value away. -/
def giveConds : List (String × Bool) :=
  let c := cx p C k
  [("anew", !(mev p C k i).anew), ("move", !c.D.own (handTy c x) || moveFit c (start C k i) x),
   ("complaint", decide (Ok c (putHand c (start C k i) x).2) && decide (Ok c (putC p C k i x))),
   ("arena", !arenaTy c.D (handTy c x)), ("mark", !marky c.D (handTy c x)), ("loans", blandLoans (putG p C k i x).v)]

variable (y : Nat)

def putGot : W := (gets y (putG p C k i x) (cx p C k) (putC p C k i x)).2
def putEnd : W := (countsAs (fact C k i).nums y x (cx p C k) (putGot p C k i x y)).2

def mineConds : List (String × Bool) :=
  let c := cx p C k
  let now := putC p C k i x
  let got := putGot p C k i x y
  let end_ := putEnd p C k i x y
  giveConds p C k i x ++
  [("slot", (mfun p C k).mine.contains y && c.f.mine.getD y true && !(dead C k i).contains y && (bound C k i).contains y), ("type", same (handTy c x) (handTy c y)),
   ("gets", decide (Ok c got)), ("marks", marksFit (some y) (pureLoans (putG p C k i x).v) now.f got.f), ("lens", lensFit c (fact C k i).nums),
   ("numbers", match keyOf c y with
    | none => got.f.nums.has now.f.nums && end_.f.nums.has now.f.nums
    | some _ => (mev p C k i).gone.isEmpty && numsFit c (fact C k i).nums (fun _ => none) y .same [.take ⟨.var x,[]⟩ false] got.f.nums && numsFit c (fact C k i).nums (fun _ => none) y .same [.take ⟨.var x,[]⟩ false] end_.f.nums),
   ("literal", (putLit end_ x).all fun z => lit C k i == some (x,z))]
end

section
variable {p : Loaded} {C : Cert} {G : Calls} {rest : Rest} {k i x : Nat} {ρ : Env} {st : St} {g : Call}

/-- What was checked of the one who gives. -/
structure Gives (p : Loaded) (C : Cert) (k i x : Nat) : Prop where
  anew : (mev p C k i).anew = false
  move : (cx p C k).D.own (handTy (cx p C k) x) = true → moveFit (cx p C k) (start C k i) x = true
  okHand : Ok (cx p C k) (putHand (cx p C k) (start C k i) x).2
  okClean : Ok (cx p C k) (putC p C k i x)
  arena : arenaTy (cx p C k).D (handTy (cx p C k) x) = false
  mark : marky (cx p C k).D (handTy (cx p C k) x) = false
  loans : blandLoans (putG p C k i x).v = true

theorem gives_of (h : (giveConds p C k i x).all (·.2) = true) : Gives p C k i x := by
  simp only [giveConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨h1,h2,⟨h3,h4⟩,h5,h6,h7⟩ := h
  exact ⟨h1,fun e => h2.elim (fun n => by rw [n] at e; cases e) id,h3,h4,h5,h6,h7⟩

/-- The value is in the hand, and what had to be cleaned up is. -/
structure InHand (p : Loaded) (C : Cert) (k i x : Nat) (ρ : Env) (g' : Call) (s' : St) (v : Val) : Prop where
  at_ : AtCore (cx p C k) g' ρ s' (putC p C k i x).f
  live : Live (S p) g' k ρ s' (dead C k i)
  said : Said g' ρ s' v (handTy (cx p C k) x) (putG p C k i x).v
  fits : Fits g'.S false g'.T v (handTy (cx p C k) x)

theorem InHand.bland {g' : Call} {s' : St} {v : Val} (h : InHand p C k i x ρ g' s' v) (q : Gives p C k i x) (full : (putG p C k i x).v.has = .full)
    (far : ∀ x d, ¬ g'.firm x d .node) : Bland g' s' v :=
  bland_of h.at_.typ h.live.toLiveBase h.fits h.said full far q.mark q.loans

theorem mine_side (a : accepts p C = true) (quiet : Quiet (B p C G))
    (near : ∀ k g ρ, G.entry k g ρ → ApartEntry (cx p C k) g ∧ ∀ x d, ¬ g.firm x d .node)
    (h : Here p C G rest k i ρ st g) {y : Nat} (f : (mineConds p C k i x y).all (·.2) = true) {g' : Call} {s s' : St} {v z : Val}
    (grown : Grown g g') (hh : st.hand ρ x ((pr p C).solo k x) = .ok (v,s)) (hr : rest (.vars (mev p C k i).gone ρ) s = .ok (z,s')) (on : InHand p C k i x ρ g' s' v) :
    PutWholeSide (cx p C k) g' k ρ s' (putC p C k i x) (dead C k i) y x v (putG p C k i x) (fact C k i).nums := by
  simp only [mineConds,List.all_append,Bool.and_eq_true] at f
  have q := gives_of f.1
  have f := f.2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.isEmpty_iff,List.contains_iff_mem] at f
  obtain ⟨⟨⟨⟨m1,m2⟩,dead_⟩,bound_⟩,ty,okGet,marks,lens,numbers,lit_⟩ := f
  have ty := same_eq _ _ ty
  have solo := solo_own p C (fun_ok a h.r.fun_).1 x
  have arenaY : arenaTy (cx p C k).D (handTy (cx p C k) y) = false := ty ▸ q.arena
  have ih := h.ih
  obtain ⟨_,_,_,_,_,_,_,_,_,_,full⟩ := hand_said_before_core h.core (hand_full_ok q.okHand) q.okHand
  have near' := near k g' ρ (G.grow grown h.ent)
  have vb := on.bland q full near'.2
  have pure_ : pureLoans (putG p C k i x).v = true → Pure s' v := pure_of on.at_.typ on.said full
  obtain ⟨ha',live',said,fit⟩ := on
  obtain ⟨o,ho⟩ := h.names.bound y bound_
  have plainY : arenaTy g'.S.D (g'.T o).ty = false := by
    rw [ha'.typ.D,(ha'.typ.vars y o ho).1]; exact arenaY
  have mine : g'.mine y = true := (ha'.typ.mine y).trans m2
  have set : ∀ s1, Base.set s' ρ y v = .ok (s1,ρ) → ValSet g' g' ρ ρ s' s1 y v := fun s1 hs => val_old live' vb plainY ho hs
  have ready : ScalarReady (handTy (cx p C k) y) v := ty ▸ hand_scalar_ready_core h.core h.lives hh
  obtain ⟨hv,ne,still⟩ := hand_value hh
  have nums : ∀ now s1, Base.set s' ρ y v = .ok (s1,ρ) → (match keyOf (cx p C k) y with
      | none => now.has (putC p C k i x).f.nums = true
      | some _ => (mev p C k i).gone = [] ∧ numsFit (cx p C k) (fact C k i).nums (fun _ => none) y .same [.take ⟨.var x,[]⟩ false] now = true) →
      ∃ ν, numOf ρ s1 ν ∧ Num.Holds now ν := by
    intro now s1 hs c
    have fit' : Fits g'.S false g'.T v ((cx p C k).f.types.getD y .void) := by
      have fx : Fits g'.S false g'.T v (handTy (cx p C k) x) := fit
      rw [ty] at fx; exact fx
    cases ek : keyOf (cx p C k) y with
    | none =>
      rw [ek] at c
      obtain ⟨ν,h1,h2⟩ := ha'.cov.nums
      exact ⟨ν,(set s1 hs).uncounted (uncounted_of fit' ek) h1,Num.has_right c h2⟩
    | some K =>
      rw [ek] at c
      have own : (cx p C k).D.own (handTy (cx p C k) x) = false := by rw [ty]; exact own_key ek
      have free_ := plain_no_owned fit (by rw [ha'.typ.D]; exact own)
      rw [c.1] at hr
      have e1 := quiet.same ih hr
      have e2 := still free_ (solo.trans own)
      obtain ⟨ν,h1,h2,h3⟩ := counts_of h.core lens
      obtain ⟨s2,hm⟩ := take_make hv ne free_
      refine nums_set (set s1 hs) (by rw [e1,e2]; exact h1) h2 ready fit' (fun K z hc => stored_of (T' := g.T) (S' := g.S) hm rfl fit' ?_ h1 h2 (fun _ _ _ _ _ e => by cases e) (fun e he => by cases he) hc) c.2
      intro y o b ho hb hl
      rw [← (h.core.typ.vars y o ho).1]; exact h.core.typ.typed.fits o b hb
  have aside : ∀ s1, Base.set s' ρ y v = .ok (s1,ρ) → Aside g' ρ s1 (putGot p C k i x y).f := fun s1 hs => by
    refine ⟨marks_val (set s1 hs) ha'.cov pure_ marks,nums _ s1 hs ?_⟩
    split <;> rename_i e <;> rw [e] at numbers <;> simp only [Bool.and_eq_true,List.isEmpty_iff] at numbers
    · exact numbers.1
    · exact numbers.1
  have after : ∀ s1, Base.set s' ρ y v = .ok (s1,ρ) → ∃ ν, numOf ρ s1 ν ∧ Num.Holds (putEnd p C k i x y).f.nums ν := fun s1 hs => by
    refine nums _ s1 hs ?_
    split <;> rename_i e <;> rw [e] at numbers <;> simp only [Bool.and_eq_true,List.isEmpty_iff] at numbers
    · exact numbers.2
    · exact ⟨numbers.1.1,numbers.2⟩
  have dest : ExistingSlot (cx p C k) g' ρ s' y (dead C k i) :=
    ⟨⟨o,ho⟩,by simpa using dead_,fun o' ho' => by rw [ho] at ho'; cases ho'; exact live'.no_arena ho plainY,apart_mine ha'.typ live' mine near'.1⟩
  have world : g'.S.ty k y = handTy (cx p C k) y := by rw [live'.world]; rfl
  have literal : ∀ z, putLit (putEnd p C k i x y) x = some z → v = .int z := fun z hz => by
    rw [hz] at lit_
    have e : lit C k i = some (x,z) := by simpa using lit_
    exact h.names.lit x z e _ hv
  exact { mine, dest, world, ready := by rw [world]; exact ready, aside := fun s hs => by have := aside s hs; unfold putGot at this; exact this, numbers := after, literal := literal }

theorem mine_site (a : accepts p C = true) (quiet : Quiet (B p C G)) (carry : CarryOk p C G)
    (near : ∀ k g ρ, G.entry k g ρ → ApartEntry (cx p C k) g ∧ ∀ x d, ¬ g.firm x d .node)
    (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true) {y : Nat} (hw : (mev p C k i).what = .put ⟨.var y,[]⟩ x)
    (f : (mineConds p C k i x y).all (·.2) = true) : Nonempty (PutSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  have side := fun g' s s' v z grown hh hr (on : InHand p C k i x ρ g' s' v) => mine_side (s := s) (z := z) a quiet near h f grown hh hr on
  simp only [mineConds,List.all_append,Bool.and_eq_true] at f
  have q := gives_of f.1
  have f := f.2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.contains_iff_mem] at f
  obtain ⟨⟨⟨⟨m1,_⟩,_⟩,_⟩,ty,okGet,_⟩ := f
  have ty := same_eq _ _ ty
  have solo := solo_own p C (fun_ok a h.r.fun_).1 x
  have arenaY : arenaTy (cx p C k).D (handTy (cx p C k) y) = false := ty ▸ q.arena
  exact ⟨.minePut { toSiteOn := h.on a way, x, y, hw, fresh := q.anew, hj := hw, machineMine := m1, agree := solo
                    move := fun e => move_rule h.core h.lives (q.move (solo ▸ e)), sameTy := ty, okHand := q.okHand, okClean := q.okClean
                    clean := fun v s _ => carry rest h.ih h.also k i ρ s g _ v _ _ h.r h.ent
                    arena := arenaY, okGets := okGet, side := fun g' s s' v z grown hh hr ha live said fit => side g' s s' v z grown hh hr ⟨ha,live,said,fit⟩ }⟩

end
end Ku.First
