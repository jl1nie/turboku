import Ku.EventPlain
import Ku.EventFInductionAll
/-! # Sites for whole numbers

For functions whose variables are whole numbers the sites of F follow from checks on the judge's facts that `decide` can run
(`Plain…`) and from `ApartEntry`. Nothing here speaks of one program. -/
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

instance : Decidable (Up s s') :=
  decidable_of_iff ((∀ l ∈ s.touch, l ∈ s'.touch) ∧ (∀ l ∈ s.inner, l ∈ s'.inner) ∧ (∀ l ∈ s.writes, l ∈ s'.writes) ∧
      (∀ l ∈ s.stores, l ∈ s'.stores) ∧ ∀ l ∈ s.past, l ∈ s'.past)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

instance (c : Cx) (w : W) : Decidable (Ok c w) :=
  decidable_of_iff (w.errs = [] ∧ Up w.sum c.said ∧ (∀ p ∈ w.globs, ∀ l ∈ p.2.loans, l ∈ (c.t.globs.getD p.1 {}).loans) ∧
      ∀ l ∈ w.nodes.loans, l ∈ c.t.nodes.loans)
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,fun n v h => c (n,v) h,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,fun p h => c p.1 p.2 h,d⟩⟩

theorem Quiet.safe {B : ScopedBoundary} (q : Quiet B) (ih : B.inv.does rest) {Q : Val × St → Prop} (h : ∀ v, Q (v,st)) :
    Ku.Event.Safe (rest (.vars [] ρ) st) Q := by
  have := ih (.vars [] ρ) st (q.pre ρ st)
  cases hr : rest (.vars [] ρ) st with
  | bad w => rw [hr] at this; exact this.elim
  | stop => trivial
  | ok p => obtain ⟨v,s⟩ := p; cases q.same ih hr; exact h v

/-- Which whole number type it is, or `bool`; of other types nothing. -/
def numCode : Ty → Option Nat
  | .u8 => some 0 | .i8 => some 1 | .u16 => some 2 | .i16 => some 3 | .u32 => some 4 | .i32 => some 5 | .usize => some 6
  | .bool => some 7
  | _ => none

/-- The same type, a whole number or a truth value. -/
abbrev SameNum (t u : Ty) : Prop := numCode t = numCode u ∧ (numCode t).isSome = true

/-- A whole number or a truth value. -/
def numeric (t : Ty) : Prop := t.int = true ∨ t = .bool

theorem SameNum.eq (h : SameNum t u) : t = u := by
  obtain ⟨h1,h2⟩ := h
  cases t <;> simp [numCode] at h2 <;> cases u <;> simp [numCode] at h1 <;> rfl

theorem SameNum.num (h : SameNum t u) : numeric t := by
  have h2 := h.2
  cases t <;> simp [numCode] at h2 <;> simp [numeric,Ty.int]

def isAny : Pick → Bool | .any => true | _ => false
theorem isAny_eq (h : isAny b = true) : b = .any := by cases b <;> simp [isAny] at h; rfl

/-- What a site says behind the event itself, for an event that cleans up nothing and does not look at a condition. -/
abbrev PlainNext (B : ScopedBoundary) (k i : Nat) (e : Base.Ev) (w : W) : Prop :=
  e.gone = [] ∧ isAny e.by_ = true ∧ isAny ((B.M.cx k).f.evs.getD i default).by_ = true ∧
  ((B.M.cx k).f.evs.getD i default).to = e.to ∧ (judgeAfter (B.M.cx k) i w).ends = false ∧
  (∀ t ∈ e.to, B.M.pending k t = none ∧ (∀ x ∈ B.M.dead k i, x ∈ B.M.dead k t) ∧
    (B.M.F k t).vs.size = (judgeAfter (B.M.cx k) i w).f.vs.size ∧ (B.M.F k t).has (judgeAfter (B.M.cx k) i w).f = true)

/-- What every site says of what comes behind the event, apart from cleaning up. -/
structure Leads (B : ScopedBoundary) (k i : Nat) (e : Base.Ev) (w : W) : Prop where
  gone : e.gone = []
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ, CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ, CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem clean_none {B : ScopedBoundary} (q : Quiet B) (ih : B.inv.does rest) {w' : W} {S : World} {c : Cx} {d : List Nat} :
    CoreCleanRule S c k rest g ρ st w' [] d := fun ha live _ =>
  q.safe ih fun _ => ⟨g,.refl g,ha,live⟩

theorem PlainNext.guard {B : ScopedBoundary} (h : PlainNext B k i e w) {c : Cx} {f : Fact} : CoreGuardRule c ρ e f := by
  intro _ _ _ _ l all n hb
  rw [isAny_eq h.2.1] at hb; cases hb

theorem PlainNext.edge {B : ScopedBoundary} (h : PlainNext B k i e w) :
    (goes (B.M.cx k) i w).2 = e.to.map (·,(judgeAfter (B.M.cx k) i w).f) := by
  rw [goes_any (isAny_eq h.2.2.1) h.2.2.2.2.1,h.2.2.2.1]

theorem PlainNext.selected {B : ScopedBoundary} (h : PlainNext B k i e w) : CoreSelectedRule (B.M.cx k) i w ρ e := by
  intro g st j s t ha _ hp ht
  have hs : Same st s := by
    simp only [Ku.Event.Revised.pick,isAny_eq h.2.1] at hp
    have hh := pickAny_safe e st
    rw [hp] at hh
    exact hh
  refine ⟨_,?_,hs.cov ha.cov⟩
  rw [h.edge]
  exact List.mem_map.mpr ⟨t,List.mem_of_getElem? ht,rfl⟩

theorem PlainNext.facts {B : ScopedBoundary} (h : PlainNext B k i e w) : MaskEdgeFacts B.M k i w := by
  intro t f hm
  rw [h.edge] at hm
  obtain ⟨t',ht,he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨h1,_,h2,h3⟩ := h.2.2.2.2.2 _ ht
  rw [h1]
  exact ⟨h2,h3,fun _ hx => by cases hx⟩

theorem PlainNext.next {B : ScopedBoundary} (h : PlainNext B k i e w) :
    ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none := by
  intro t f hm
  rw [h.edge] at hm
  obtain ⟨t',ht,he⟩ := List.mem_map.mp hm
  cases he
  exact (h.2.2.2.2.2 _ ht).1

theorem PlainNext.dead {B : ScopedBoundary} (h : PlainNext B k i e w) : DeadEdges B.M.toForm k e (B.M.dead k i) :=
  fun t ht => (h.2.2.2.2.2 t ht).2.1
theorem PlainNext.leads {B : ScopedBoundary} (h : PlainNext B k i e w) : Leads B k i e w :=
  ⟨h.1,h.dead,fun _ => h.guard,fun _ => h.selected,h.facts,h.next⟩

/-- `x := n`, a literal, for the first time or again. -/
abbrev DefInt (B : ScopedBoundary) (fn : Fun) (k i : Nat) (e : Base.Ev) (w : W) (x : Nat) (n : Int) : Prop :=
  let c := B.M.cx k
  let p := defPrepare c x (c.f.evs.getD i default).extra [.num (.lit n)] c (reset w i)
  let tail := (defTail c x .same [.num (.lit n)] w.f.nums c (gets x p.1 c p.2).2).2
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧
  SameNum (B.M.S.ty k x) (handTy c x) ∧ (handTy c x).int = true ∧ arenaTy c.D (handTy c x) = false ∧
  metadataRaw c x [.num (.lit n)] (defPartsJ (c.f.evs.getD i default).extra (defPtr c x) [.num (.lit n)] c (reset w i)).2 = false ∧
  Shape.make B.M.S k (B.M.S.ty k x) .same [.num (.lit n)] = true ∧
  Ok c (defPartJ (c.f.evs.getD i default).extra (defPtr c x) (.num (.lit n)) c (reset w i)).2 ∧
  Ok c p.2 ∧ (assignSiteCheck c.f fn e (B.M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true) ∧
  Ok c (gets x p.1 c p.2).2 ∧ Ok c (cleanJ [] c tail).2 ∧
  carriesMarks x p.2.f (gets x p.1 c p.2).2.f = true ∧
  carriesNums x (.range n n) p.2.f.nums (gets x p.1 c p.2).2.f.nums = true ∧
  carriesNums x (.range n n) w.f.nums tail.f.nums = true

theorem make_lit {st : St} {ρ : Env} {n : Int} (h : makes st ρ [.num (.lit n)] = .ok (vs,s)) : vs = [.int n] ∧ s = st := by
  simp only [makes,Part.make,NumE.eval,bind,Got.bind] at h
  cases h; exact ⟨rfl,rfl⟩

/-- Behind the assignment of a whole number, whether or not the variable had a slot. -/
theorem set_int {S : World} {c : Cx} {g : Call} {k : Nat} {ρ ρ' : Env} {st s : St} {d : List Nat} {x : Nat} {n : Int}
    (ht : TypCore c g ρ st) (live : Live S g k ρ st d) (plain : arenaTy c.D (handTy c x) = false)
    (hs : Base.set st ρ x (.int n) = .ok (s,ρ')) : ∃ g', IntSet g g' ρ ρ' st s x n := by
  cases ho : ρ.lookup x with
  | none =>
    have := int_new (n := n) live ho
    simp only [Base.set,ho] at hs
    cases hs; exact ⟨_,this⟩
  | some o =>
    have e : ρ' = ρ := by
      simp only [Base.set,ho,bind] at hs
      obtain ⟨_,_,hs⟩ := Got.bind_ok hs
      obtain ⟨_,_,hs⟩ := Got.bind_ok hs
      cases hs; rfl
    subst e
    exact ⟨g,int_old live (by rw [ht.D,(ht.vars x o ho).1]; exact plain) ho hs⟩

theorem assign_int {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {x : Nat} {n : Int} {w : W}
    {G : Judge.Got} (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (plain : arenaTy c.D (handTy c x) = false)
    (entry : ApartEntry c g) (src : Src) (says : src.says ρ st n) (marks : carriesMarks x w.f (gets x G c w).2.f = true)
    (nums : carriesNums x src w.f.nums (gets x G c w).2.f.nums = true) : AssignAfterContracts c g k ρ st w x (.int n) G where
  entry := entry
  arena := .inl plain
  newAside := fun ho => aside_int (int_new live ho) ha.cov src says marks nums
  existingAside := fun s hs => by
    cases ho : ρ.lookup x with
    | none =>
      simp only [Base.set,ho,Ku.Base.new] at hs
      have := congrArg (fun p => match p with | .ok (_,(r : Env)) => r.length | _ => 0) hs
      simp at this
    | some o => exact aside_int (int_old live (by rw [ha.typ.D,(ha.typ.vars x o ho).1]; exact plain) ho hs) ha.cov src says marks nums

theorem def_int_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {x : Nat} {n : Int}
    (q : Quiet B) (apart : ∀ g ρ, B.entry k g ρ → ApartEntry (B.M.cx k) g)
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .def_ x .same [.num (.lit n)])
    (hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.lit n)])
    (fact : w.f = B.M.F k i) (next : Leads B k i e w) (h : DefInt B fn k i e w x n) :
    ∀ rest, B.inv.does rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      Nonempty (DefSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g live ent
  obtain ⟨pend,gone,world0,int,plain,meta_,shape,okPart,okPrep,check,okGets,okClean,marks,nums,tailNums⟩ := h
  have world := world0.eq
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    have := live.1; rw [pend] at this; rw [fact]; exact this
  have hg : e.gone = [] := next.gone
  refine ⟨.ordinaryDef {
    fn, e, x, how := .same, ps := [.num (.lit n)], fact, pending := pend, hf, he, hw, hj, gone := by rw [hg]; exact gone
    ordinary := trivial, world := by rw [live.2.1.world]; exact world, metaReady := meta_, shape
    rules := .cons ?_ .nil
    okParts := ⟨okPart,trivial⟩, prepare := okPrep, scalarSource := fun _ _ => .inl ⟨_,rfl⟩
    assign := ?_, check, okGets, numbers := ?_, okClean := by rw [hg]; exact okClean
    clean := fun g' s ρ' => by rw [hg]; exact clean_none q ih
    dead := next.dead, guard := next.guard, selected := next.selected, facts := next.facts, next := next.next }⟩
  · intro g st l _ ha live carry ok
    refine Ku.Event.Safe.map (part_num_core (P := fun _ => False) ha live carry (fun _ _ _ _ _ h => h.elim) trivial live.settled trivial
      (.inl (by rw [world]; exact int)) ok) fun (v,s) h => ⟨g,.refl g,h⟩
  · intro g' vs v s grown hm hb
    obtain ⟨rfl,rfl⟩ := make_lit hm
    cases hb
    intro p ha' live'
    exact assign_int ha' live' plain (apart g' ρ (B.grow grown ent)) (.range n n) ⟨Int.le_refl _,Int.le_refl _⟩ marks nums
  · intro vs s v s' ρ' hm hb hs
    obtain ⟨rfl,rfl⟩ := make_lit hm
    cases hb
    obtain ⟨g',step⟩ := set_int ha.typ live.2.1 plain hs
    exact nums_int step ha.cov.nums (.range n n) ⟨Int.le_refl _,Int.le_refl _⟩ tailNums

deriving instance DecidableEq for Fact

theorem numeric_val {S : World} {T : Objs} {v : Val} {t : Ty} (h : Fits S false T v t) (ht : numeric t) : v = .junk ∨ ∃ n, v = .int n := by
  cases h with
  | none h => cases h
  | int _ => exact .inr ⟨_,rfl⟩
  | junk _ => exact .inl rfl
  | code h => rcases h with rfl | rfl <;> rcases ht with h | h <;> simp [Ty.int] at h
  | _ => rcases ht with h | h <;> simp [Ty.int] at h

theorem hand_num {st s : St} {ρ : Env} {x : Nat} {v : Val} (h : st.hand ρ x false = .ok (v,s)) (hv : v.owned = []) :
    st.var ρ x = .ok v ∧ s = st := by
  simp only [St.hand,bind] at h
  obtain ⟨u,hu,h⟩ := Got.bind_ok h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨hu,rfl⟩
    · rename_i ho
      obtain ⟨_,_,h⟩ := Got.bind_ok h
      obtain ⟨_,_,h⟩ := Got.bind_ok h
      cases h
      simp [hv] at ho

/-- `y := x`, where `x` is a number that somebody has just made and `y` is a variable of this call. -/
abbrev PutInt (B : ScopedBoundary) (pr : Prog) (fn : Fun) (k i : Nat) (w : W) (y x : Nat) : Prop :=
  let c := B.M.cx k
  let G := (putHand c (reset w i) x).1
  let w1 := putCleanW c (reset w i) x []
  let w2 := (gets y G c w1).2
  let w3 := (countsAs w.f.nums y x c w2).2
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧ y ∈ fn.mine ∧ c.f.mine.getD y true = true ∧
  y ∈ B.bound k i ∧ y ∉ B.M.dead k i ∧ pr.solo k x = false ∧ c.D.own (handTy c x) = false ∧ SameNum (handTy c x) (handTy c y) ∧
  SameNum (B.M.S.ty k y) (handTy c y) ∧ arenaTy c.D (handTy c y) = false ∧
  Ok c (putHand c (reset w i) x).2 ∧ Ok c w1 ∧ w1.f = (putHand c (reset w i) x).2.f ∧ Ok c w2 ∧
  carriesMarks y w1.f w2.f = true ∧ carriesNums y (.same x) w1.f.nums w2.f.nums = true ∧
  carriesNums y (.same x) w.f.nums w3.f.nums = true ∧
  ((putLit w3 x).all fun z => B.lit k i == some (x,z)) = true

theorem put_int_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {y x : Nat}
    (q : Quiet B) (apart : ∀ g ρ, B.entry k g ρ → ApartEntry (B.M.cx k) g)
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .put ⟨.var y,[]⟩ x) (fresh : e.anew = false)
    (hj : ((B.M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (fact : w.f = B.M.F k i) (next : Leads B k i e w) (h : PutInt B pr fn k i w y x) :
    ∀ rest, B.inv.does rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      B.Names k i ρ st → Nonempty (PutSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g live ent names
  obtain ⟨pend,gone,machineMine,judgeMine,bound,notDead,solo,own,sameTy0,world0,plain,okHand,okClean,keep,okGets,marks,nums,
    tail,lit⟩ := h
  have sameTy := sameTy0.eq
  have world := world0.eq
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    have := live.1; rw [pend] at this; rw [fact]; exact this
  have hg : e.gone = [] := next.gone
  refine ⟨.minePut {
    fn, e, x, y, fact, pending := pend, hf, he, hw, fresh, hj, gone := by rw [hg]; exact gone
    machineMine, agree := solo.trans own.symm, move := fun h => by rw [solo] at h; cases h
    sameTy, okHand, okClean := by rw [hg]; exact okClean
    clean := fun v s _ => by
      rw [hg]; intro ha live said fit _ _
      exact q.safe ih fun _ => ⟨g,.refl g,by
        show AtCore (B.M.cx k) g ρ s (putCleanW (B.M.cx k) (reset w i) x []).f
        rw [keep]; exact ha,live,said,fit⟩
    arena := plain, okGets := by rw [hg]; exact okGets, side := ?_
    dead := next.dead, guard := next.guard _, selected := next.selected _, facts := next.facts, next := next.next }⟩
  rw [hg]
  intro g' s s' v z grown hh hr ha' live' said fit
  cases q.same ih hr
  rw [solo] at hh
  have numX : numeric (handTy (B.M.cx k) x) := sameTy0.num
  have hv : v.owned = [] := by rcases numeric_val fit numX with rfl | ⟨n,rfl⟩ <;> rfl
  obtain ⟨hx,rfl⟩ := hand_num hh hv
  obtain ⟨ox,bx,hox,hbx,hlx,evx⟩ := Ku.Cover.var_ok ρ s hx
  have isInt : ∃ n, v = .int n := by
    rcases numeric_val fit numX with rfl | h
    · refine absurd hx (live'.settled x ox hox ?_)
      rw [(ha'.typ.vars x ox hox).1]; exact numX
    · exact h
  obtain ⟨n,rfl⟩ := isInt
  obtain ⟨o,ho⟩ := names.bound y bound
  have hty : (g'.T o).ty = handTy (B.M.cx k) y := (ha'.typ.vars y o ho).1
  have hp : arenaTy g'.S.D (g'.T o).ty = false := by rw [ha'.typ.D,hty]; exact plain
  have mine : g'.mine y = true := (ha'.typ.mine y).trans judgeMine
  refine ⟨mine,⟨⟨o,ho⟩,notDead,fun o' ho' => ?_,apart_mine ha'.typ live' mine (apart g' ρ (B.grow grown ent))⟩,?_,?_,?_,?_,?_⟩
  · rw [ho] at ho'; cases ho'; exact live'.no_arena ho hp
  · rw [live'.world]; exact world
  · intro _ h; cases h
  · exact fun s' hs => aside_int (int_old live' hp ho hs) ha'.cov (.same x) hx marks nums
  · exact fun s' hs => nums_int (int_old live' hp ho hs) ha.cov.nums (.same x) hx tail
  · intro z hz
    rw [hz] at lit
    exact names.lit x z (by simpa using lit) _ hx

/-- What `f'` says of the numbers, `f` says too, if not more. -/
def keepsNums (f f' : Num.State) : Bool :=
  f'.span.all (fun p => f.span.any fun q => q.1 == p.1 && decide (p.2.1 ≤ q.2.1 ∧ q.2.2 ≤ p.2.2)) && f'.gap.all (fun p => f.gap.contains p)

theorem nums_keep {f f' : Num.State} (h : ∃ ν, numOf ρ st ν ∧ Num.Holds f ν) (check : keepsNums f f' = true) :
    ∃ ν, numOf ρ st ν ∧ Num.Holds f' ν := by
  simp only [keepsNums,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨ν,h1,h2,h3⟩ := h
  refine ⟨ν,h1,fun p hp => ?_,fun p hp => h3 p (check.2 p hp)⟩
  obtain ⟨q,hq,e,h4,h5⟩ := check.1 p hp
  have := h2 q hq
  rw [e] at this
  exact ⟨Int.le_trans h4 this.1,Int.le_trans this.2 h5⟩

/-- `return`, of nothing or of a number. -/
abbrev RetInt (B : ScopedBoundary) (pr : Prog) (k i : Nat) (w : W) (x : Option Nat) : Prop :=
  let c := B.M.cx k
  let w0 := reset w i
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧
  Ok c (retCleanW c w0 x []) ∧ Ok c (judgeAfter c i w) ∧ (retCleanW c w0 x []).f = (retReadW c w0 x).f ∧
  match x with
  | none => True
  | some y => (w0.f.vs.getD y {}).has = .full ∧ pr.solo k y = false ∧ c.D.own (handTy c y) = false ∧ SameNum (handTy c y) (handTy c y) ∧
      Ok c (hand y c w0).2 ∧ keepsNums w.f.nums ((used y c) (hand y c w0).2).2.f.nums = true

theorem ret_int_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {x : Option Nat}
    (q : Quiet B) (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .ret x) (hg : e.gone = [])
    (hj : ((B.M.cx k).f.evs.getD i default).what = .ret x) (fact : w.f = B.M.F k i) (h : RetInt B pr k i w x)
    {ρ : Env} {st : St} {g : Call}
    (post : ∀ g' v, Grown g g' → retHand pr k ρ st x = .ok (v,st) → RetPayload g' ρ st v (retResult (B.M.cx k) (reset w i) x) →
      AtCore (B.M.cx k) g' ρ st (retReadW (B.M.cx k) (reset w i) x).f →
      Live B.M.S g' k ρ (ρ.ends st fn.mine) (B.M.dead k i ++ fn.mine) → B.M.Ret k g' v (ρ.ends st fn.mine)) :
    ∀ rest, B.inv.does rest →
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) →
      Nonempty (RetSite B pr rest k i ρ st g w) := by
  intro rest ih live
  obtain ⟨pend,gone,okClean,okTail,keep,hx⟩ := h
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    have := live.1; rw [pend] at this; rw [fact]; exact this
  have hand_ : ∀ v s, retHand pr k ρ st x = .ok (v,s) → s = st := by
    intro v s h
    cases x with
    | none => cases h; rfl
    | some y =>
      obtain ⟨_,solo,_,num,_⟩ := hx
      simp only [retHand,solo] at h
      have hv : ∃ u, st.var ρ y = .ok u := by
        simp only [St.hand,bind] at h
        obtain ⟨u,hu,_⟩ := Got.bind_ok h; exact ⟨u,hu⟩
      obtain ⟨u,hu⟩ := hv
      obtain ⟨o,b,ho,hb,hl,rfl⟩ := Ku.Cover.var_ok ρ st hu
      have hn : b.val.owned = [] := by
        rcases ha.typ.typed.fits o b hb with e | fit
        · rw [e]; rfl
        · rw [(ha.typ.vars y o ho).1] at fit
          rcases numeric_val fit num.num with e | ⟨n,e⟩ <;> rw [e] <;> rfl
      have e : v = b.val := by
        simp only [St.hand,hu,bind,Got.bind] at h
        split at h
        · cases h
        · split at h
          · cases h; rfl
          · rename_i hno; simp [hn] at hno
      exact (hand_num h (e ▸ hn)).2
  refine ⟨{
    fn, e, x, hf, he, hw, hj, gone := by rw [hg]; exact gone
    fact, pending := pend, handRule := ?_, okClean := by rw [hg]; exact okClean, okTail
    clean := fun v s hh => by
      cases hand_ v s hh
      rw [hg]; intro ha live pay _
      exact q.safe ih fun _ => ⟨g,.refl g,by rw [keep]; exact ha,live,pay⟩
    post := fun g' v s0 z s grown hh hr => by
      rw [hg] at hr ⊢
      cases q.same ih hr
      cases hand_ v _ hh
      intro ha live pay _
      exact (post g' v grown hh pay (by rw [← keep]; exact ha) live) }⟩
  rintro y rfl
  obtain ⟨full,solo,own,num,ok,nums⟩ := hx
  refine ⟨full,solo.trans own.symm,(fun h => by rw [solo] at h; cases h),ok,fun v s hh => ?_⟩
  cases hand_ v s hh
  exact nums_keep ha.cov.nums nums

/-! ## Expressions -/

/-- Only whole numbers in it, all there: nothing that leads anywhere, no length, and it is known what comes out. -/
def numOk (c : Cx) (f : Fact) : NumE → Bool
  | .any | .len _ => false
  | .lit _ => true
  | .at_ ⟨.var y,[]⟩ => (f.vs.getD y {}).has == .full && (numCode (handTy c y)).isSome
  | .at_ _ => false
  | .bin _ a b => numOk c f a && numOk c f b
  | .cut lo hi a => decide (lo ≤ hi) && numOk c f a

/-- All variables are whole numbers or truth values. -/
abbrev IntFun (c : Cx) : Prop := ∀ t ∈ c.f.types.toList, (numCode t).isSome = true

theorem numOk_use {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} (ha : AtCore c g ρ st f) :
    ∀ e, numOk c f e = true → NumPlaces (fun p => .to ∉ p.way) e ∧ NumTy c g ρ e ∧ Num.fine e = true
  | .any,h => by cases h
  | .len _,h => by cases h
  | .lit _,_ => ⟨trivial,trivial,rfl⟩
  | .at_ ⟨.var y,[]⟩,h => by
    simp only [numOk,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨o,_,ho,_⟩ := ha.cov.there y h.1
    exact ⟨by simp [NumPlaces],⟨⟨o,ho⟩,(by intro i hi; cases hi),_,rfl,SameNum.num ⟨rfl,h.2⟩⟩,rfl⟩
  | .at_ ⟨.var _,_::_⟩,h => by cases h
  | .at_ ⟨.glob _,_⟩,h => by cases h
  | .bin _ a b,h => by
    simp only [numOk,Bool.and_eq_true] at h
    obtain ⟨a1,a2,a3⟩ := numOk_use ha a h.1
    obtain ⟨b1,b2,b3⟩ := numOk_use ha b h.2
    exact ⟨⟨a1,b1⟩,⟨a2,b2⟩,by simp [Num.fine,a3,b3]⟩
  | .cut lo hi a,h => by
    simp only [numOk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a1,a2,a3⟩ := numOk_use ha a h.2
    exact ⟨a1,a2,by simp [Num.fine,a3,h.1]⟩

theorem int_counts {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} (ha : AtCore c g ρ st f) (h : IntFun c) (ν : Num.Key → Int) :
    Counts ρ st ν := by
  intro x v k hv hc
  exfalso
  obtain ⟨o,b,ho,hb,hl,rfl⟩ := Ku.Cover.var_ok ρ st hv
  rcases ha.typ.typed.fits o b hb with e | fit
  · rw [e] at hc; cases hc
  · rw [(ha.typ.vars x o ho).1,Array.getD_eq_getD_getElem?] at fit
    cases e : c.f.types[x]? with
    | none =>
      rw [e] at fit
      have fit : Fits g.S false g.T b.val .void := fit
      generalize b.val = u at fit hc
      cases fit with
      | code h => rcases h with h | h <;> cases h
      | int => cases hc
      | junk => cases hc
      | none h => cases h
    | some t =>
      rw [e] at fit
      have fit : Fits g.S false g.T b.val t := fit
      have hn := h t (by simpa using Array.mem_of_getElem? e)
      rcases numeric_val fit (SameNum.num ⟨rfl,hn⟩) with e | ⟨n,e⟩ <;> rw [e] at hc <;> cases hc

/-- Evaluating it does nothing to memory, and the judge's reading of it is right. -/
theorem num_out {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {e : NumE} (ha : AtCore c g ρ st w.f) (settled : Settled g ρ st)
    (h : numOk c w.f e = true) (ok : Ok c (num e c w).2) : Ku.Cover.Out ρ st e := by
  obtain ⟨h1,h2,_⟩ := numOk_use ha e h
  exact ((tri_num_core_of there_core_no_to ha.tab ha.typ settled h2 h1).spec w ha.cov ok).2

/-- `if` and `while`: the way is chosen by a number. -/
abbrev WhenNext (B : ScopedBoundary) (k i : Nat) (e : Base.Ev) (w : W) (n : NumE) : Prop :=
  let c := B.M.cx k
  let j := judgeAfter c i w
  e.gone = [] ∧ (c.f.evs.getD i default).to = e.to ∧ j.ends = false ∧ c.nums = true ∧ IntFun c ∧
  numOk c j.f n = true ∧ Ok c (num n c {f := j.f}).2 ∧
  (∀ t ∈ e.to, ∀ x ∈ B.M.dead k i, x ∈ B.M.dead k t) ∧
  ∀ p ∈ (goes c i w).2, B.M.pending k p.1 = none ∧ (B.M.F k p.1).vs.size = p.2.vs.size ∧ (B.M.F k p.1).has p.2 = true

theorem numOk_known (h : numOk c f n = true) : n ≠ .any := by rintro rfl; cases h

theorem WhenNext.leads {B : ScopedBoundary} {n : NumE} (h : WhenNext B k i e w n) (hb : e.by_ = .when [] false n)
    (hj : ((B.M.cx k).f.evs.getD i default).by_ = .when [] false n) : Leads B k i e w := by
  obtain ⟨gone,to,ends,nums,ints,isNum,ok,dead,edges⟩ := h
  have out : ∀ g ρ s, AtCore (B.M.cx k) g ρ s (judgeAfter (B.M.cx k) i w).f → Settled g ρ s → Ku.Cover.Out ρ s n :=
    fun g ρ s ha settled => num_out (w := {f := (judgeAfter (B.M.cx k) i w).f}) ha settled isNum ok
  refine ⟨gone,dead,?_,?_,?_,?_⟩
  · intro ρ g s ha settled l all m hm
    rw [hb] at hm; cases hm
    exact out g ρ s ha settled
  · intro ρ g st j s t ha settled hp ht
    obtain ⟨h1,h2,fine⟩ := numOk_use ha n isNum
    rcases out g ρ st ha settled with e1 | ⟨v,s',same,e1,hn⟩
    · have ee : Ku.Event.Revised.pick e ρ st = .stop := by
        have := numOk_known isNum
        cases n <;> simp_all [Ku.Event.Revised.pick,bind,Got.bind]
      rw [ee] at hp; cases hp
    · rw [pick_when_eval hb (numOk_known isNum) e1] at hp
      cases hp
      obtain ⟨ν,hν,hh⟩ := ha.cov.nums
      have hv := hn ν hν (int_counts ha ints ν)
      have hyes : decide (v ≠ 0) = ((if v = 0 then 1 else 0 : Nat) == 0) := by
        by_cases h : v = 0 <;> simp [h]
      obtain ⟨sn,hsn,hnew⟩ := Num.learn_right n _ _ v hh fine hv hyes
      refine ⟨{(judgeAfter (B.M.cx k) i w).f with nums := sn},?_,same.cov {ha.cov with nums := ⟨ν,hν,hnew⟩}⟩
      rw [goes_when_empty hj ends nums,to]
      apply List.mem_filterMap.mpr
      have lt := (List.getElem?_eq_some_iff.mp ht).1
      refine ⟨((if v = 0 then 1 else 0),t),List.mem_mapIdx.mpr ⟨_,lt,?_⟩,?_⟩
      · simp [← (List.getElem?_eq_some_iff.mp ht).2]
      · simp [hsn]
  · intro t f hm
    obtain ⟨h1,h2,h3⟩ := edges _ hm
    dsimp only at h1 h2 h3
    rw [h1]
    exact ⟨h2,h3,fun _ hx => by cases hx⟩
  · intro t f hm; exact (edges _ hm).1

/-- `x := e`, cut to the type, for the first time or again. -/
abbrev DefNum (B : ScopedBoundary) (fn : Fun) (k i : Nat) (e : Base.Ev) (w : W) (x : Nat) (lo hi : Int) (a : NumE) : Prop :=
  let c := B.M.cx k
  let ex := (c.f.evs.getD i default).extra
  let ps := [Part.num (.cut lo hi a)]
  let p := defPrepare c x ex ps c (reset w i)
  let w2 := (gets x p.1 c p.2).2
  let tail := (defTail c x .same ps w.f.nums c w2).2
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧
  SameNum (B.M.S.ty k x) (handTy c x) ∧ (handTy c x).int = true ∧ arenaTy c.D (handTy c x) = false ∧
  metadataRaw c x ps (defPartsJ ex (defPtr c x) ps c (reset w i)).2 = false ∧
  Shape.make B.M.S k (B.M.S.ty k x) .same ps = true ∧
  Ok c (defPartJ ex (defPtr c x) (.num (.cut lo hi a)) c (reset w i)).2 ∧
  Ok c p.2 ∧ (assignSiteCheck c.f fn e (B.M.dead k i) p.2.f = true ∧ arenaNamesCheck p.2.f = true) ∧
  Ok c w2 ∧ Ok c (cleanJ [] c tail).2 ∧
  carriesMarks x p.2.f w2.f = true ∧ carriesNums x (.range lo hi) p.2.f.nums w2.f.nums = true ∧
  tail.f.nums = Num.give (fullOf c.f.types) w.f.nums (.var x) (.cut lo hi a) ∧
  ((fullOf c.f.types (.var x)).all fun f => decide (f.1 ≤ lo ∧ hi ≤ f.2)) = true ∧
  IntFun c ∧ numOk c w.f (.cut lo hi a) = true ∧ Ok c (num (.cut lo hi a) c (reset w i)).2

theorem make_num {st s : St} {ρ : Env} {e : NumE} {vs : List Val} (h : makes st ρ [.num e] = .ok (vs,s)) :
    ∃ n, e.eval st ρ = .ok (n,s) ∧ vs = [.int n] := by
  simp only [makes,bind] at h
  obtain ⟨⟨v,s1⟩,h1,h⟩ := Got.bind_ok h
  rw [part_num_machine] at h1
  obtain ⟨⟨n,s2⟩,h2,h1⟩ := Got.bind_ok h1
  cases h1
  cases h
  exact ⟨n,h2,rfl⟩

theorem cut_range {lo hi x : Int} (h : lo ≤ hi) : lo ≤ lo + (x - lo) % (hi - lo + 1) ∧ lo + (x - lo) % (hi - lo + 1) ≤ hi := by
  have h1 := Int.emod_nonneg (x - lo) (b := hi - lo + 1) (by omega)
  have h2 := Int.emod_lt_of_pos (x - lo) (b := hi - lo + 1) (by omega)
  omega

theorem IntSet.numOf (h : IntSet g g' ρ ρ' st s x n) (old : Ku.Cover.numOf ρ st ν) : Ku.Cover.numOf ρ' s (Num.upd ν (.var x) n) := by
  refine ⟨?_,?_⟩
  · intro y m hv
    by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv; simp [Num.upd]
    · have e1 : Num.Key.var y ≠ .var x := by simpa using e
      simp only [Num.upd,e1,ite_false]; exact old.1 y m (h.var y _ e hv)
  · intro y o w wr i m b node hv
    by_cases e : y = x
    · subst e; rw [h.self] at hv; cases hv
    · simp only [Num.upd,reduceCtorEq,ite_false]; exact old.2 y o w wr i m b node (h.var y _ e hv)

theorem def_num_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {x : Nat} {lo hi : Int} {a : NumE}
    (q : Quiet B) (apart : ∀ g ρ, B.entry k g ρ → ApartEntry (B.M.cx k) g)
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .def_ x .same [.num (.cut lo hi a)])
    (hj : ((B.M.cx k).f.evs.getD i default).what = .def_ x .same [.num (.cut lo hi a)])
    (fact : w.f = B.M.F k i) (next : Leads B k i e w) (h : DefNum B fn k i e w x lo hi a) :
    ∀ rest, B.inv.does rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      Nonempty (DefSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g live ent
  obtain ⟨pend,gone,world0,int,plain,meta_,shape,okPart,okPrep,check,okGets,okClean,marks,nums,tailNums,full,ints,isNum,okNum⟩ := h
  have world := world0.eq
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    have := live.1; rw [pend] at this; rw [fact]; exact this
  have hg : e.gone = [] := next.gone
  have val : ∀ {vs s}, makes st ρ [.num (.cut lo hi a)] = .ok (vs,s) → ∃ n, vs = [.int n] ∧ Same st s ∧ lo ≤ n ∧ n ≤ hi ∧
      ∀ ν, numOf ρ st ν → Counts ρ st ν → Num.Ev ν (.cut lo hi a) n := by
    intro vs s hm
    obtain ⟨n,h1,h2⟩ := make_num hm
    rcases num_out (w := reset w i) ha live.2.1.settled isNum okNum with e1 | ⟨m,s1,same,e1,hn⟩
    · rw [e1] at h1; cases h1
    · rw [e1] at h1; cases h1
      obtain ⟨ν,hν,_⟩ := ha.cov.nums
      obtain ⟨y,_,ey⟩ := hn ν hν (int_counts ha ints ν)
      have hlo : lo ≤ hi := by
        simp only [numOk,Bool.and_eq_true,decide_eq_true_eq] at isNum; exact isNum.1
      exact ⟨n,h2,same,ey ▸ (cut_range hlo).1,ey ▸ (cut_range hlo).2,hn⟩
  refine ⟨.ordinaryDef {
    fn, e, x, how := .same, ps := [.num (.cut lo hi a)], fact, pending := pend, hf, he, hw, hj, gone := by rw [hg]; exact gone
    ordinary := trivial, world := by rw [live.2.1.world]; exact world, metaReady := meta_, shape
    rules := .cons ?_ .nil
    okParts := ⟨okPart,trivial⟩, prepare := okPrep, scalarSource := fun _ _ => .inl ⟨_,rfl⟩
    assign := ?_, check, okGets, numbers := ?_, okClean := by rw [hg]; exact okClean
    clean := fun g' s ρ' => by rw [hg]; exact clean_none q ih
    dead := next.dead, guard := next.guard, selected := next.selected, facts := next.facts, next := next.next }⟩
  · intro g st l _ ha live carry ok
    obtain ⟨h1,h2,_⟩ := numOk_use ha _ isNum
    exact Ku.Event.Safe.map (part_num_core (P := fun p => .to ∉ p.way) ha live carry there_core_no_to h1 live.settled h2
      (.inl (by rw [world]; exact int)) ok) fun (v,s) h => ⟨g,.refl g,h⟩
  · intro g' vs v s grown hm hb
    obtain ⟨n,rfl,same,h1,h2,_⟩ := val hm
    cases hb
    intro p ha' live'
    exact assign_int ha' live' plain (apart g' ρ (B.grow grown ent)) (.range lo hi) ⟨h1,h2⟩ marks nums
  · intro vs s v s' ρ' hm hb hs
    obtain ⟨n,rfl,same,h1,h2,hn⟩ := val hm
    cases hb
    obtain ⟨g',step⟩ := set_int (ha.same same).typ (live.2.1.same same) plain hs
    obtain ⟨ν,hν,hh⟩ := (ha.same same).cov.nums
    have hν0 : numOf ρ st ν := by
      obtain ⟨a1,a2⟩ := hν
      exact ⟨fun y m hv => a1 y m (same.var.trans hv),fun y o w wr i m b node hv => a2 y o w wr i m b node (same.var.trans hv)⟩
    refine ⟨_,step.numOf hν,?_⟩
    show Num.Holds (defTail (B.M.cx k) x .same [.num (.cut lo hi a)] w.f.nums (B.M.cx k) _).2.f.nums _
    rw [tailNums]
    refine Num.give_right hh (numOk_use ha _ isNum).2.2 (hn ν hν0 (int_counts ha ints ν)) fun f hf => ?_
    rw [hf] at full
    have := of_decide_eq_true full
    omega

/-- `join`, `either`, `head`, `out`, `point`: nothing is done, a way is chosen. -/
theorem control_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W}
    (q : Quiet B) (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (control : plainControl e.what = true)
    (matching : ((B.M.cx k).f.evs.getD i default).what = e.what) (fact : w.f = B.M.F k i) (next : Leads B k i e w)
    (pend : B.M.pending k i = none) (gone : (B.M.cx k).f.gone.map (·.getD i []) = some [])
    (ok : Ok (B.M.cx k) ((cleanJ [] (B.M.cx k)) (reset w i)).2) :
    ∀ rest, B.inv.does rest → ∀ ρ st g, Nonempty (ControlSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g
  have hg := next.gone
  exact ⟨{fn, e, hf, he, control, matching, gone := by rw [hg]; exact gone, fact, pending := pend, ok := by rw [hg]; exact ok
          clean := by rw [hg]; exact clean_none q ih
          dead := next.dead, guard := next.guard ρ, selected := next.selected ρ, facts := next.facts, next := next.next}⟩

/-- The end of a block, or of a turn of a loop, in which nothing began. -/
theorem end_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W}
    (q : Quiet B) (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (matching : (e.what = .end_ [] ∧ ((B.M.cx k).f.evs.getD i default).what = .end_ []) ∨
      (e.what = .turn [] ∧ ((B.M.cx k).f.evs.getD i default).what = .turn []) ∨
      (e.what = .fail [] ∧ ((B.M.cx k).f.evs.getD i default).what = .fail [])) (fact : w.f = B.M.F k i) (next : Leads B k i e w)
    (pend : B.M.pending k i = none) (gone : (B.M.cx k).f.gone.map (·.getD i []) = some [])
    (ok : Ok (B.M.cx k) ((cleanJ [] (B.M.cx k)) (reset w i)).2) (okEnd : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)) :
    ∀ rest, B.inv.does rest → ∀ ρ st g, Nonempty (EndSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g
  have hg := next.gone
  exact ⟨{fn, e, l := [], hf, he, matching, gone := by rw [hg]; exact gone, fact, pending := pend, ok := by rw [hg]; exact ok, okEnd
          clean := by rw [hg]; exact clean_none q ih
          rules := fun _ _ _ _ _ _ _ => trivial, local_ := fun _ _ _ h => by cases h
          dead := by rw [List.append_nil]; exact next.dead
          guard := next.guard ρ, selected := next.selected ρ, facts := next.facts, next := next.next}⟩

#print axioms def_int_site
#print axioms put_int_site
#print axioms ret_int_site
#print axioms WhenNext.leads
#print axioms def_num_site
#print axioms control_site
#print axioms end_site
end Ku.Event.Revised
