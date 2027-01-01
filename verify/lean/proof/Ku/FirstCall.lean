import Ku.FirstOpenTaken
import Ku.FirstPut

/-! # `drop`, `ret` and `call` of an accepted program

What is done here is what the one who calls, or comes back, hands over, and where the result goes. That what is called does as its summary says, and that what has
an owner is let go of as the judge says, is G's: `CallOk`, `RetOk`, `DropOk`. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {d : List Nat}

/-- What is handed over, one after the other: `L` is where what was handed over before leads. -/
def argsFit (c : Cx) : List Nat → W → List Loan → Bool
  | [],_,_ => true
  | x :: l,w,L =>
    let h := hand x c w
    (!c.D.own (handTy c x) || moveFit c w x && L.all (·.loc != .var x)) && argsFit c l h.2 (L ++ h.1.v.loans)

def argsWhy (c : Cx) : List Nat → W → List Loan → List String
  | [],_,_ => []
  | x :: l,w,L =>
    let h := hand x c w
    (if c.D.own (handTy c x) && !moveFit c w x then ["moved"] else []) ++ (if c.D.own (handTy c x) && !L.all (·.loc != .var x) then ["leads there"] else []) ++ argsWhy c l h.2 (L ++ h.1.v.loans)

theorem args_rules {own : Nat → Bool} (agree : ∀ x, own x = c.D.own (handTy c x)) {l : List Nat} {w : W} {L : List Loan} {st : St} {ps : List Payload}
    (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (ok : Ok c (argsRun c l w).2) (in_ : ∀ p ∈ ps, ∀ q ∈ p.got.v.loans, q ∈ L) (fit : argsFit c l w L = true) :
    ArgsLiveRules c g ρ own l st w ps := by
  induction l generalizing w L st ps with
  | nil => trivial
  | cons x l ih =>
    simp only [argsFit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at fit
    obtain ⟨f1,f2⟩ := fit
    rw [argsRun_cons] at ok
    have okH : Ok c (hand x c w).2 := argsRun_mono l _ ok
    have both : own x = true → moveFit c w x = true ∧ L.all (·.loc != .var x) = true := fun e => by
      rw [agree x] at e; exact f1.resolve_left (by rw [e]; simp)
    have move : own x = true → HandMoveRule c g ρ st w x := fun e => move_rule ha live (both e).1
    refine ⟨⟨agree x,move,fun e p hp q hq e' => ?_⟩,fun v s hh => ?_⟩
    · have := List.all_eq_true.mp (both e).2 q (in_ p hp q hq)
      rw [e'] at this; simp at this
    · have run := hand_live_core ha live (agree x) okH move
      rw [hh] at run
      refine ih (L := L ++ (hand x c w).1.v.loans) run.1 run.2.1 ok ?_ f2
      intro p hp q hq
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (in_ p hp q hq)
      · cases List.mem_singleton.mp hp; exact List.mem_append_right _ hq

theorem used_numbers {st : St} {w : W} {x : Nat} (cov : Cov g ρ st w.f) : UsedNumbers c g ρ st w x := by
  obtain ⟨ν,h1,h2⟩ := cov.nums
  refine ⟨ν,h1,?_⟩
  rw [used_fact]
  dsimp only
  split
  · exact lose_right h2
  · exact h2
end

section
variable (p : Loaded) (C : Cert)

def dropFit (k i x : Nat) : Bool := leaves p C k i ((Ku.Judge.clean x true (cx p C k)) (start C k i)).2

def retFit (k i : Nat) (x : Option Nat) : Bool :=
  let c := cx p C k
  let w := start C k i
  (match x with
    | some y => (w.f.vs.getD y {}).has == .full && (!c.D.own (handTy c y) || moveFit c w y) && decide (Ok c (hand y c w).2)
    | none => true) &&
  decide (Ok c (retCleanW c w x (mev p C k i).gone))

def callConds (k i r : Nat) (f : Who) (args : List Nat) : List (String × Bool) :=
  let c := cx p C k
  let w := start C k i
  let called := callCleared c w f args
  let stored := callStored c w f args r
  [("args", decide (Ok c (argsRun c args w).2)), ("handed", argsFit c args w []), ("who", match f with | .fn j => (functionScope p).contains j | _ => false),
   ("stored", !callComes c w f args || decide (Ok c stored)), ("cleaned", !callComes c w f args || decide (Ok c (cleanJ (mev p C k i).gone c stored).2))] ++
  boundConds c (mfun p C k) (mev p C k i) (dead C k i) (r + 1) r .new (callG c w f args).v called stored

def callFit (k i r : Nat) (f : Who) (args : List Nat) : Bool := (callConds p C k i r f args).all (·.2)
end

section
variable (p : Loaded) (C : Cert) (G : Calls)

/-- G: what is let go of by name is let go of as the judge says. It is the same as for what ends. -/
def DropOk : Prop := ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g w x, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .drop x →
  DropCoreRule (S p) (cx p C k) k rest g ρ st w x (dead C k i)

/-- G: the function comes back. What ends is let go of, with the result in hand; and then who called has what it was promised. -/
structure RetOk : Prop where
  clean : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g w x v, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .ret x →
    RetCoreCleanRule (S p) (cx p C k) k rest g ρ st w x (mev p C k i).gone v (dead C k i)
  post : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g x, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .ret x →
    ∀ g' v s0 z s, Grown g g' → retHand (pr p C) k ρ st x = .ok (v,s0) → rest (.vars (mev p C k i).gone ρ) s0 = .ok (z,s) →
      RetCoreFrameRule (B p C G).M.toForm k g' ρ s (start C k i) x (mev p C k i).gone (mfun p C k).mine (dead C k i) v

/-- G: what is called does as its summary says, and leaves the names of the one who calls alone. -/
structure CallOk : Prop where
  rule : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g r f args, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .call r f args →
    ScopedCallCoreRule (functionScope p) (S p) (cx p C k) g k ρ st (start C k i) rest ((pr p C).solo k) f args r (dead C k i)
  frame : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g r f args, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .call r f args →
    ∀ vs s j vars, args.foldlM (argE ((pr p C).solo k) ρ) ([],st) = .ok (vs,s) → whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars
  /-- a number that comes back is one that somebody has set -/
  ready : ∀ rest, (B p C G).inv.does rest → G.also rest → ∀ k i ρ st g r f args, Reached p C k i → G.entry k g ρ → (mev p C k i).what = .call r f args →
    ∀ g' vs s0 j vars v s, Grown g g' → args.foldlM (argE ((pr p C).solo k) ρ) ([],st) = .ok (vs,s0) → whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      Called (cx p C k) g' ρ s (start C k i) f args r v → ScalarReady (handTy (cx p C k) r) v
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

theorem drop_sites (a : accepts p C = true) (clean : CleanOk p C G) (drops : DropOk p C G) (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ x, (mev p C k i).what = .drop x → dropFit p C k i x = true) :
    EventSites (B p C G) (pr p C) .drop (DropSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,hw⟩ : ∃ x, (mev p C k i).what = .drop x := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,rfl⟩
  have l := leaves_ok (fit k i h.r x hw)
  exact ⟨_,⟨{ toSiteOn := h.on a (way k i h.r (by simp [hw])), x, hw, hjNode := hw, ok := l.1, hj := l.2
              one := drops rest h.ih h.also k i ρ st g _ x h.r h.ent hw
              clean := fun g' s gr => clean rest h.ih h.also k i ρ s g' _ h.r (G.grow gr h.ent) }⟩⟩

theorem ret_sites (a : accepts p C = true) (rets : RetOk p C G)
    (fit : ∀ k i, Reached p C k i → ∀ x, (mev p C k i).what = .ret x → retFit p C k i x = true) :
    EventSites (B p C G) (pr p C) .ret (RetSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,hw⟩ : ∃ x, (mev p C k i).what = .ret x := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,rfl⟩
  have f := fit k i h.r x hw
  simp only [retFit,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨f1,okC⟩ := f
  have agree := solo_own p C (fun_ok a h.r.fun_).1
  have hand_ : ∀ y, x = some y → RetHandRule (pr p C) k (cx p C k) g ρ st (start C k i) y := by
    rintro y rfl
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at f1
    obtain ⟨⟨full,own⟩,ok⟩ := f1
    have move : (pr p C).solo k y = true → HandMoveRule (cx p C k) g ρ st (start C k i) y := fun e =>
      move_rule h.core h.lives (own.resolve_left (by rw [← agree y,e]; simp))
    refine ⟨full,agree y,move,ok,fun v s hh => ?_⟩
    have run := hand_live_core (w := start C k i) h.core h.lives (agree y) ok move
    rw [hh] at run
    exact used_numbers run.1.cov
  exact ⟨at_ C k i,⟨{ toSiteBase := (siteStep a h.r).toSiteBase, x, hw, hj := hw, pending := rfl, handRule := hand_, okClean := okC, okTail := after_ok a h.r
                      clean := fun v s _ => rets.clean rest h.ih h.also k i ρ s g _ x v h.r h.ent hw
                      post := rets.post rest h.ih h.also k i ρ st g x h.r h.ent hw }⟩⟩

theorem call_sites (a : accepts p C = true) (clean : CleanOk p C G) (calls : CallOk p C G)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ r f args, (mev p C k i).what = .call r f args → callFit p C k i r f args = true) :
    EventSites (B p C G) (pr p C) .call (CallSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨r,f,args,hw⟩ : ∃ r f args, (mev p C k i).what = .call r f args := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,_,rfl⟩
  have c := fit k i h.r r f args hw
  simp only [callFit,callConds,List.all_append,Bool.and_eq_true] at c
  obtain ⟨c1,c2⟩ := c
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at c1
  obtain ⟨okA,handed,who,okS,okC⟩ := c1
  have c3 := c2
  simp only [boundConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at c3
  obtain ⟨_,⟨⟨_,site⟩,names⟩,_,mark,loans,_⟩ := c3
  have w' := way k i h.r (by simp [hw])
  have world : g.S.ty k r = handTy (cx p C k) r := by rw [h.lives.world]; rfl
  cases f with
  | val x => cases who
  | fn j =>
  exact ⟨at_ C k i,⟨{
    toSiteBind := ⟨siteStep a h.r,fun _ ht y hy => dead_edges' (G := G) a h.r (by simp [hw,noBegin]) _ ht y hy, way_guard w',way_selected w'⟩
    r, f := .fn j, args, hw, hj := hw, world, okArgs := okA
    argRules := args_rules (L := []) (solo_own p C (fun_ok a h.r.fun_).1) (w := start C k i) h.core h.lives okA (by simp) handed
    whoType := trivial
    callRule := calls.rule rest h.ih h.also k i ρ st g r _ args h.r h.ent hw
    scopeCheck := who
    frame := calls.frame rest h.ih h.also k i ρ st g r _ args h.r h.ent hw
    assign := fun g' vs s0 j' vars v s gr h1 h2 h3 ha live called => by
      have near' := near k g' ρ (G.grow gr h.ent)
      exact bound_after (q := .new) ha live near' (bland_of ha.typ near' called.fits called.said called.full mark loans)
        (calls.ready rest h.ih h.also k i ρ st g r _ args h.r h.ent hw g' vs s0 j' vars v s gr h1 h2 h3 called) called.fits (fun _ _ _ e => by cases e) c2
    check := ⟨site,names⟩
    ready := fun g' vs s0 j' vars v s gr h1 h2 h3 _ live called => by
      rw [show g'.S.ty k r = handTy (cx p C k) r by rw [live.world]; rfl]
      exact calls.ready rest h.ih h.also k i ρ st g r _ args h.r h.ent hw g' vs s0 j' vars v s gr h1 h2 h3 called
    okGets := fun e => okS.resolve_left (by rw [show callComes (cx p C k) (start C k i) (.fn j) args = true from e]; simp)
    okClean := fun e => okC.resolve_left (by rw [show callComes (cx p C k) (start C k i) (.fn j) args = true from e]; simp)
    clean := fun g' s ρ' gr env => clean rest h.ih h.also k i ρ' s g' _ h.r (env_entry a env_ h.r env (G.grow gr h.ent)) }⟩⟩
end
end Ku.First
