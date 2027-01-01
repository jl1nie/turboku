import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventLiveEnd
import Ku.EventPastHand

/-! # `ret`: a function comes back -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ret_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {x : Option Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← match x with | some x => st.hand ρ x (pr.solo k x) | _ => .ok (.int 0, st)
      let (_, s) ← rest (.vars e.gone ρ) s
      .ok (v, ρ.ends s fn.mine)) := by
  rw [step_ev hf he]
  simp only [evE, hw, hf, Option.elim]
  rfl

end Ku.Event
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def retHandJ (x : Option Nat) : J (Option (Ku.Judge.Got × Ty)) :=
  match x with
  | some x => do let G ← hand x; used x; pure (some (G, ← ty x))
  | none => pure none

/-- The actual cleanUp with a value held in transit, as used by ret. -/
def retCleanJ (result : Option (Ku.Judge.Got × Ty)) (l : List (Nat × Bool)) : J Unit := do
  let G := result.map (·.1)
  modify fun w => { w with gone := l }
  if let some G := G then modify fun w => { w with held := [G.v] }
  l.forM fun (x,m) => Ku.Judge.clean x m
  modify fun w => { w with held := [] }
  if let some G := G then stands G

/-- The final judge checks and summary of a return. The G/H contract
uses this exact summary, rather than the local frame as a caller frame. -/
def retTailJ (g : Option (Ku.Judge.Got × Ty)) : J Unit := do
  let c ← read
  let me := (List.range c.f.types.size).filter fun x => c.f.mine.getD x true
  for x in me do if (← vf x).has != .none && !(← vf x).free then if ← isOwned (← ty x) then err s!"R2 {x} is not cleaned up at the return"
  for (_, v) in (← get).f.outs do if let .bad w := v.has then err s!"{w} (what the caller has)"
  for x in c.f.caught do if let .bad w := (← vf x).has then err s!"{w} ({x}, outside)"
  for m in (← get).f.marks do if isClass m.var then for l in m.young do if !(← mine l) then
    let mixed := (← get).mixed
    tell fun s => { s with made := un s.made [(some l, m.arenas)], olds := if mixed then un s.olds [l] else s.olds }
  for x in c.f.params ++ c.f.caught do for m in (← get).f.marks do
    let there : List Loc := (if m.var == BEHIND x then [.out x 1] else []) ++ if m.var == x && c.f.caught.contains x then [.var x] else []
    for l in there do for p in m.of do if p != x then tell fun s => { s with puts := un s.puts [(l, p)] }
  let last := (← get).f.last
  let f := (← get).f
  let w ← get
  let sum : Sum := { comes := true, sets := f.fresh, leaves := f.stale }
  MonadStateOf.set { w with sum := { w.sum with sets := (w.sum.join sum).sets, leaves := un w.sum.leaves sum.leaves } }
  tell fun s => { s with comes := true, last := un s.last last, idle := s.idle || last.isEmpty }
  if let some (g, t) := g then
    discard <| deep g.v.loans
    for l in g.v.loans do if let .var x := l.loc then if ← mine l.loc then err s!"R7 the result leads to {x}"
    let D := c.D
    let nodes := shares D t || views D t
    let touched := (← get).sum.touch
    let mixed := (← get).mixed
    let from_ : List Loc := if nodes && (!g.sure.contains START || mixed) then
        (c.f.params ++ c.f.caught).filterMap (fun x => let t := c.f.types.getD x .void; if shares D t || views D t then some (.out x 1) else none)
        ++ touched.filter (fun | .glob n => (c.t.globs.getD n {}).loans.any (·.loc == .node) | _ => false) ++ [.node]
      else []
    for m in (← get).f.marks do if g.marks.contains m.var then
      tell fun s => { s with keeps := un s.keeps m.of }
      if m.of.isEmpty then tell fun s => { s with mark := some (match s.mark with | none => m.arenas | some n => oneOf n m.arenas) }
    let ms := (← get).f.marks
    let new := if nodes then ms.filterMap fun m => if isClass m.var && g.young.any (fun (n, y) => n == m.var && y) then some (none, m.arenas) else none else []
    g.v.loans.forM fun m => passed m.loc
    tell fun s => { s with res := { (s.res.join g.v) with has := .full }, from_ := un s.from_ from_, older := s.older || nodes && !g.sure.contains START, made := un s.made new }

theorem ret_judge {node : Ku.Mean.Node} {x : Option Nat}
    (h : node.what = .ret x) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = (do
      let result ← retHandJ x
      retCleanJ result gone
      retTailJ result) := by
  unfold Ku.Judge.does retHandJ retCleanJ retTailJ
  rw [h]
  cases x <;> simp only [bind_assoc,pure_bind] <;> rfl

/-- used only touches numbers. I supplies the new valuation witness. -/
theorem used_fact {c : Cx} {w : W} {x : Nat} :
    ((used x c) w).2.f = {w.f with nums :=
      if x ≥ c.f.names.size && c.nums then w.f.nums.lose x else w.f.nums} := by
  unfold used nums
  by_cases hn : x ≥ c.f.names.size <;> cases hnum : c.nums <;>
    simp [hn,hnum,bind,ReaderT.bind,StateT.bind,read,pure,ReaderT.pure,StateT.pure,
      readThe,MonadReaderOf.read,ReaderT.read,upd,modify,modifyGet,MonadStateOf.modifyGet,
      monadLift,MonadLift.monadLift,StateT.modifyGet]

def UsedNumbers (c : Cx) (_g : Call) (ρ : Env) (st : St) (w : W) (x : Nat) : Prop :=
  ∃ ν, numOf ρ st ν ∧ Num.Holds ((used x c) w).2.f.nums ν

theorem used_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W} {x : Nat}
    (hc : Cov g ρ st w.f) (hn : UsedNumbers c g ρ st w x) :
    Cov g ρ st ((used x c) w).2.f := by
  unfold UsedNumbers at hn
  rw [used_fact] at hn ⊢
  exact {hc with nums := hn}

def RetPayload (g : Call) (ρ : Env) (st : St) (v : Val)
    (result : Option (Ku.Judge.Got × Ty)) : Prop :=
  match result with
  | none => v = .int 0
  | some (G,t) => Said g ρ st v t G.v ∧ Fits g.S false g.T v t ∧ G.v.has = .full

def retHand (pr : Prog) (k : Nat) (ρ : Env) (st : St) (x : Option Nat) : Base.Got (Val × St) :=
  match x with | some x => st.hand ρ x (pr.solo k x) | none => .ok (.int 0,st)

def retReadW (c : Cx) (w : W) (x : Option Nat) : W := (retHandJ x c w).2

def retResult (c : Cx) (w : W) (x : Option Nat) : Option (Ku.Judge.Got × Ty) :=
  (retHandJ x c w).1

structure RetHandRule (pr : Prog) (k : Nat) (c : Cx) (g : Call)
    (ρ : Env) (st : St) (w : W) (x : Nat) : Prop where
  full : (w.f.vs.getD x {}).has = .full
  agree : pr.solo k x = c.D.own (handTy c x)
  move : pr.solo k x = true → HandMoveRule c g ρ st w x
  ok : Ok c (hand x c w).2
  numbers : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      UsedNumbers c g ρ s (hand x c w).2 x

def retCleanW (c : Cx) (w : W) (x : Option Nat) (gone : List (Nat × Bool)) : W :=
  (retCleanJ (retResult c w x) gone c (retReadW c w x)).2

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ret_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Option Nat}
    (hj : (c.f.evs.getD i default).what = .ret x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (retTailJ (retResult c (reset w i) x) c (retCleanW c (reset w i) x e.gone)).2 := by
  unfold judgeAfter reset
  rw [gone,ret_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ret_hand_core {S : World} {pr : Prog} {k : Nat} {c : Cx} {g : Call}
    {ρ : Env} {st : St} {w : W} {x : Option Nat} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (rules : ∀ y, x = some y → RetHandRule pr k c g ρ st w y) :
    Safe (retHand pr k ρ st x) fun (v,s) =>
      AtCore c g ρ s (retReadW c w x).f ∧ Live S g k ρ s d ∧
      RetPayload g ρ s v (retResult c w x) := by
  cases x with
  | none => exact ⟨h,live,rfl⟩
  | some y =>
    let r := rules y rfl
    have hh := hand_live_core h live r.agree r.ok r.move
    cases he : st.hand ρ y (pr.solo k y) with
    | bad z => rw [he] at hh; exact hh.elim
    | stop => simp [retHand,he,Safe]
    | ok pair =>
      obtain ⟨v,s⟩ := pair
      rw [he] at hh
      obtain ⟨ha,hl,hs,hf,ht,hn⟩ := hh
      have hr : retReadW c w (some y) = (used y c (hand y c w).2).2 := rfl
      have hv : retResult c w (some y) = some ((hand y c w).1,handTy c y) := rfl
      change Safe (st.hand ρ y (pr.solo k y)) _
      rw [he]
      refine ⟨?_,hl,?_⟩
      · rw [hr]
        refine ⟨used_cov ha.cov (r.numbers v s he),ha.typ,ha.tab,?_⟩
        intro p hp
        rw [used_fact] at hp
        exact ha.more p hp
      · rw [hv]; exact ⟨hs,ht,hf⟩

/-- G/H cleanup while carrying a returned value. It supplies the actual
frame invariant and carried value, not the caller-facing return result. -/
def RetCoreCleanRule (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (x : Option Nat) (gone : List (Nat × Bool)) (v : Val) (d : List Nat) : Prop :=
  AtCore c g ρ st (retReadW c w x).f → Live S g k ρ st d →
  RetPayload g ρ st v (retResult c w x) → Ok c (retCleanW c w x gone) →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ AtCore c g' ρ s (retCleanW c w x gone).f ∧
      Live S g' k ρ s d ∧ RetPayload g' ρ s v (retResult c w x)

/-- G discharges this contract from the actual return summary and frame
closure. There is no local successor after ret. -/
def RetCoreFrameRule (M : Form) (k : Nat) (g : Call) (ρ : Env) (s : St)
    (w : W) (x : Option Nat) (gone : List (Nat × Bool)) (mine d : List Nat) (v : Val) : Prop :=
  AtCore (M.cx k) g ρ s (retCleanW (M.cx k) w x gone).f →
  Live M.S g k ρ (ρ.ends s mine) (d ++ mine) →
  RetPayload g ρ s v (retResult (M.cx k) w x) →
  Ok (M.cx k) (retTailJ (retResult (M.cx k) w x) (M.cx k)
    (retCleanW (M.cx k) w x gone)).2 →
  M.Ret k g v (ρ.ends s mine)

theorem event_ret_core {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {x : Option Nat}
    {g : Call} {w : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret x) (hj : ((M.cx k).f.evs.getD i default).what = .ret x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (handRule : ∀ y, x = some y → RetHandRule pr k (M.cx k) g ρ st (reset w i) y)
    (okClean : Ok (M.cx k) (retCleanW (M.cx k) (reset w i) x e.gone))
    (okTail : Ok (M.cx k) (judgeAfter (M.cx k) i w))
    (clean : ∀ v s, retHand pr k ρ st x = .ok (v,s) → RetCoreCleanRule M.S (M.cx k) k rest g ρ s (reset w i) x e.gone v (M.dead k i))
    (post : ∀ g' v s0 z s, Grown g g' → retHand pr k ρ st x = .ok (v,s0) → rest (.vars e.gone ρ) s0 = .ok (z,s) → RetCoreFrameRule M k g' ρ s (reset w i) x e.gone fn.mine (M.dead k i) v) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [ret_machine hf he hw]
  have hsafe : Safe ((retHand pr k ρ st x).bind fun (v,s) =>
      (rest (.vars e.gone ρ) s).bind fun (_,s) => .ok (v,ρ.ends s fn.mine))
      (fun (v,s) => M.Ret k g v s) := by
    refine Safe.bind (ret_hand_core (w := reset w i) h live handRule) fun (v,s) actual ⟨ha,hl,hv⟩ => ?_
    exact Safe.bind (clean v s actual ha hl hv okClean) fun (z,s') cleaned ⟨g',hg,ha',hl',hv'⟩ =>
      M.ret hg (post g' v s z s' hg actual cleaned ha' (hl'.ends (l := fn.mine)) hv' ((ret_after hj gone) ▸ okTail))
  cases x <;> exact hsafe

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

structure RetSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Option Nat
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .ret x
  hj : ((B.M.cx k).f.evs.getD i default).what = .ret x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  handRule : ∀ y, x = some y → RetHandRule pr k (B.M.cx k) g ρ st (reset w i) y
  okClean : Ok (B.M.cx k) (retCleanW (B.M.cx k) (reset w i) x e.gone)
  okTail : Ok (B.M.cx k) (judgeAfter (B.M.cx k) i w)
  clean : ∀ v s, retHand pr k ρ st x = .ok (v,s) → RetCoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (reset w i) x e.gone v (B.M.dead k i)
  post : ∀ g' v s0 z s, Grown g g' → retHand pr k ρ st x = .ok (v,s0) → rest (.vars e.gone ρ) s0 = .ok (z,s) → RetCoreFrameRule B.M.toForm k g' ρ s (reset w i) x e.gone fn.mine (B.M.dead k i) v

theorem ret_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .ret (RetSite B pr)) : B.Keeps pr .ret := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  exact event_ret_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.handRule site.okClean site.okTail site.clean site.post

end Ku.Event.Revised
