import Ku.EventCarry
import Ku.EventRet
import Ku.EventCallBody
import Ku.EventEnds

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

theorem ret_hand_prefix {pr : Prog} {k : Nat} {c : Cx} {g : Call}
    {ρ : Env} {st : St} {w : W} {x : Option Nat}
    (h : Before c g ρ st w) (rules : ∀ y, x = some y → RetHandRule pr k c g ρ st w y) :
    Safe (retHand pr k ρ st x) fun (v,s) =>
      Cov g ρ s (retReadW c w x).f ∧ RetPayload g ρ s v (retResult c w x) := by
  cases x with
  | none => exact ⟨h.cov,rfl⟩
  | some y =>
    let r := rules y rfl
    have hh := hand_general h r.full r.agree r.ok r.move
    cases he : st.hand ρ y (pr.solo k y) with
    | bad z => rw [he] at hh; exact hh.elim
    | stop => simp [retHand,he,Safe]
    | ok pair =>
      obtain ⟨v,s⟩ := pair
      rw [he] at hh
      obtain ⟨hc,hsaid,hfull,hfit⟩ := hh
      have hr : retReadW c w (some y) = (used y c (hand y c w).2).2 := rfl
      have hv : retResult c w (some y) = some ((hand y c w).1,handTy c y) := rfl
      change Safe (st.hand ρ y (pr.solo k y)) _
      rw [he]
      exact ⟨by rw [hr]; exact used_cov hc (r.numbers v s he),
        by rw [hv]; exact ⟨hsaid,hfit,hfull⟩⟩

def retCleanW (c : Cx) (w : W) (x : Option Nat) (gone : List (Nat × Bool)) : W :=
  (retCleanJ (retResult c w x) gone c (retReadW c w x)).2

/-- G/H/I: recursive cleanup with a value held on the way out. The returned
value is described by the actual judge's retResult; a destructor or arena
operation must not silently invalidate it. This concerns only .vars. -/
def RetCleanRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (x : Option Nat) (gone : List (Nat × Bool)) (rest : Rest) (v : Val) : Prop :=
  Cov g ρ st (retReadW c w x).f → RetPayload g ρ st v (retResult c w x) →
  Ok c (retCleanW c w x gone) →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Cov g' ρ s (retCleanW c w x gone).f ∧ RetPayload g' ρ s v (retResult c w x)

/-- G/H/I: the caller-facing postcondition after closing the frame.
The actual return summary retTailJ must be accepted and the transported
value must be good after cleanup. The machine operation Env.ends is
total; this interface concerns the meaning of the returned pair rather
than proving a return event does not fail. -/
def RetPostRule (c : Cx) (g : Call) (ρ : Env) (s : St)
    (w : W) (x : Option Nat) (gone : List (Nat × Bool)) (mine : List Nat)
    (v : Val) (Q : Val × St → Prop) : Prop :=
  Cov g ρ s (retCleanW c w x gone).f →
  RetPayload g ρ s v (retResult c w x) →
  Ok c (retTailJ (retResult c w x) c (retCleanW c w x gone)).2 →
  Q (v,ρ.ends s mine)

/-- Actual ret: hand/used, recursive cleanup while holding the result,
then total Env.ends, with the caller-facing postcondition from G. -/
theorem event_ret {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {x : Option Nat}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret x) (h : Before c g ρ st w)
    (handRule : ∀ y, x = some y → RetHandRule pr k c g ρ st w y)
    (okClean : Ok c (retCleanW c w x e.gone))
    (okTail : Ok c (retTailJ (retResult c w x) c (retCleanW c w x e.gone)).2)
    (clean : ∀ v s, RetCleanRule c g ρ s w x e.gone rest v)
    (post : ∀ g' v s, RetPostRule c g' ρ s w x e.gone fn.mine v Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [ret_machine hf he hw]
  have hsafe : Safe ((retHand pr k ρ st x).bind fun (v,s) =>
      (rest (.vars e.gone ρ) s).bind fun (_,s) => .ok (v,ρ.ends s fn.mine)) Q := by
    refine Safe.bind (ret_hand_prefix h handRule) fun (v,s) _ ⟨hc,hv⟩ => ?_
    exact Safe.bind (clean v s hc hv okClean) fun (_,s') _ ⟨g',hc',hv'⟩ =>
      post g' v s' hc' hv' okTail
  cases x <;> exact hsafe

#print axioms event_ret
#print axioms ret_judge
#print axioms used_fact
#print axioms used_cov
#print axioms ret_hand_prefix
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem ret_hand_at {pr : Prog} {k : Nat} {c : Cx} {g : Call}
    {ρ : Env} {st : St} {w : W} {x : Option Nat}
    (h : At c g ρ st w.f) (rules : ∀ y, x = some y → RetHandRule pr k c g ρ st w y)
    (state : ∀ y, x = some y → ∀ v s, st.hand ρ y (pr.solo k y) = .ok (v,s) → Typ c g ρ s ∧ Tab c g ρ s) :
    Safe (retHand pr k ρ st x) fun (v,s) =>
      At c g ρ s (retReadW c w x).f ∧ RetPayload g ρ s v (retResult c w x) := by
  have hs := ret_hand_prefix ⟨h.cov,h.typ,h.tab⟩ rules
  cases x with
  | none => exact ⟨h,rfl⟩
  | some y =>
    cases he : retHand pr k ρ st (some y) with
    | bad z => rw [he] at hs; exact hs.elim
    | stop => trivial
    | ok a =>
      obtain ⟨v,s⟩ := a
      rw [he] at hs
      obtain ⟨ht,hb⟩ := state y rfl v s he
      exact ⟨⟨hs.1,ht,hb⟩,hs.2⟩

theorem ret_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Option Nat}
    (hj : (c.f.evs.getD i default).what = .ret x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (retTailJ (retResult c (reset w i) x) c (retCleanW c (reset w i) x e.gone)).2 := by
  unfold judgeAfter reset
  rw [gone,ret_judge hj]
  rfl

theorem event_ret {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {x : Option Nat}
    {c : Cx} {g : Call} {w w0 : W} {M : Form}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .ret x) (h : At c g ρ st w0.f)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .ret x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (handRule : ∀ y, x = some y → RetHandRule pr k c g ρ st w0 y)
    (state : ∀ y, x = some y → ∀ v s, st.hand ρ y (pr.solo k y) = .ok (v,s) → Typ c g ρ s ∧ Tab c g ρ s)
    (okClean : Ok c (retCleanW c w0 x e.gone))
    (okTail : Ok c (judgeAfter c i w))
    (clean : ∀ v s, CarryCleanRule c rest g ρ s e.gone (retReadW c w0 x).f
       (retCleanW c w0 x e.gone) (fun g' s' => RetPayload g' ρ s' v (retResult c w0 x)))
    (post : ∀ g' v s, At c g' ρ s (retCleanW c w0 x e.gone).f →
      RetPayload g' ρ s v (retResult c w0 x) → Ok c (retTailJ (retResult c w0 x) c (retCleanW c w0 x e.gone)).2 →
      M.Ret k g' v (ρ.ends s fn.mine)) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [ret_machine hf he hw]
  have hsafe : Safe ((retHand pr k ρ st x).bind fun (v,s) =>
      (rest (.vars e.gone ρ) s).bind fun (_,s) => .ok (v,ρ.ends s fn.mine)) (fun (v,s) => M.Ret k g v s) := by
    refine Safe.bind (ret_hand_at h handRule state) fun (v,s) _ ⟨hc,hv⟩ => ?_
    exact Safe.bind (clean v s hc hv okClean) fun (_,s') _ ⟨g',hg,hc',hv'⟩ =>
      M.ret hg (post g' v s' hc' hv' ((ret_after hj gone) ▸ okTail))
  cases x <;> exact hsafe
#print axioms ret_hand_at
#print axioms ret_after
#print axioms event_ret
end Ku.Event.Revised
