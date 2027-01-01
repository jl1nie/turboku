import Ku.EventAssignGrow
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventPastHand

/-! # `call`: a function is called -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem call_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call x f args) :
    step pr rest n (.ev k i ρ) st = (do
      let (l, s) ← args.foldlM (argE (pr.solo k) ρ) (([] : List Val), st)
      let (j, vars) ← whoE s ρ f
      let (v, s) ← rest (.call j l vars) s
      let (s, r) ← Base.set s ρ x v
      doneE rest k e s r) := by
  rw [step_ev hf he]
  simp only [evE, hw]

theorem who_value {st : St} {ρ : Env} {x j : Nat} {vars : List (Nat × Nat)}
    (h : st.var ρ x = .ok (.code j vars)) :
    whoE st ρ (.val x) = .ok (j, vars) := by
  simp [whoE, h, bind, Got.bind]

/-- A value on its way to the callee, with the actual Got metadata. -/
structure Payload where
  val : Val
  ty : Ty
  got : Ku.Judge.Got

def PayloadGood (g : Call) (ρ : Env) (st : St) (p : Payload) : Prop :=
  Said g ρ st p.val p.ty p.got.v ∧ Fits g.S false g.T p.val p.ty ∧ p.got.v.has = .full

def PayloadsGood (g : Call) (ρ : Env) (st : St) (ps : List Payload) : Prop :=
  ∀ p ∈ ps, PayloadGood g ρ st p

/-- The successful judge action hand preserves prior Ok. -/
theorem hand_mono {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (hand x c w).2) : Ok c w := by
  have hm := handMeta_ok ok
  have hr : Ok c (handRead c w x) := by
    unfold handMeta at hm
    split at hm
    · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ hm
    · exact hm
  unfold handRead there at hr
  let r := (find ⟨.var x,[]⟩ false c w).1
  let s := (find ⟨.var x,[]⟩ false c w).2
  have htail : Tri c (fun _ => True)
      (do
        r.at_.forM (fun a => do usableAt a.loc; act a .read r.by_)
        pure r)
      fun _ _ => True := by
    exact by_seq (reads_f (F := fun _ => True) fun _ _ _ _ => trivial)
      fun _ => tri_pure fun _ _ => trivial
  exact (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).mono w (htail.mono s hr)

def argsRun (c : Cx) (xs : List Nat) (w : W) : List Ku.Judge.Got × W :=
  (xs.mapM Ku.Judge.hand c) w

theorem argsRun_cons (c : Cx) (x : Nat) (xs : List Nat) (w : W) :
    argsRun c (x::xs) w =
      let (G,w') := hand x c w
      let (Gs,w'') := argsRun c xs w'
      (G::Gs,w'') := by
  unfold argsRun
  rw [List.mapM_cons]
  rfl

theorem argsRun_mono {c : Cx} (xs : List Nat) :
    ∀ w, Ok c (argsRun c xs w).2 → Ok c w := by
  induction xs with
  | nil => intro w h; exact h
  | cons x xs ih =>
    intro w h
    rw [argsRun_cons] at h
    exact hand_mono (ih _ h)

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Each argument is checked in its actual intermediate state, using
the real prefix of transferred payloads. Full follows from Ok. -/
structure ArgLiveEvidence (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (own : Nat → Bool) (ps : List Payload) (x : Nat) : Prop where
  agree : own x = c.D.own (handTy c x)
  move : own x = true → HandMoveRule c g ρ st w x
  frame : own x = true → ∀ p ∈ ps, Off x p.got.v.loans

def ArgsLiveRules (c : Cx) (g : Call) (ρ : Env) (own : Nat → Bool) :
    List Nat → St → W → List Payload → Prop
  | [], _, _, _ => True
  | x::xs, st,w,ps =>
      ArgLiveEvidence c g ρ st w own ps x ∧
      ∀ v s, st.hand ρ x (own x) = .ok (v,s) →
        ArgsLiveRules c g ρ own xs s (hand x c w).2
          (ps ++ [{val := v,ty := handTy c x,got := (hand x c w).1}])

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 200000

/-- Exact judge-side call prefix, parameterized by the continuation.
G/H are responsible for callAll's table/arena effect. -/
def callThen {α : Type} (f : Who) (args : List Nat)
    (tail : (Ku.Judge.Got × Bool) → J α) : J α := do
  let c ← read
  let isClo (x : Nat) : Bool := match c.f.types.getD x .void with | .clo .. => true | _ => false
  let known := (← get).f.nums
  let spans : List (Option Num.Span) := args.map fun a => match c.f.types.getD a .void with
    | .slice .. => (known.spanOf (.len a)).or (some (0, 65535)) | t => if t.int then (known.spanOf (.var a)).or (some t.range) else none
  let gs ← args.mapM hand
  args.forM used
  let via ← match f with | .val x => pure ((← vf x).loans.map fun l => { l with by_ := un l.by_ [x] }) | _ => pure []
  let ks ← match f with
    | .fn k => pure [k]
    | .val x => do
      usable x
      let v ← vf x
      discard <| deep v.loans
      for l in v.loans do if let .out p 1 := l.loc then if isClo p then tell fun s => { s with calls := un s.calls [p] }
      pure v.codes
  if let .fn k := f then match (c.fs.getD k default).prim with
    | .room t =>
      upd fun f => { f with last := if onlyArena c.D t then [(Loc.glob 0, t)] else match gs with | a :: _ => a.v.loans.map fun l => (l.loc, t) | [] => [] }
      let a := (← get).f.last
      tell fun s => { s with last := un s.last a, rooms := un s.rooms a }
    | .back => for a in gs do a.marks.forM back
    | _ => pure ()
  if c.nums then for k in ks do modify fun w => { w with gives := w.gives ++ [(k, (c.fs.getD k default).params.zip spans)] }
  if ks.isEmpty && c.nums && (c.t.given.getD c.me none).isSome then err "R8 nobody knows which function is called here"
  let result ← callAll ks gs via
  tail result

def callTail (r : Nat) (result : Ku.Judge.Got × Bool) (gone : List (Nat × Bool)) : J Unit := do
  let (g, comes) := result
  upd fun f => { f with asked := none }
  if comes then gets r g else setV r {}
  if !comes then modify fun w => { w with ends := true }
  cleanJ gone

theorem call_judge {node : Ku.Mean.Node} {r : Nat} {f : Who} {args : List Nat}
    (h : node.what = .call r f args) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = callThen f args (fun result => callTail r result gone) := by
  unfold Ku.Judge.does callThen callTail cleanJ
  rw [h]
  all_goals rfl

def callHead (f : Who) (args : List Nat) : J (Ku.Judge.Got × Bool) :=
  callThen f args pure

theorem j_bind_ite {α β : Type} (p : Prop) [Decidable p] (a b : J α) (k : α → J β) :
    ((if p then a else b) >>= k) = (if p then a >>= k else b >>= k) := by split <;> rfl

theorem callThen_seq {α : Type} (f : Who) (args : List Nat)
    (tail : (Ku.Judge.Got × Bool) → J α) :
    callThen f args tail = (callHead f args >>= tail) := by
  unfold callHead callThen
  cases f <;> simp only [bind_assoc,j_bind_ite,pure_bind]
  case fn k =>
    congr 1
    funext c
    congr 1
    funext w
    congr 1
    funext gs
    congr 1
    funext u
    cases e : (c.fs.getD k default).prim <;> simp only [bind_assoc,j_bind_ite,pure_bind] <;> rfl

end Ku.Event
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I: an indirect callee is a full variable of function or closure type. -/
def WhoReady (c : Cx) (w : W) (f : Who) : Prop :=
  match f with
  | .fn _ => True
  | .val x => (w.f.vs.getD x {}).has = .full ∧
      ∃ p r, handTy c x = .fn p r ∨ handTy c x = .clo p r

end Ku.Event
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def callW (c : Cx) (w : W) (f : Who) (args : List Nat) : W :=
  (callHead f args c w).2

def callG (c : Cx) (w : W) (f : Who) (args : List Nat) : Ku.Judge.Got :=
  (callHead f args c w).1.1

def callComes (c : Cx) (w : W) (f : Who) (args : List Nat) : Bool :=
  (callHead f args c w).1.2

def callCleared (c : Cx) (w : W) (f : Who) (args : List Nat) : W :=
  let u := callW c w f args
  {u with f := {u.f with asked := none}}

def callStored (c : Cx) (w : W) (f : Who) (args : List Nat) (r : Nat) : W :=
  (gets r (callG c w f args) c (callCleared c w f args)).2

def callFact (c : Cx) (w : W) (f : Who) (args : List Nat) (r : Nat)
    (gone : List (Nat × Bool)) : Fact :=
  (callThen f args (fun result => callTail r result gone) c w).2.f

theorem clear_asked_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (hc : Cov g ρ st f) : Cov g ρ st {f with asked := none} :=
  {hc with asked := trivial}

theorem call_fact_true {c : Cx} {w : W} {f : Who} {args : List Nat} {r : Nat}
    {gone : List (Nat × Bool)} (h : callComes c w f args = true) :
    callFact c w f args r gone = (cleanJ gone c (callStored c w f args r)).2.f := by
  unfold callFact callStored callCleared callW callG callComes at *
  rw [callThen_seq]
  change (callTail r (callHead f args c w).1 gone c (callHead f args c w).2).2.f = _
  generalize he : callHead f args c w = v at *
  obtain ⟨⟨G,comes⟩,s⟩ := v
  simp only at h
  subst comes
  rfl

/-- G: successful execution of the actual recursive callee corresponds
to the judge's callAll summary. The result still has to be installed
by Base.set/Judge.gets and cleaned up, which are proved here in F. -/
structure Called (c : Cx) (g : Call) (ρ : Env) (s : St) (w : W)
    (f : Who) (args : List Nat) (r : Nat) (v : Val) : Prop where
  cov : Cov g ρ s (callW c w f args).f
  said : Said g ρ s v (handTy c r) (callG c w f args).v
  fits : Fits g.S false g.T v (handTy c r)
  full : (callG c w f args).v.has = .full
  comes : callComes c w f args = true

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem call_after {c : Cx} {i : Nat} {w : W} {e : Ev} {r : Nat} {f : Who} {args : List Nat}
    (hj : (c.f.evs.getD i default).what = .call r f args)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    (judgeAfter c i w).f = callFact c (reset w i) f args r e.gone := by
  unfold judgeAfter callFact reset
  rw [gone,call_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- G's caller-frame condition. The actual selected callee and arguments are
fixed. Unlike Lasts, this permits killing nodes and the callee's own slots.
Cov/Typ/Tab of CallRule say nothing about an empty-but-live caller slot. -/
def KeepsCallerSlots (g : Call) (ρ : Env) (st s : St) : Prop :=
  ∀ x o b, g.mine x = true → ρ.lookup x = some o →
    st.objs[o]? = some b → b.live = true → ∃ b', s.objs[o]? = some b' ∧ b'.live = true

def CallFrameRule (rest : Rest) (g : Call) (ρ : Env) (st : St)
    (j : Nat) (vs : List Val) (vars : Env) : Prop :=
  ∀ v s, rest (.call j vs vars) st = .ok (v,s) → KeepsCallerSlots g ρ st s

theorem Live.call_frame {S : World} {g g' : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat}
    (h : Live S g k ρ st d) (gr : Grown g g') (fine : Fine g'.S g'.T k ρ s)
    (asked : s.asked = st.asked) (small : s.small = st.small) (settled : Settled g' ρ s) (keeps : KeepsCallerSlots g ρ st s)
    (arenas : ArenasOk g'.S g'.T s) : Live S g' k ρ s d := by
  obtain ⟨U,rfl,le⟩ := gr
  refine ⟨h.toLiveBase.grown_same_env ⟨U,rfl,le⟩ fine asked small settled arenas,h.injective,?_⟩
  intro x o mx hd ho
  obtain ⟨b,hb,hl⟩ := h.alive x o mx hd ho
  exact keeps x o b mx ho hb hl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem hand_payload_core {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {w : W} {x : Nat} {own : Bool} {v : Val} {p : Payload}
    (h : AtCore c g ρ st w.f) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → HandMoveRule c g ρ st w x)
    (off : own = true → Off x p.got.v.loans)
    (payload : PayloadGood g ρ st p)
    (hh : st.hand ρ x own = .ok (v,s)) : PayloadGood g ρ s p := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,_⟩ := hand_said_before_core h full ok
  cases own with
  | false =>
    have howned := plain_no_owned hfit (by rw [h.typ.D,← agree])
    rw [hand_copy hr hne (by simp [howned])] at hh
    cases hh
    exact payload
  | true =>
    have r := rule rfl
    obtain ⟨s',hw,hhand⟩ := hand_write hl hb hlive hne
      (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
    rw [hhand] at hh
    cases hh
    exact ⟨said_after_move payload.1 (write_left hw (hand_write_lasts hw (r.arena o hl)))
      (r.lone o hl) h.tab (off rfl),payload.2⟩

theorem args_live_core {S : World} {k : Nat} {d : List Nat} {c : Cx} {g : Call} {ρ : Env} {own : Nat → Bool}
    {xs : List Nat} {st : St} {w : W} {ps : List Payload}
    (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (hp : PayloadsGood g ρ st ps)
    (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsLiveRules c g ρ own xs st w ps) :
    Safe (xs.foldlM (argE own ρ) (ps.map Payload.val,st)) fun (vs,s) =>
      AtCore c g ρ s (argsRun c xs w).2.f ∧ Live S g k ρ s d ∧
      ∃ qs, PayloadsGood g ρ s qs ∧ qs.map Payload.val = vs ∧
      qs.map Payload.got = ps.map Payload.got ++ (argsRun c xs w).1 ∧
      qs.map Payload.ty = ps.map Payload.ty ++ xs.map (handTy c) := by
  induction xs generalizing st w ps with
  | nil => exact ⟨ha,live,ps,hp,rfl,by simp [argsRun,pure,ReaderT.pure,StateT.pure],by simp⟩
  | cons x xs ih =>
    rw [argsRun_cons] at ok ⊢
    obtain ⟨r,rs⟩ := rules
    have okHand : Ok c (hand x c w).2 := argsRun_mono xs _ ok
    have hhand := hand_live_core ha live r.agree okHand r.move
    have eq : (x::xs).foldlM (argE own ρ) (ps.map Payload.val,st) =
        (st.hand ρ x (own x)).bind fun (v,s) =>
          xs.foldlM (argE own ρ) (ps.map Payload.val ++ [v],s) := by
      simp only [List.foldlM_cons,argE]
      cases he : st.hand ρ x (own x) with
      | stop => rfl
      | bad z => rfl
      | ok q => cases q; rfl
    rw [eq]
    refine Safe.bind hhand fun (v,s) hh ⟨ha',hl',hsaid,hfull,hfit,_⟩ => ?_
    let p : Payload := {val := v, ty := handTy c x, got := (hand x c w).1}
    have hp' : PayloadsGood g ρ s (ps ++ [p]) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hand_payload_core ha (hand_full_ok okHand) r.agree okHand r.move (fun e => r.frame e q hq) (hp q hq) hh
      · cases List.mem_singleton.mp hq
        exact ⟨hsaid,hfit,hfull⟩
    have htail := ih ha' hl' hp' ok (rs v s hh)
    rw [List.map_append] at htail
    exact htail.map fun (_,s') ⟨ha'',hl'',qs,hqs,hvals,hgots,htys⟩ =>
      ⟨ha'',hl'',qs,hqs,hvals,by cases he : hand x c w; simp_all [p,List.map_append,List.append_assoc],
        by simpa [p,List.map_append,List.append_assoc] using htys⟩

theorem who_safe_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {f : Who} (h : AtCore c g ρ st w.f) (ready : WhoReady c w f) :
    Safe (whoE st ρ f) fun (j,vars) =>
      (f = .fn j ∧ vars = []) ∨
        ∃ x, f = .val x ∧ j ∈ (w.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars := by
  cases f with
  | fn j => exact .inl ⟨rfl,rfl⟩
  | val x =>
    obtain ⟨full,params,ret,hty⟩ := ready
    obtain ⟨o,b,hl,hb,hbl,hr,hne,hval⟩ := hand_source h.cov full
    have hf : Fits g.S false g.T b.val (handTy c x) := by
      rcases h.typ.typed.fits o b hb with h | h'
      · exact (hne h).elim
      · rw [(h.typ.vars x o hl).1] at h'; exact h'
    have hcode : ∃ j vars, b.val = .code j vars ∧ EnvT g.S g.T j vars := by
      generalize hbv : b.val = v at hf ⊢
      rcases hty with hty | hty <;> rw [hty] at hf <;> cases hf
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
      · contradiction
      · rename_i h; simp [Ty.int] at h
      · rename_i h; simp [Ty.int] at h
      · rename_i h1 h2 h3 h4 h5
        exact ⟨_,_,rfl,fun x o ho => by first | exact h1 x o (Num.lookup_mem ho) | exact h2 x o (Num.lookup_mem ho) | exact h3 x o (Num.lookup_mem ho) | exact h4 x o (Num.lookup_mem ho) | exact h5 x o (Num.lookup_mem ho)⟩
    obtain ⟨j,vars,he,henv⟩ := hcode
    have hmem : (j,vars) ∈ codesOf b.val := by rw [he]; simp [codesOf]
    have hj := (hval.codes (j,vars) hmem).1
    rw [he] at hr
    rw [who_value hr]
    exact .inr ⟨x,rfl,hj,henv⟩

def CallCoreRule (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) (d : List Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    AtCore c g ρ s (argsRun c args w).2.f → Live S g k ρ s d →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        TypCore c g' ρ s' ∧ Tab c g' ρ s' ∧ Fine g'.S g'.T k ρ s' ∧
        s'.asked = s.asked ∧ s'.small = s.small ∧ Settled g' ρ s' ∧ ArenasOk g'.S g'.T s' ∧ More g' ρ s' (callW c w f args).f

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I checks the actual Judge code set after preparing arguments. This
is the exact point where whoE resolves the machine function. -/
def whoScopeCheck (xs : List Nat) (w : W) : Who → Bool
  | .fn j => xs.contains j
  | .val x => (w.f.vs.getD x {}).codes.all xs.contains

def ScopedCallCoreRule (xs : List Nat) (S : World) (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St) (w : W)
    (rest : Rest) (own : Nat → Bool) (f : Who) (args : List Nat) (r : Nat) (d : List Nat) : Prop :=
  ∀ vs s j vars ps,
    args.foldlM (argE own ρ) ([],st) = .ok (vs,s) →
    AtCore c g ρ s (argsRun c args w).2.f → Live S g k ρ s d →
    PayloadsGood g ρ s ps → ps.map Payload.val = vs →
    ps.map Payload.got = (argsRun c args w).1 →
    ps.map Payload.ty = args.map (handTy c) →
    whoE s ρ f = .ok (j,vars) → j ∈ xs →
    ((f = .fn j ∧ vars = []) ∨
      ∃ x, f = .val x ∧ j ∈ ((argsRun c args w).2.f.vs.getD x {}).codes ∧ EnvT g.S g.T j vars) →
    Safe (rest (.call j vs vars) s) fun (v,s') =>
      ∃ g', Grown g g' ∧ Called c g' ρ s' w f args r v ∧
        TypCore c g' ρ s' ∧ Tab c g' ρ s' ∧ Fine g'.S g'.T k ρ s' ∧
        s'.asked = s.asked ∧ s'.small = s.small ∧ Settled g' ρ s' ∧ ArenasOk g'.S g'.T s' ∧ More g' ρ s' (callW c w f args).f

/-- Existing F call preservation can use a continuation only for the
checked set. The target proof uses the actual who selection produced
by F rather than assuming that every machine function is in scope. -/
theorem call_core_rule_scoped {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {rest : Rest} {own : Nat → Bool}
    {f : Who} {args : List Nat} {r : Nat} {d xs : List Nat}
    (check : whoScopeCheck xs (argsRun c args w).2 f = true)
    (rule : ScopedCallCoreRule xs S c g k ρ st w rest own f args r d) :
    CallCoreRule S c g k ρ st w rest own f args r d := by
  intro vs s j vars ps hm ha hl hp hvs hg ht who selected
  have member : j ∈ xs := by
    rcases selected with ⟨rfl,_⟩ | ⟨x,rfl,hj,_⟩
    · simpa [whoScopeCheck] using check
    · simp only [whoScopeCheck,List.all_eq_true] at check
      simpa using check j hj
  exact rule vs s j vars ps hm ha hl hp hvs hg ht who member selected

theorem event_call_scoped_core {pr : Prog} {rest : Rest} {fuel k i r : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {f : Who} {args : List Nat}
    {g : Call} {w : W} {M : Form} {xs : List Nat}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .call r f args)
    (hj : ((M.cx k).f.evs.getD i default).what = .call r f args)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k r = handTy (M.cx k) r)
    (okArgs : Ok (M.cx k) (argsRun (M.cx k) args (reset w i)).2)
    (argRules : ArgsLiveRules (M.cx k) g ρ (pr.solo k) args st (reset w i) [])
    (whoType : WhoReady (M.cx k) (argsRun (M.cx k) args (reset w i)).2 f)
    (callRule : ScopedCallCoreRule xs M.S (M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (M.dead k i))
    (scopeCheck : whoScopeCheck xs (argsRun (M.cx k) args (reset w i)).2 f = true)
    (frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
      whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars)
    (assign : ∀ g' vs s0 j vars v s, Grown g g' →
      args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
      whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      AtCore (M.cx k) g' ρ s (callCleared (M.cx k) (reset w i) f args).f →
      Live M.S g' k ρ s (M.dead k i) → Called (M.cx k) g' ρ s (reset w i) f args r v →
      AssignAfterContracts (M.cx k) g' k ρ s (callCleared (M.cx k) (reset w i) f args) r v
        (callG (M.cx k) (reset w i) f args))
    (check : assignSiteCheck (M.cx k).f fn e (M.dead k i)
      (callCleared (M.cx k) (reset w i) f args).f = true ∧
      arenaNamesCheck (callCleared (M.cx k) (reset w i) f args).f = true)
    (ready : ∀ g' vs s0 j vars v s, Grown g g' →
      args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
      whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
      AtCore (M.cx k) g' ρ s (callCleared (M.cx k) (reset w i) f args).f →
      Live M.S g' k ρ s (M.dead k i) → Called (M.cx k) g' ρ s (reset w i) f args r v →
      ScalarReady (g'.S.ty k r) v)
    (okGets : callComes (M.cx k) (reset w i) f args = true → Ok (M.cx k) (callStored (M.cx k) (reset w i) f args r))
    (okClean : callComes (M.cx k) (reset w i) f args = true →
      Ok (M.cx k) (cleanJ e.gone (M.cx k) (callStored (M.cx k) (reset w i) f args r)).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (callStored (M.cx k) (reset w i) f args r) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [call_machine hf he hw]
  have hargs := args_live_core (w := reset w i) (own := pr.solo k) (ps := []) h live (by simp [PayloadsGood]) okArgs argRules
  refine Safe.bind hargs fun (vs,s) hargs' ⟨ha,hl,ps,hps,hvs,hgs,hts⟩ => ?_
  refine Safe.bind (who_safe_core ha whoType) fun (j,vars) hwho hsel => ?_
  have hcall := call_core_rule_scoped scopeCheck callRule vs s j vars ps hargs' ha hl hps hvs (by simpa using hgs)
    (by simpa using hts) hwho hsel
  refine Safe.bind hcall fun (v,s') hrun ⟨g',hg,hcalled,ht',hb',fine,asked,small,settled,arenas,hmore⟩ => ?_
  have hl' := hl.call_frame hg fine asked small settled (frame vs s j vars hargs' hwho v s' hrun) arenas
  have world' : g'.S.ty k r = handTy (M.cx k) r := by
    obtain ⟨U,rfl,_⟩ := hg; exact world
  have at' : AtCore (M.cx k) g' ρ s' (callCleared (M.cx k) (reset w i) f args).f :=
    ⟨clear_asked_cov hcalled.cov,ht',hb',hmore⟩
  have hs := assign_checked_grow_core at' hl' (world'.symm ▸ hcalled.fits) (ready g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) world'
    hcalled.said hcalled.full (List.mem_of_getElem? he) (by simp [writesSlot,hw]) check (assign g' vs s j vars v s' hg hargs' hwho hrun at' hl' hcalled) (okGets hcalled.comes)
  exact Safe.bind hs fun (s'',ρ') _ ⟨g'',grow,_,hat,hl''⟩ => by
    have after := (call_after (w := w) hj gone).trans (call_fact_true (gone := e.gone) hcalled.comes)
    exact done_core_live_dead (w := w) (i := i) (mid := callStored (M.cx k) (reset w i) f args r)
      (hg.trans grow) hat hl'' (okClean hcalled.comes) (clean g'' s'' ρ') after.symm
      dead (guard ρ') (selected ρ') (edge ρ') (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

structure CallSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  r : Nat
  f : Who
  args : List Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .call r f args
  hj : ((B.M.cx k).f.evs.getD i default).what = .call r f args
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  world : g.S.ty k r = handTy (B.M.cx k) r
  okArgs : Ok (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2
  argRules : ArgsLiveRules (B.M.cx k) g ρ (pr.solo k) args st (reset w i) []
  whoType : WhoReady (B.M.cx k) (argsRun (B.M.cx k) args (reset w i)).2 f
  callRule : ScopedCallCoreRule B.scope B.M.S (B.M.cx k) g k ρ st (reset w i) rest (pr.solo k) f args r (B.M.dead k i)
  scopeCheck : whoScopeCheck B.scope (argsRun (B.M.cx k) args (reset w i)).2 f = true
  frame : ∀ vs s j vars, args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s) →
        whoE s ρ f = .ok (j,vars) → CallFrameRule rest g ρ s j vs vars
  assign : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        AssignAfterContracts (B.M.cx k) g' k ρ s (callCleared (B.M.cx k) (reset w i) f args) r v
          (callG (B.M.cx k) (reset w i) f args)
  check : assignSiteCheck (B.M.cx k).f fn e (B.M.dead k i)
        (callCleared (B.M.cx k) (reset w i) f args).f = true ∧
        arenaNamesCheck (callCleared (B.M.cx k) (reset w i) f args).f = true
  ready : ∀ g' vs s0 j vars v s, Grown g g' →
        args.foldlM (argE (pr.solo k) ρ) ([],st) = .ok (vs,s0) →
        whoE s0 ρ f = .ok (j,vars) → rest (.call j vs vars) s0 = .ok (v,s) →
        AtCore (B.M.cx k) g' ρ s (callCleared (B.M.cx k) (reset w i) f args).f →
        Live B.M.S g' k ρ s (B.M.dead k i) → Called (B.M.cx k) g' ρ s (reset w i) f args r v →
        ScalarReady (g'.S.ty k r) v
  okGets : callComes (B.M.cx k) (reset w i) f args = true → Ok (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)
  okClean : callComes (B.M.cx k) (reset w i) f args = true →
        Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (callStored (B.M.cx k) (reset w i) f args r)).2
  clean : ∀ g' s ρ', CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s
        (callStored (B.M.cx k) (reset w i) f args r) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : ∀ ρ', CoreGuardRule (B.M.cx k) ρ' e (judgeAfter (B.M.cx k) i w).f
  selected : ∀ ρ', CoreSelectedRule (B.M.cx k) i w ρ' e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem call_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .call (CallSite B pr)) : B.Keeps pr .call := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge : ∀ ρ', CoreEdgeRule B.M.toForm rest k i w g ρ' :=
    fun _ => scoped_core_edge ih ent scope site.facts site.next
  exact event_call_scoped_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.world site.okArgs site.argRules site.whoType site.callRule site.scopeCheck site.frame
    site.assign site.check site.ready site.okGets site.okClean site.clean site.dead
    site.guard site.selected edge

end Ku.Event.Revised
