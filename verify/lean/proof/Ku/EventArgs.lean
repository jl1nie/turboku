import Ku.EventHandGeneral
import Ku.EventCall

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A value on its way to the callee, with the actual Got metadata. -/
structure Payload where
  val : Val
  ty : Ty
  got : Ku.Judge.Got

def PayloadGood (g : Call) (ρ : Env) (st : St) (p : Payload) : Prop :=
  Said g ρ st p.val p.ty p.got.v ∧ Fits g.S false g.T p.val p.ty ∧ p.got.v.has = .full

def PayloadsGood (g : Call) (ρ : Env) (st : St) (ps : List Payload) : Prop :=
  ∀ p ∈ ps, PayloadGood g ρ st p

/-- An earlier argument remains Said after the next hand. In the move
case, its loans must be Off the source that is made empty. -/
theorem hand_payload {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {w : W} {x : Nat} {own : Bool} {v : Val} {p : Payload}
    (h : Before c g ρ st w) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → HandMoveRule c g ρ st w x)
    (off : own = true → Off x p.got.v.loans)
    (payload : PayloadGood g ρ st p)
    (hh : st.hand ρ x own = .ok (v,s)) : PayloadGood g ρ s p := by
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,_⟩ := hand_said_before h full ok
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

/-- The named G/I/H side conditions at each argument. Cov and Said of
the new argument are derived from hand_general, and earlier arguments
are transported by hand_payload. -/
structure ArgEvidence (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (own : Nat → Bool) (ps : List Payload) (x : Nat) : Prop where
  typ : Typ c g ρ st
  tab : Tab c g ρ st
  full : (w.f.vs.getD x {}).has = .full
  agree : own x = c.D.own (handTy c x)
  move : own x = true → HandMoveRule c g ρ st w x
  frame : own x = true → ∀ p ∈ ps, Off x p.got.v.loans

def ArgsRules (c : Cx) (g : Call) (ρ : Env) (own : Nat → Bool) :
    List Nat → St → W → List Payload → Prop
  | [], _, _, _ => True
  | x::xs, st,w,ps =>
      ArgEvidence c g ρ st w own ps x ∧
      ∀ v s, st.hand ρ x (own x) = .ok (v,s) →
        ArgsRules c g ρ own xs s (hand x c w).2
          (ps ++ [{val := v,ty := handTy c x,got := (hand x c w).1}])

/-- Actual machine fold and actual judge map of the argument list agree.
Every earlier transported argument stays good while later arguments
are moved, and the values and metadata preserve order. -/
theorem args_cov {c : Cx} {g : Call} {ρ : Env} {own : Nat → Bool}
    {xs : List Nat} {st : St} {w : W} {ps : List Payload}
    (hc : Cov g ρ st w.f) (hp : PayloadsGood g ρ st ps)
    (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsRules c g ρ own xs st w ps) :
    Safe (xs.foldlM (argE own ρ) (ps.map Payload.val,st)) fun (vs,s) =>
      Cov g ρ s (argsRun c xs w).2.f ∧
      ∃ qs, PayloadsGood g ρ s qs ∧ qs.map Payload.val = vs ∧
      qs.map Payload.got = ps.map Payload.got ++ (argsRun c xs w).1 ∧
      qs.map Payload.ty = ps.map Payload.ty ++ xs.map (handTy c) := by
  induction xs generalizing st w ps with
  | nil => exact ⟨hc,ps,hp,rfl,by simp [argsRun,pure,ReaderT.pure,StateT.pure],by simp⟩
  | cons x xs ih =>
    rw [argsRun_cons] at ok ⊢
    obtain ⟨r,rs⟩ := rules
    have okHand : Ok c (hand x c w).2 := argsRun_mono xs _ ok
    let h : Before c g ρ st w := ⟨hc,r.typ,r.tab⟩
    have hhand := hand_general h r.full r.agree okHand r.move
    have eq : (x::xs).foldlM (argE own ρ) (ps.map Payload.val,st) =
        (st.hand ρ x (own x)).bind fun (v,s) =>
          xs.foldlM (argE own ρ) (ps.map Payload.val ++ [v],s) := by
      simp only [List.foldlM_cons,argE]
      cases he : st.hand ρ x (own x) with
      | stop => rfl
      | bad z => rfl
      | ok q => cases q; rfl
    rw [eq]
    refine Safe.bind hhand fun (v,s) hh ⟨hc',hsaid,hfull,hfit⟩ => ?_
    let p : Payload := {val := v, ty := handTy c x, got := (hand x c w).1}
    have hp' : PayloadsGood g ρ s (ps ++ [p]) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hand_payload h r.full r.agree okHand r.move (fun e => r.frame e q hq) (hp q hq) hh
      · cases List.mem_singleton.mp hq
        exact ⟨hsaid,hfit,hfull⟩
    have htail := ih hc' hp' ok (rs v s hh)
    rw [List.map_append] at htail
    exact htail.map fun (_,s') ⟨hc'',qs,hqs,hvals,hgots,htys⟩ =>
      ⟨hc'',qs,hqs,hvals,by cases he : hand x c w; simp_all [p,List.map_append,List.append_assoc],
        by simpa [p,List.map_append,List.append_assoc] using htys⟩

#print axioms hand_payload
#print axioms hand_mono
#print axioms argsRun_cons
#print axioms argsRun_mono
#print axioms args_cov
end Ku.Event
