import Ku.EventArgs
import Ku.EventHandMore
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

theorem args_live_more {S : World} {k : Nat} {d : List Nat} {c : Cx} {g : Call} {ρ : Env} {own : Nat → Bool}
    {xs : List Nat} {st : St} {w : W} {ps : List Payload}
    (ha : AtMore c g ρ st w.f) (live : Live S g k ρ st d) (hp : PayloadsGood g ρ st ps)
    (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsLiveRules c g ρ own xs st w ps) :
    Safe (xs.foldlM (argE own ρ) (ps.map Payload.val,st)) fun (vs,s) =>
      AtMore c g ρ s (argsRun c xs w).2.f ∧ Live S g k ρ s d ∧
      ∃ qs, PayloadsGood g ρ s qs ∧ qs.map Payload.val = vs ∧
      qs.map Payload.got = ps.map Payload.got ++ (argsRun c xs w).1 ∧
      qs.map Payload.ty = ps.map Payload.ty ++ xs.map (handTy c) := by
  induction xs generalizing st w ps with
  | nil => exact ⟨ha,live,ps,hp,rfl,by simp [argsRun,pure,ReaderT.pure,StateT.pure],by simp⟩
  | cons x xs ih =>
    rw [argsRun_cons] at ok ⊢
    obtain ⟨r,rs⟩ := rules
    have okHand : Ok c (hand x c w).2 := argsRun_mono xs _ ok
    let h : Before c g ρ st w := ⟨ha.cov,ha.typ,ha.tab⟩
    have hhand := hand_live_more ha live r.agree okHand r.move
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
      · exact hand_payload h (hand_full_ok okHand) r.agree okHand r.move (fun e => r.frame e q hq) (hp q hq) hh
      · cases List.mem_singleton.mp hq
        exact ⟨hsaid,hfit,hfull⟩
    have htail := ih ha' hl' hp' ok (rs v s hh)
    rw [List.map_append] at htail
    exact htail.map fun (_,s') ⟨ha'',hl'',qs,hqs,hvals,hgots,htys⟩ =>
      ⟨ha'',hl'',qs,hqs,hvals,by cases he : hand x c w; simp_all [p,List.map_append,List.append_assoc],
        by simpa [p,List.map_append,List.append_assoc] using htys⟩

#print axioms args_live_more
end Ku.Event.Revised
