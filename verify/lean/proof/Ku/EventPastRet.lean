import Ku.EventReturn
import Ku.EventLiveEnd
import Ku.EventPastHand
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

#print axioms ret_hand_core
#print axioms event_ret_core
end Ku.Event.Revised
