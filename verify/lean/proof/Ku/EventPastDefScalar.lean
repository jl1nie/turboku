import Ku.EventPastDefMeta
import Ku.EventScalarDefReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- Ordinary def scalar readiness follows from actual source form and
input Live.Settled, not an assumed property of the finished value. -/
theorem event_def_ordinary_scalar_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (ordinary : defOrdinary how)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (metaReady : metadataRaw (M.cx k) x ps
      (defPartsJ ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (M.cx k) (reset w i)).2 = false)
    (shape : Shape.make M.S k (M.S.ty k x) how ps = true)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps (makeTypes M.S (M.S.ty k x) how ps) (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (scalarSource : ScalarDefSource g ρ (g.S.ty k x) how ps)
    (assign : ∀ g' v s, Grown g g' →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g' k ρ s p.2 x v p.1 (M.dead k i))
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (literal : ∀ vs s v, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      ∀ z, defLit how ps = some z → v = .int z)
    (numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      Base.set s ρ x v = .ok (s',ρ') →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2.f.nums ν)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      Ok (M.cx k) (cleanJ e.gone (M.cx k) tail).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      CoreCleanRule M.S (M.cx k) k rest g' ρ' s tail e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have shape' : Shape.make g.S k (g.S.ty k x) how ps = true := by rw [live.world]; exact shape
  obtain ⟨_,ready⟩ := shape_make_types_ready ordinary shape'
  have scalar : ∀ g' vs s v, makes st ρ ps = .ok (vs,s) → Grown g g' →
      built s ρ how vs = .ok v → ScalarReady (g'.S.ty k x) v := by
    intro g' vs s v actual grow builtOk
    have world' : g'.S = g.S := by obtain ⟨_,rfl,_⟩ := grow; rfl
    rw [world']
    exact scalar_ready_from_def_source live.settled scalarSource (ready vs (makes_length actual)) actual builtOk
  exact event_def_ordinary_shape_core hf he hw hj gone ordinary h live world metaReady shape rules okParts prepare scalar assign okGets literal numbers okClean clean dead guard selected edge

#print axioms event_def_ordinary_scalar_core
end Ku.Event.Revised
