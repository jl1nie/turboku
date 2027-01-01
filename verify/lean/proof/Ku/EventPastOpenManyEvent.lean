import Ku.EventPastOpenMany
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem numeric_open_not_spent (pr : Prog) (k : Nat) (r : Root) (l : List (Nat × NumE)) :
    pr.spent k ⟨r,[]⟩ (numOpenNames l) false = false := by
  cases r <;> simp [Prog.spent,numOpenNames]

def variantOpenMid (c : Cx) (i : Nat) (w : W) (r : Root) (tag : Nat) (l : List (Nat × Nat)) : W :=
  variantSerial c r tag l (there ⟨r,[]⟩ false c (reset w i)).2

/-- All numeric names of a non-apart cached variant. The only
per-prefix contracts are actual machine read and assignment evidence;
the serial schedule and final Judge state are proved from the static
initial conditions. -/
theorem event_open_many_numeric_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest}
    {n k i : Nat} {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {r : Root} {tag : Nat} {lo hi : Nat → Int} {ls : List Loc} {l : List (Nat × Nat)} {t : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ (numOpenNames (variantNames r tag lo hi l)) false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P ⟨r,[]⟩) (type : ReadType (M.cx k) g ρ ⟨r,[]⟩ t b)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 t b)
    (root : RootUsable r (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (off : RootNoWriteBack r (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (asked : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.held = [])
    (plain : ∀ p ∈ variantNames r tag lo hi l, marky (M.cx k).D ((M.cx k).f.types.getD p.1 .void) = false)
    (distinct : (l.map Prod.fst).Nodup)
    (empty : ∀ p ∈ l, ((there ⟨r,[]⟩ false (M.cx k) (reset w i)).2.f.vs.getD p.1 {}).has = .none)
    (scalar : ∀ p ∈ l, (shares (M.cx k).D (handTy (M.cx k) p.1) || views (M.cx k).D (handTy (M.cx k) p.1)) = false)
    (separate : ∀ p ∈ l, r ≠ .var p.1 ∧ .var p.1 ∉ ls)
    (rules : ∀ a s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
      NumOpenCoreRules M.S (M.cx k) g k (M.dead k i) r tag a lo hi l (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (okSerial : Ok (M.cx k) (variantOpenMid (M.cx k) i w r tag l))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (variantOpenMid (M.cx k) i w r tag l)).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s (variantOpenMid (M.cx k) i w r tag l) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.open_machine hf he hw]
  simp only [numeric_open_not_spent,Bool.false_eq_true,ite_false]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start) fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k ⟨r,[]⟩ a; let (s',ρ') ← (numOpenNames (variantNames r tag lo hi l)).foldlM (openE ⟨r,[]⟩ a) (s,ρ); doneE rest k e s' ρ') _
  rw [right]
  change Safe (((numOpenNames (variantNames r tag lo hi l)).foldlM (openE ⟨r,[]⟩ a) (s,ρ)).bind fun (s',ρ') => doneE rest k e s' ρ') _
  have ready := variant_serial_ready root off asked held distinct empty scalar separate
  have fold := open_many_numeric_core (lo := lo) (hi := hi) (Grown.refl g) ha hl ready (rules a s hp) okSerial
  refine Safe.bind fold fun (s',ρ') _ ⟨g',hg,ha',hl'⟩ => ?_
  have after := open_variant_numeric_judge_serial lo hi hj gone plain root off asked held distinct empty scalar
  exact done_core_live_dead (w := w) (i := i) hg ha' hl' okClean (clean g' s' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms numeric_open_not_spent
#print axioms event_open_many_numeric_core
end Ku.Event.Revised
