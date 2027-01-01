import Ku.EventOpenSchedule
import Ku.EventOpenNums
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def variantNames (r : Root) (tag : Nat) (lo hi : Nat → Int) (l : List (Nat × Nat)) : List (Nat × NumE) :=
  l.map fun (x,f) => (x,.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩))

def VariantReadReady (c : Cx) (r : Root) (tag : Nat) (ls : List Loc) :
    List (Nat × Nat) → W → Prop
  | [], _ => True
  | (_,f)::tl,w =>
    RootUsable r w ∧ w.f.asked = some (⟨r,[]⟩,[tag],ls) ∧ w.held = [] ∧
    VariantReadReady c r tag ls tl (variantReadState c r tag f w)

def VariantGetReady (c : Cx) : List (Nat × Nat) → W → Prop
  | [], _ => True
  | (x,_)::tl,w =>
    (w.f.vs.getD x {}).has = .none ∧
    (shares c.D (handTy c x) || views c.D (handTy c x)) = false ∧
    VariantGetReady c tl (numGetState c x w)

theorem part_variant_num_state (c : Cx) (w : W) (p : Place) (lo hi : Int) :
    (part (.num (.cut lo hi (.at_ p))) true c w).2 = (there p true c w).2 := by
  unfold part
  simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases there p true c w <;> rfl

/-- Actual openPartsFromJ, including its reset of Asked at every part,
coincides with the delayed read schedule under the per-part readiness
conditions. No event safety is assumed. -/
theorem actual_variant_reads {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (acc : Bool × List (Nat × Judge.Got))
    (ready : VariantReadReady c r tag ls l w) :
    (openPartsFromJ (some (⟨r,[]⟩,[tag],ls)) (numOpenNames (variantNames r tag lo hi l)) acc c w).2 =
      variantReads c r tag l w := by
  induction l generalizing w acc with
  | nil => rfl
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    obtain ⟨root,asked,held,tail⟩ := ready
    change (openPartsFromJ (some (⟨r,[]⟩,[tag],ls))
        ((x,.num (.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩)))::numOpenNames (variantNames r tag lo hi tl)) acc c w).2 =
      variantReads c r tag ((x,f)::tl) w
    rw [openPartsFrom_cons]
    have hreset : openPartW (some (⟨r,[]⟩,[tag],ls)) w = w := by
      unfold openPartW
      rw [← asked]
    rw [hreset]
    dsimp only
    rw [part_variant_num_state,variant_read_state root asked held]
    exact ih _ tail

/-- Actual numeric gets after all the reads agree with the delayed
installations under empty-destination and scalar readiness. -/
theorem actual_variant_gets {c : Cx} {r : Root} {tag : Nat}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (ready : VariantGetReady c l w) :
    (numOpenGets (variantNames r tag lo hi l) c w).2 = variantGets c l w := by
  induction l generalizing w with
  | nil => rfl
  | cons a tl ih =>
    obtain ⟨x,f⟩ := a
    obtain ⟨empty,scalar,tail⟩ := ready
    change ((do gets x {}; numOpenGets (variantNames r tag lo hi tl)) c w).2 =
      variantGets c ((x,f)::tl) w
    simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind]
    have hg := gets_empty_num_state empty scalar
    generalize he : gets x {} c w = v
    obtain ⟨u,s⟩ := v
    rw [he] at hg
    simp only [Prod.snd] at hg
    subst s
    exact ih tail


/-- The actual delayed judge part/bind state is the serial schedule
computed from its extracted updates, for any number of scalar names. -/
theorem actual_variant_delayed_serial {c : Cx} {r : Root} {tag : Nat} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} (lo hi : Nat → Int)
    (readReady : VariantReadReady c r tag ls l w)
    (getReady : VariantGetReady c l (variantReads c r tag l w)) :
    (numOpenGets (variantNames r tag lo hi l) c
      (openPartsFromJ (some (⟨r,[]⟩,[tag],ls))
        (numOpenNames (variantNames r tag lo hi l)) (false,[]) c w).2).2 =
      variantSerial c r tag l w := by
  rw [actual_variant_reads lo hi (false,[]) readReady,
      actual_variant_gets lo hi getReady, ← variant_serial_delayed]

#print axioms actual_variant_delayed_serial
#print axioms part_variant_num_state
#print axioms actual_variant_reads
#print axioms actual_variant_gets
end Ku.Event.Revised
