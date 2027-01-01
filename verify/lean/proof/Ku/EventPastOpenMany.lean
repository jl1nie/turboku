import Ku.EventPastOpenCached
import Ku.EventOpenSerialReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

/-- Each numeric name uses the particular serial Judge prefix, rather
than assuming a read/assignment judgment for every unrelated W. The
remaining address evidence is the ordinary E read and I destination
condition at that prefix. -/
def NumOpenCoreRules (S : World) (c : Cx) (g : Call) (k : Nat)
    (d : List Nat) (r : Root) (tag : Nat) (a : Base.At) (lo hi : Nat → Int) :
    List (Nat × Nat) → W → Prop
  | [], _ => True
  | (x,f)::tl,w =>
      (∀ g' ρ st, Grown g g' → AtCore c g' ρ st w.f → Live S g' k ρ st d →
        ∃ t, t.int = true ∧
          OpenKnownRead g' ρ st ⟨r,[]⟩ a ⟨r,[.in_ tag f none]⟩
            (there ⟨r,[.in_ tag f none]⟩ true c w).1 t ∧
          (g'.S.ty k x = handTy c x) ∧
          ((handTy c x).int = true ∨ handTy c x = .bool) ∧
          ∀ v s, (Part.num (.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩))).make st ρ (some (⟨r,[]⟩,a)) = .ok (v,s) →
            AtCore c g' ρ s (there ⟨r,[.in_ tag f none]⟩ true c w).2.f → Live S g' k ρ s d →
            AssignDeadRule c g' k ρ s (there ⟨r,[.in_ tag f none]⟩ true c w).2 x v {} d) ∧
      NumOpenCoreRules S c g k d r tag a lo hi tl (numGetState c x (variantReadState c r tag f w))

/-- Preservation through the machine's real foldlM of numeric opens,
with the Judge serial schedule (already proved equal to its delayed
read/get sequence). -/
theorem open_many_numeric_core {S : World} {c : Cx} {g g' : Call} {k : Nat}
    {d : List Nat} {r : Root} {tag : Nat} {a : Base.At} {lo hi : Nat → Int} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} {ρ : Env} {st : St}
    (grow : Grown g g') (h : AtCore c g' ρ st w.f) (live : Live S g' k ρ st d)
    (ready : VariantSerialReady c r tag ls l w)
    (rules : NumOpenCoreRules S c g k d r tag a lo hi l w)
    (ok : Ok c (variantSerial c r tag l w)) :
    Safe ((numOpenNames (variantNames r tag lo hi l)).foldlM (fun (st,ρ) (x,q) => do
      let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) (st,ρ)) fun (s,ρ') =>
      ∃ g'', Grown g g'' ∧ AtCore c g'' ρ' s (variantSerial c r tag l w).f ∧ Live S g'' k ρ' s d := by
  induction l generalizing w g' ρ st with
  | nil => exact ⟨g',grow,h,live⟩
  | cons p tl ih =>
    obtain ⟨x,f⟩ := p
    obtain ⟨root,off,asked,held,empty,scalar,tail⟩ := ready
    obtain ⟨head,more⟩ := rules
    obtain ⟨t,num,known,world,ty,assign⟩ := head g' ρ st grow h live
    let q : Place := ⟨r,[.in_ tag f none]⟩
    let w1 := (there q true c w).2
    have hr : w1 = variantReadState c r tag f w := variant_read_state root asked held
    have empty1 : (w1.f.vs.getD x {}).has = .none := by
      rw [hr]; unfold variantReadState; exact read_keeps_empty empty
    have hg : (gets x {} c w1).2 = numGetState c x w1 := gets_empty_num_state empty1 scalar
    have hnext : (gets x {} c w1).2 = numGetState c x (variantReadState c r tag f w) := hg.trans (congrArg (numGetState c x) hr)
    have ok1 : Ok c ((gets x {} c w1).2) := hnext.symm ▸ variant_serial_ok_back (l := tl) ok
    have okread : Ok c w1 := by
      rw [hg] at ok1; exact (num_get_ok_iff c x w1).mp ok1
    have fact := part_variant_num_state c w q (lo f) (hi f)
    have hp := open_named_num_core (lo := lo f) (hi := hi f) h live known num
      (Or.imp_right Or.inl ty) (fact.symm ▸ okread)
    have eq : ((numOpenNames (variantNames r tag lo hi ((x,f)::tl))).foldlM (fun (st,ρ) (x,q) => do
        let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) (st,ρ)) =
      (((Part.num (.cut (lo f) (hi f) (.at_ q))).make st ρ (some (⟨r,[]⟩,a))).bind fun (v,s) =>
      (Base.set s ρ x v).bind fun sr => (numOpenNames (variantNames r tag lo hi tl)).foldlM
        (fun (st,ρ) (x,q) => do let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) sr) := by
      simp only [variantNames,numOpenNames,List.map_cons,List.foldlM_cons]
      cases h : (Part.num (.cut (lo f) (hi f) (.at_ q))).make st ρ (some (⟨r,[]⟩,a)) with
      | stop => rfl
      | bad z => rfl
      | ok z => cases z; rfl
    rw [eq]
    refine Safe.bind hp fun (v,s) hv ⟨ha,hl,hs,hfit,⟨z,hz⟩⟩ => ?_
    have ha' : AtCore c g' ρ s w1.f := (congrArg W.f fact) ▸ ha
    have set := assign_core ha' hl (world.symm ▸ hfit) (hz.symm ▸ scalar_ready_int _) world hs rfl (assign v s hv ha' hl) ok1
    refine Safe.bind set fun (s',ρ') _ ⟨g'',gg,_,ha'',hl''⟩ => ?_
    exact ih (grow.trans gg) ((congrArg W.f hnext) ▸ ha'') hl'' tail more ok

#print axioms open_many_numeric_core
end Ku.Event.Revised
