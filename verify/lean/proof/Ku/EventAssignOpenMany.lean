import Ku.EventAssignGrow
import Ku.EventPastOpenManyEvent
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def NumOpenCheckedRules (S : World) (c : Cx) (g : Call) (k : Nat)
    (d : List Nat) (m : Fun) (e : Ev) (r : Root) (tag : Nat) (a : Base.At) (lo hi : Nat → Int) :
    List (Nat × Nat) → W → Prop
  | [], _ => True
  | (x,f)::tl,w =>
      (assignSiteCheck c.f m e d (there ⟨r,[.in_ tag f none]⟩ true c w).2.f = true ∧
      arenaNamesCheck (there ⟨r,[.in_ tag f none]⟩ true c w).2.f = true) ∧
      (∀ g' ρ st, Grown g g' → AtCore c g' ρ st w.f → Live S g' k ρ st d →
        ∃ t, t.int = true ∧
          OpenKnownRead g' ρ st ⟨r,[]⟩ a ⟨r,[.in_ tag f none]⟩
            (there ⟨r,[.in_ tag f none]⟩ true c w).1 t ∧
          (g'.S.ty k x = handTy c x) ∧
          ((handTy c x).int = true ∨ handTy c x = .bool) ∧
          ∀ v s, (Part.num (.cut (lo f) (hi f) (.at_ ⟨r,[.in_ tag f none]⟩))).make st ρ (some (⟨r,[]⟩,a)) = .ok (v,s) →
            AssignAfterContracts c g' k ρ s (there ⟨r,[.in_ tag f none]⟩ true c w).2 x v {}) ∧
      NumOpenCheckedRules S c g k d m e r tag a lo hi tl (numGetState c x (variantReadState c r tag f w))

/-- Preservation through the machine's real foldlM of numeric opens,
with the Judge serial schedule (already proved equal to its delayed
read/get sequence). -/
theorem open_many_numeric_checked_core {S : World} {c : Cx} {g g' : Call} {k : Nat}
    {d : List Nat} {r : Root} {tag : Nat} {a : Base.At} {lo hi : Nat → Int} {ls : List Loc}
    {l : List (Nat × Nat)} {w : W} {ρ : Env} {st : St} {m : Fun} {e : Ev}
    (he : e ∈ m.evs)
    (names : ∀ p ∈ l, p.1 ∈ writesSlot e.what)
    (grow : Grown g g') (h : AtCore c g' ρ st w.f) (live : Live S g' k ρ st d)
    (ready : VariantSerialReady c r tag ls l w)
    (rules : NumOpenCheckedRules S c g k d m e r tag a lo hi l w)
    (ok : Ok c (variantSerial c r tag l w)) :
    Safe ((numOpenNames (variantNames r tag lo hi l)).foldlM (fun (st,ρ) (x,q) => do
      let (v,st) ← q.make st ρ (some (⟨r,[]⟩,a)); Base.set st ρ x v) (st,ρ)) fun (s,ρ') =>
      ∃ g'', Grown g g'' ∧ AtCore c g'' ρ' s (variantSerial c r tag l w).f ∧ Live S g'' k ρ' s d := by
  induction l generalizing w g' ρ st with
  | nil => exact ⟨g',grow,h,live⟩
  | cons p tl ih =>
    obtain ⟨x,f⟩ := p
    obtain ⟨root,off,asked,held,empty,scalar,tail⟩ := ready
    obtain ⟨⟨site,arenaNames⟩,head,more⟩ := rules
    have hx := names (x,f) (by simp)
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
    have set := assign_checked_grow_core ha' hl (world.symm ▸ hfit) (hz.symm ▸ scalar_ready_int _) world hs rfl he hx ⟨site,arenaNames⟩ (assign v s hv) ok1
    refine Safe.bind set fun (s',ρ') _ ⟨g'',gg,_,ha'',hl''⟩ => ?_
    exact ih (fun p hp => names p (List.mem_cons_of_mem _ hp)) (grow.trans gg) ((congrArg W.f hnext) ▸ ha'') hl'' tail more ok


theorem event_open_many_numeric_checked_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest}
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
      NumOpenCheckedRules M.S (M.cx k) g k (M.dead k i) fn e r tag a lo hi l (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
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
  have names : ∀ p ∈ l, p.1 ∈ writesSlot e.what := by
    intro p hp
    rw [hw]
    simp only [writesSlot,numOpenNames,variantNames,List.map_map]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have fold := open_many_numeric_checked_core (lo := lo) (hi := hi) (List.mem_of_getElem? he) names (Grown.refl g) ha hl ready (rules a s hp) okSerial
  refine Safe.bind fold fun (s',ρ') _ ⟨g',hg,ha',hl'⟩ => ?_
  have after := open_variant_numeric_judge_serial lo hi hj gone plain root off asked held distinct empty scalar
  exact done_core_live_dead (w := w) (i := i) hg ha' hl' okClean (clean g' s' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms open_many_numeric_checked_core
#print axioms event_open_many_numeric_checked_core
end Ku.Event.Revised
