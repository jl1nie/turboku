import Ku.EventSwapWholeGhost
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def swapWholeRenameJ (y old : Nat) (was : Judge.Got) : J Unit := do
  if was.marks.contains y then renames y old

def swapWholeGetsJ (y : Nat) (G was : Judge.Got) : J Unit :=
  bringing [was.v] (gets y G)

theorem swapWholeGets_eq (c : Cx) (w : W) (y : Nat) (G was : Judge.Got) :
    swapWholeGetsJ y G was c w =
      (let gotten := gets y G c (swapHeldW w was)
       (gotten.1,{gotten.2 with held := w.held})) := rfl

theorem swapGhost_set {st : St} {ρ : Env} {y o : Nat} {b : Obj} {v : Val}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true) :
    Base.set (swapGhost st o b) ρ y v = (st.write {o := o} v).bind (fun s => .ok (s,ρ)) := by
  have hr : (swapGhost st o b).var ρ y = .ok .none := by
    simp [St.var,Env.obj,ho,bind,Got.bind,swapGhost_read hb hl]
  simp only [Base.set,ho,hr,bind,Got.bind,St.loses,Val.owned,List.isEmpty_nil,ite_true]
  rw [swapGhost_write hb hl]

/-- H is confined to the mark rename that precedes gets. No new object
or write is hidden in this rule. -/
def SwapRenameRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (y old : Nat) (was : Judge.Got) : Prop :=
  AtMore c g ρ st w.f → w.f.more = none →
  AtMore c g ρ st (swapWholeRenameJ y old was c w).2.f ∧
    (swapWholeRenameJ y old was c w).2.f.more = none

theorem swapRename_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {y old : Nat} {was : Judge.Got}
    (h : was.marks.contains y = false) :
    SwapRenameRule c g ρ st w y old was := by
  intro at_ more
  unfold swapWholeRenameJ
  simp only [h,Bool.false_eq_true,ite_false]
  exact ⟨at_,more⟩

theorem off_free {c : Cx} {y : Nat} {es : List Nat} {l : List Loan}
    (h : Off y l) : Free c {loc := .var y} es l := by
  intro q hq e _ _
  exact (h q hq e).elim

/-- Whole swap's actual root write is proved using gets on the ghost
empty slot. The old value is carried across the same single physical
write. The virtual slot never appears in the machine execution. -/
theorem swap_whole_set {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y o : Nat} {b : Obj}
    {v : Val} {G was : Judge.Got}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (at_ : AtMore c g ρ (swapGhost st o b) w.f)
    (live : Live S g k ρ (swapGhost st o b) d)
    (more : w.f.more = none)
    (fit : Fits g.S false g.T v (g.S.ty k y))
    (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ (swapGhost st o b) v (handTy c y) G.v) (full : G.v.has = .full)
    (oldfit : Fits g.S false g.T b.val (handTy c y))
    (oldsaid : Said g ρ (swapGhost st o b) b.val (handTy c y) was.v)
    (oldOff : Off y was.v.loans)
    (dest : ExistingSlot c g ρ (swapGhost st o b) y d)
    (mine : g.mine y = true)
    (ok : Ok c (swapWholeGetsJ y G was c w).2)
    (aside : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (swapWholeGetsJ y G was c w).2.f) :
    ∃ s, st.write {o := o} v = .ok s ∧
      AtMore c g ρ s (swapWholeGetsJ y G was c w).2.f ∧
      Live S g k ρ s d ∧ Said g ρ s b.val (handTy c y) was.v := by
  let ghost := swapGhost st o b
  let wH := swapHeldW w was
  have ok' : Ok c (gets y G c wH).2 := by rw [swapWholeGets_eq] at ok; exact ok
  have feq : (swapWholeGetsJ y G was c w).2.f = (gets y G c wH).2.f := by rw [swapWholeGets_eq]
  have aside' : ∀ s, Base.set ghost ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c wH).2.f := by
    intro s hs
    unfold ghost at hs; rw [swapGhost_set ho hb hl] at hs
    obtain ⟨s',hw,he⟩ := Got.bind_ok hs
    cases he
    rw [← feq]; exact aside s hw
  obtain ⟨s,hw⟩ := read_write_exists (swapGhost_read hb hl) v
  have machine : st.write {o := o} v = .ok s := (swapGhost_write hb hl).symm ▸ hw
  have setOk : Base.set ghost ρ y v = .ok (s,ρ) := by
    unfold ghost; rw [swapGhost_set ho hb hl,machine]; rfl
  have hset := existing_set_at_dead (w := wH) at_.toAt live fit ready world said full dest mine ok' aside'
  rw [setOk] at hset
  obtain ⟨_,_,later,after⟩ := hset
  have wr : Wr c g ρ ghost {o := o} v s {loc := .var y} (handTy c y) := by
    refine ⟨live.fine.mem,hw,whole_write_lasts hw (dest.arena o ho),
      ?_,world ▸ fit,variable_way ho,at_.tab,dest.apart,?_⟩
    · simpa [tyAt,handTy] using (at_.typ.vars y o ho).1
    · intro h; rw [(at_.typ.vars y o ho).2] at h; cases h
  have hm : (gets y G c wH).2.f.more = none := by
    rw [gets_more_fact ok']; unfold getsMore; split <;> simp [wH,swapHeldW,more]
  have oldAfter := said_after_write wr oldfit oldsaid (off_free oldOff)
  exact ⟨s,machine,feq.symm ▸ AtMore.no_more after hm,later,oldAfter⟩

theorem swap_whole_gets_more_none {c : Cx} {w : W} {y : Nat} {G was : Judge.Got}
    (more : w.f.more = none) (ok : Ok c (swapWholeGetsJ y G was c w).2) :
    (swapWholeGetsJ y G was c w).2.f.more = none := by
  rw [swapWholeGets_eq] at ok ⊢
  have ok' : Ok c (gets y G c (swapHeldW w was)).2 := ok
  change (gets y G c (swapHeldW w was)).2.f.more = _
  rw [gets_more_fact ok']; unfold getsMore; split <;> simp [swapHeldW,more]

#print axioms swap_whole_gets_more_none
#print axioms swapWholeGets_eq
#print axioms swapGhost_set
#print axioms swapRename_plain
#print axioms swap_whole_set
end Ku.Event.Revised
