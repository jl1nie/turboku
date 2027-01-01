import Ku.EventPastSwapGhost
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

def SwapRenameCoreRule (c : Cx) (g : Call) (ρ : Env) (st : St)
    (w : W) (y old : Nat) (was : Judge.Got) : Prop :=
  AtCore c g ρ st w.f → w.f.more = none →
  AtCore c g ρ st (swapWholeRenameJ y old was c w).2.f ∧
    (swapWholeRenameJ y old was c w).2.f.more = none

theorem swapRename_core_plain {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {y old : Nat} {was : Judge.Got}
    (h : was.marks.contains y = false) :
    SwapRenameCoreRule c g ρ st w y old was := by
  intro at_ more
  unfold swapWholeRenameJ
  simp only [h,Bool.false_eq_true,ite_false]
  exact ⟨at_,more⟩


theorem swap_whole_set_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y o : Nat} {b : Obj}
    {v : Val} {G was : Judge.Got}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (at_ : AtCore c g ρ (swapGhost st o b) w.f)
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
      AtCore c g ρ s (swapWholeGetsJ y G was c w).2.f ∧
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
  have hset := existing_set_core (w := wH) at_ live fit ready world said full (dest.base live mine) ok' aside'
  rw [setOk] at hset
  obtain ⟨_,_,after,later⟩ := hset
  have wr : Wr c g ρ ghost {o := o} v s {loc := .var y} (handTy c y) := by
    refine ⟨live.fine.mem,hw,whole_write_lasts hw (dest.arena o ho),
      ?_,world ▸ fit,variable_way ho,at_.tab,dest.apart,?_⟩
    · simpa [tyAt,handTy] using (at_.typ.vars y o ho).1
    · intro h; rw [(at_.typ.vars y o ho).2] at h; cases h
  have hm : (gets y G c wH).2.f.more = none := by
    rw [gets_more_fact ok']; unfold getsMore; split <;> simp [wH,swapHeldW,more]
  have oldAfter := said_after_write wr oldfit oldsaid (off_free oldOff)
  exact ⟨s,machine,feq.symm ▸ after,later,oldAfter⟩


theorem swap_bind_whole_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {y old : Nat} {w : W}
    {u : Val} {was : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (more : w.f.more = none)
    (fit : Fits g.S false g.T u (g.S.ty k old))
    (ready : ScalarReady (g.S.ty k old) u)
    (world : g.S.ty k old = handTy c old)
    (said : Said g ρ st u (handTy c old) was.v) (full : was.v.has = .full)
    (rule : AssignDeadRule c g k ρ st w old u (swapWholeOld y old was) d)
    (ok : Ok c (swapBindJ old was (some y) c w).2) :
    Safe (Base.set st ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtCore c g' r s (swapBindJ old was (some y) c w).2.f ∧
        Live S g' k r s d := by
  rw [swapBind_whole] at ok ⊢
  have hm : (gets old (swapWholeOld y old was) c w).2.f.more = none := by
    rw [gets_more_fact ok]; unfold getsMore; split <;> simp [more]
  exact (assign_core (G := swapWholeOld y old was) at_ live fit ready world said full rule ok).map
    fun (s,r) ⟨g',grow,read,after,hl⟩ => ⟨g',grow,read,after,hl⟩


theorem swap_whole_old_ready_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {f : Fact}
    {y old o : Nat} {b : Obj}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true)
    (ty : g.S.ty k old = handTy c y) :
    ScalarReady (g.S.ty k old) b.val := by
  rw [ty]
  change ScalarReady (c.f.types.getD y .void) b.val
  rw [← (at_.typ.vars y o ho).1]
  exact settled_iff_objects.mp live.settled y o b ho hb hl

theorem hand_scalar_ready_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st s : St} {d : List Nat} {f : Fact}
    {x : Nat} {v : Val} {own : Bool}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (h : st.hand ρ x own = .ok (v,s)) :
    ScalarReady (handTy c x) v := by
  have hr := hand_read_value h
  intro ht hj
  unfold St.var at hr
  obtain ⟨o,ho,hr⟩ := Got.bind_ok hr
  have ho' := env_ok ho
  have hty : (g.T o).ty = handTy c x := (at_.typ.vars x o ho').1
  exact live.settled x o ho' (hty.symm ▸ ht) (hj ▸ hand_read_value h)


structure SwapWholeCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (d : List Nat) (y old o : Nat) (b : Obj) (v : Val) (G was : Judge.Got) : Prop where
  rename : SwapRenameCoreRule c g ρ (swapGhost st o b) w y old was
  dest : ExistingSlot c g ρ (swapGhost st o b) y d
  aside : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (swapReplacedW c w y old G was).f
  oldTy : g.S.ty k old = handTy c y
  oldWorld : g.S.ty k old = handTy c old
  assign : ∀ s, st.write {o := o} v = .ok s →
    AssignDeadRule c g k ρ s (swapReplacedW c w y old G was) old b.val (swapWholeOld y old was) d

theorem swap_whole_after_read_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y old o : Nat}
    {v u : Val} {G : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (ho : ρ.lookup y = some o) (read : st.var ρ y = .ok u)
    (mine : g.mine y = true)
    (fit : Fits g.S false g.T v (handTy c y))
    (ready : ScalarReady (handTy c y) v)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (gr : SwapGhostRule c g ρ st w y G)
    (okWas : Ok c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2)
    (okGet : let taken := swapWasWholeJ ⟨.var y,[]⟩ G c w
      Ok c (swapReplacedW c taken.2 y old G taken.1))
    (okBind : let taken := swapWasWholeJ ⟨.var y,[]⟩ G c w
      Ok c (swapWholeBoundW c taken.2 y old G taken.1))
    (side : ∀ b, st.objs[o]? = some b →
      AtCore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f →
      Live S g k ρ (swapGhost st o b) d →
      Fits g.S false g.T b.val (handTy c y) →
      Said g ρ (swapGhost st o b) b.val (handTy c y) (swapWasWholeJ ⟨.var y,[]⟩ G c w).1.v →
      Said g ρ (swapGhost st o b) v (handTy c y) G.v →
      SwapWholeCoreSide c g k ρ st (swapWasWholeJ ⟨.var y,[]⟩ G c w).2 d y old o b v G
        (swapWasWholeJ ⟨.var y,[]⟩ G c w).1) :
    Safe (do let s ← st.write {o := o} v; Base.set s ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtCore c g' r s (swapWholeBoundW c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2
          y old G (swapWasWholeJ ⟨.var y,[]⟩ G c w).1).f ∧ Live S g' k r s d := by
  obtain ⟨o',b,ho',hb,hl,oldRead,oldNe,ofit,ghostAt,ghostLive,oldSaid,oldFull,newSaid⟩ :=
    swap_whole_ghost_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
      (d := d) (w := w) (y := y) (v := v) (G := G) (t := handTy c y) at_ live said gr okWas
  have ff := swap_whole_more_none okWas
  have off := gr.oldOff
  rw [ho] at ho'; have heo := Option.some.inj ho'; subst o'
  rw [read] at oldRead; have hev := Base.Got.ok.inj oldRead; subst u
  generalize eWas : swapWasWholeJ ⟨.var y,[]⟩ G c w = was at ghostAt oldSaid oldFull okGet okBind side ff off ⊢
  let ss := side b hb ghostAt ghostLive ofit oldSaid newSaid
  have fmore : was.2.f.more = none := ff
  obtain ⟨renameAt,renameMore⟩ := ss.rename ghostAt fmore
  have world : g.S.ty k y = handTy c y := by
    rw [← (live.fine.env y o ho).2.1]; exact (at_.typ.vars y o ho).1
  have oldReady : ScalarReady (g.S.ty k old) b.val :=
    swap_whole_old_ready_core at_ live ho hb hl ss.oldTy
  obtain ⟨s,write,after,later,carried⟩ := swap_whole_set_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
    (d := d) (w := swapRenamedW c was.2 y old was.1) (y := y) (o := o) (b := b)
    (v := v) (G := G) (was := was.1) ho hb hl renameAt ghostLive renameMore
    (world.symm ▸ fit) (world.symm ▸ ready) world newSaid full ofit oldSaid off ss.dest mine okGet ss.aside
  have more' : (swapReplacedW c was.2 y old G was.1).f.more = none :=
    swap_whole_gets_more_none renameMore okGet
  simp only [write,bind,Got.bind]
  exact swap_bind_whole_core (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s)
    (d := d) (y := y) (old := old) (w := swapReplacedW c was.2 y old G was.1)
    (u := b.val) (was := was.1) after later more' (ss.oldTy.symm ▸ ofit) oldReady ss.oldWorld
    ((ss.oldTy.symm.trans ss.oldWorld) ▸ carried) oldFull (ss.assign s write) okBind


#print axioms swapRename_core_plain
#print axioms swap_whole_set_core
#print axioms swap_bind_whole_core
#print axioms swap_whole_old_ready_core
#print axioms hand_scalar_ready_core
#print axioms swap_whole_after_read_core
end Ku.Event.Revised
