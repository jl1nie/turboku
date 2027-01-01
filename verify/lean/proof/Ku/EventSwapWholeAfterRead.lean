import Ku.EventSwapWholeTail
import Ku.EventSwapWholeReady
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

structure SwapWholeSide (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (d : List Nat) (y old o : Nat) (b : Obj) (v : Val) (G was : Judge.Got) : Prop where
  rename : SwapRenameRule c g ρ (swapGhost st o b) w y old was
  dest : ExistingSlot c g ρ (swapGhost st o b) y d
  aside : ∀ s, st.write {o := o} v = .ok s → Aside g ρ s (swapReplacedW c w y old G was).f
  oldTy : g.S.ty k old = handTy c y
  oldWorld : g.S.ty k old = handTy c old
  assign : ∀ s, st.write {o := o} v = .ok s →
    AssignDeadRule c g k ρ s (swapReplacedW c w y old G was) old b.val (swapWholeOld y old was) d

theorem swap_whole_after_read {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {y old o : Nat}
    {v u : Val} {G : Judge.Got}
    (at_ : AtMore c g ρ st w.f) (live : Live S g k ρ st d)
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
      AtMore c g ρ (swapGhost st o b) (swapWasWholeJ ⟨.var y,[]⟩ G c w).2.f →
      Live S g k ρ (swapGhost st o b) d →
      SwapWholeSide c g k ρ st (swapWasWholeJ ⟨.var y,[]⟩ G c w).2 d y old o b v G
        (swapWasWholeJ ⟨.var y,[]⟩ G c w).1) :
    Safe (do let s ← st.write {o := o} v; Base.set s ρ old u) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r old = .ok u ∧
        AtMore c g' r s (swapWholeBoundW c (swapWasWholeJ ⟨.var y,[]⟩ G c w).2
          y old G (swapWasWholeJ ⟨.var y,[]⟩ G c w).1).f ∧ Live S g' k r s d := by
  obtain ⟨o',b,ho',hb,hl,oldRead,oldNe,ofit,ghostAt,ghostLive,oldSaid,oldFull,newSaid⟩ :=
    swap_whole_ghost (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
      (d := d) (w := w) (y := y) (v := v) (G := G) (t := handTy c y) at_ live said gr okWas
  have ff := swap_whole_more_none okWas
  have off := gr.oldOff
  rw [ho] at ho'; have heo := Option.some.inj ho'; subst o'
  rw [read] at oldRead; have hev := Base.Got.ok.inj oldRead; subst u
  generalize eWas : swapWasWholeJ ⟨.var y,[]⟩ G c w = was at ghostAt oldSaid oldFull okGet okBind side ff off ⊢
  let ss := side b hb ghostAt ghostLive
  have fmore : was.2.f.more = none := ff
  obtain ⟨renameAt,renameMore⟩ := ss.rename ghostAt fmore
  have world : g.S.ty k y = handTy c y := by
    rw [← (live.fine.env y o ho).2.1]; exact (at_.typ.vars y o ho).1
  have oldReady : ScalarReady (g.S.ty k old) b.val :=
    swap_whole_old_ready at_.toAt live ho hb hl ss.oldTy
  obtain ⟨s,write,after,later,carried⟩ := swap_whole_set (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := st)
    (d := d) (w := swapRenamedW c was.2 y old was.1) (y := y) (o := o) (b := b)
    (v := v) (G := G) (was := was.1) ho hb hl renameAt ghostLive renameMore
    (world.symm ▸ fit) (world.symm ▸ ready) world newSaid full ofit oldSaid off ss.dest mine okGet ss.aside
  have more' : (swapReplacedW c was.2 y old G was.1).f.more = none :=
    swap_whole_gets_more_none renameMore okGet
  simp only [write,bind,Got.bind]
  exact swap_bind_whole (S := S) (c := c) (g := g) (k := k) (ρ := ρ) (st := s)
    (d := d) (y := y) (old := old) (w := swapReplacedW c was.2 y old G was.1)
    (u := b.val) (was := was.1) after later more' (ss.oldTy.symm ▸ ofit) oldReady ss.oldWorld
    ((ss.oldTy.symm.trans ss.oldWorld) ▸ carried) oldFull (ss.assign s write) okBind

#print axioms swap_whole_after_read
end Ku.Event.Revised
