import Ku.EventFillNodeCov
import Ku.EventSet
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem node_write_handle {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty} {x : Nat} {u : Val}
    (wr : Wr c g ρ st a v st' q t) (node : q.loc = .node)
    (h : st.var ρ x = .ok u) : st'.var ρ x = .ok u := by
  obtain ⟨o,b,ho,hb,hl,hv⟩ := var_ok ρ st h
  have ne : o ≠ a.o := by
    intro e
    have h := wr.isVar (e ▸ ho)
    rw [node] at h
    cases h
  obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 o b hb
  have live := wr.lasts o b b' hb hb'
  rcases he with ⟨_,eq⟩ | ⟨e,_,_⟩
  · simp [St.var,Env.obj,St.read,St.obj,ho,hb',live.trans hl,eq,hv,bind,Got.bind,Val.get]
  · exact (ne e).elim

/-- From the actual store loop and a successful write to the pending node,
recover ordinary At. No assumption that the resulting Cov holds. -/
theorem fill_node_unmask {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {v : Val} {q : Loan} {x o born : Nat}
    (hc : PendingAt c g ρ st w.f x) (hsize : x < w.f.vs.size)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (hD : g.S.D = c.D) (wr : Wr c g ρ st {o := o} v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (node : q.loc = .node)
    (kind : (g.T o).node = true)
    (hs : Said g ρ st v r.ty G.v) (hfull : G.v.has = .full)
    (free : Ku.Event.FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c ((Ku.Event.fillStores r G p c) w).2)
    (aside : Aside g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f))
    (typ : Typ c g ρ st') (tab : Tab c g ρ st')
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans) :
    At c g ρ st' ((Ku.Event.fillStores r G p c) w).2.f := by
  obtain ⟨o',b,born',he,hb,hl,_,_⟩ := hc.pending.node
  rw [handle] at he
  cases he
  have cov := masked_fill_write hc.at_.cov hsize hD wr rely hq node hs hfull free freeV ok aside
  obtain ⟨store,_⟩ := (Ku.Event.fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  have read := Ku.Event.write_root_read wr.ok wr.lasts ⟨b,hb,hl⟩
  have nonempty := hs.val.full hfull
  have newHandle := node_write_handle wr node handle
  have children : ∀ r ∈ refs v, There st' r := by
    intro r hr
    obtain ⟨there,firm⟩ := wr.node kind r hr
    exact wr.there there (reft_of (refs_sees wr.new hr)) (safe_plain firm.2)
  exact unmask_filled ⟨cov,typ,tab⟩ newHandle kind
    ((store.vs x).1.trans hc.full) ((store.vs x).2.1 _ loan_mem) read nonempty children

#print axioms node_write_handle
#print axioms fill_node_unmask
end Ku.Event.Revised
