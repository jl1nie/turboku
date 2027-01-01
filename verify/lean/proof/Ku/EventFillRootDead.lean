import Ku.EventMaskedHandDead
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_root_live_dead {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {r : Found} {p : Place} {G : Judge.Got}
    {v : Val} {x o born : Nat} {d : List Nat}
    (h : PendingAt c g ρ st w.f x) (live : Live S g k ρ st d)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (base : g.start ≤ o) (hsize : x < w.f.vs.size)
    (ty : (g.T o).ty = r.ty)
    (fit : Fits g.S false g.T v r.ty)
    (said : Said g ρ st v r.ty G.v) (full : G.v.has = .full)
    (hq : loan .node true ∈ r.at_)
    (kindLoans : ∀ q ∈ r.at_, q.loc = .node ∨ q.loc = .raw)
    (asked : w.f.asked = none)
    (rely : Rely c g ρ) (apart : Apart c g ρ (loan .node true) (turns g.S.D r.ty))
    (noArena : NoArenaAt st o)
    (ok : Ok c (fillStores r G p c w).2)
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans)
    (aside : ∀ s, st.write {o := o} v = .ok s →
      Aside g ρ s (mask x (fillStores r G p c w).2.f)) :
    Safe (st.write {o := o} v) fun s =>
      At c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s d := by
  have safe := fill_root_live h live.toLiveBase handle base hsize ty fit said full hq kindLoans asked rely apart noArena ok loan_mem aside
  cases hw : st.write {o := o} v with
  | stop => trivial
  | bad why => rw [hw] at safe; exact safe.elim
  | ok s =>
    rw [hw] at safe
    obtain ⟨ha,hl⟩ := safe
    obtain ⟨o',b,born',eq,hb,hbl,hv,har⟩ := h.pending.node
    rw [handle] at eq; cases eq
    have kind : (g.T o).node = true := (live.fine.mem.node o b hb).mpr har
    have live' := live.write h.at_ hl.fine hw (fun y ho _ _ => by
      have hn := (h.at_.typ.vars y o ho).2
      rw [kind] at hn; cases hn)
    exact ⟨ha,live'⟩

#print axioms fill_root_live_dead
end Ku.Event.Revised
