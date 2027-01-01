import Ku.EventPendingPlace
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem node_fill_free {c : Cx} {L : List Loan} {es : List Nat} {f : Fact}
    (kind : ∀ q ∈ L, q.loc = .node ∨ q.loc = .raw) (asked : f.asked = none) :
    FillFree c L es f := by
  have free : ∀ q ∈ L, ∀ A, Free c q es A := by
    intro q hq A l hl eq ns nr
    rcases kind q hq with e | e
    · rw [eq,e] at ns; exact (ns trivial).elim
    · rw [eq,e] at nr; exact (nr rfl).elim
  refine ⟨fun _ _ q hq => free q hq _,fun _ _ _ _ q hq => free q hq _,?_,.inl asked⟩
  intro p hp q hq x eq
  rcases kind q hq with e | e <;> rw [e] at eq <;> cases eq

theorem fill_root_live {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {r : Found} {p : Place} {G : Judge.Got}
    {v : Val} {x o born : Nat}
    (h : PendingAt c g ρ st w.f x) (live : LiveBase S g k ρ st)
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
      At c g ρ s (fillStores r G p c w).2.f ∧ LiveBase S g k ρ s := by
  obtain ⟨o',b,born',eq,hb,hl,hv,ha⟩ := h.pending.node
  rw [handle] at eq; cases eq
  have kind : (g.T o).node = true := (live.fine.mem.node o b hb).mpr ha
  have read : st.read {o := o} = .ok .none := by
    simp [St.read,St.obj,hb,hl,hv,bind,Got.bind,Val.get]
  obtain ⟨s,write⟩ := read_write_exists read v
  have way : Way g ρ (loan .node true) false o [] := (root_tells (ρ := ρ) (born := born) kind).1
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit h.at_.typ.D fit said
  have lay_ := lay (a := {o := o}) rely way (fitted.val.good (.inl (hhas.trans full))) (kept _ hq)
  have wr : Wr c g ρ st {o := o} v s (loan .node true) r.ty :=
    ⟨live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using ty,fit,way,h.at_.tab,apart,
      lay_.node h.at_.tab⟩
  have free : Free c (loan .node true) (turns g.S.D r.ty) G.v.loans := by
    intro l hl eq ns nr; rw [eq] at ns; exact (ns trivial).elim
  have cov := fill_node_unmask_keeps h hsize handle h.at_.typ.D wr rely hq rfl kind said full
    (node_fill_free kindLoans asked) free ok (aside s write) (live.node_disjoint base) loan_mem
  have fine' := live.fine.write wr.ty (fits_relax fit) write
  have settled' := Settled.write live.settled write (fun y ho _ _ => by have hn := (h.at_.typ.vars y o ho).2; rw [kind] at hn; cases hn)
  have live' := live.grown_same_env (Grown.refl _) fine' (write_asked write) (write_small write) settled' (live.arenas.write write)
  rw [write]
  exact ⟨cov,live'⟩

theorem handle_type {c : Cx} {g : Call} {ρ : Env} {st : St} {x o born : Nat} {t : Ty}
    (h : Typ c g ρ st) (ty : handTy c x = .ref t)
    (handle : st.var ρ x = .ok (.ref o [] true none born true)) :
    (g.T o).ty = t := by
  obtain ⟨d,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  have hfit := h.typed.fits d b hb
  change c.f.types.getD x .void = .ref t at ty
  rw [← hv,(h.vars x d hd).1,ty] at hfit
  rcases hfit with he | hfit
  · cases he
  · cases hfit with
    | shared _ ht _ => exact ht

theorem fill_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x y : Nat}
    (hj : (c.f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (fillPost c (hand x c (reset w i)).2
      (pendingPlace y) (hand x c (reset w i)).1)).2 := by
  unfold judgeAfter reset
  rw [gone,fill_judge hj e.gone]
  unfold fillPost fillFind
  simp only [bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run]
  generalize h0 : hand x c {w with gone := [],ends := false,now := i} = h
  obtain ⟨G,s⟩ := h
  generalize h1 : find (pendingPlace y) false c s = z
  obtain ⟨r,s'⟩ := z
  generalize h2 : fillStores r G (pendingPlace y) c s' = z'
  obtain ⟨_,s''⟩ := z'
  simp only [h1,h2]

theorem normal_done_live_any {M : MaskForm} {rest : Rest} {k i : Nat} {e : Ev}
    {g : Call} {ρ : Env} {st : St} {w mid : W}
    (h : At (M.cx k) g ρ st mid.f) (live : LiveBase M.S g k ρ st)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : BaseCleanRule M.S (M.cx k) k rest g ρ st mid e.gone)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = none)
    (edge : BaseMaskEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g',grow,hp,hl⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g' s' t _ grow mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,hl.same hs,by intro x e; cases e⟩
  · trivial

def fillH (c : Cx) (i x : Nat) (w : W) : Judge.Got × W := hand x c (reset w i)
def fillP (c : Cx) (i x y : Nat) (w : W) : Found × W := find (pendingPlace y) false c (fillH c i x w).2
def fillW (c : Cx) (i x y : Nat) (w : W) : W :=
  (fillStores (fillP c i x y w).1 (fillH c i x w).1 (pendingPlace y) c (fillP c i x y w).2).2

#print axioms fill_root_live
#print axioms handle_type
#print axioms fill_after
#print axioms normal_done_live_any
end Ku.Event.Revised
