import Ku.EventGetMask
import Ku.EventFillCompleteNode
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fits_relax {S : World} {T : Objs} {H : Bool} {v : Val} {t : Ty}
    (h : Fits S H T v t) : Fit_ S T v t := by
  induction h with
  | none => exact .none rfl
  | int h => exact .int h
  | junk h => exact .junk h
  | tup hl _ ih => exact .tup hl ih
  | own hk hl _ ih => exact .own hk hl ih
  | mark h => exact .mark h
  | arr hl _ ih => exact .arr hl ih
  | list hl hn _ ih => exact .list hl hn ih
  | alt ht hl _ ih => exact .alt ht hl ih
  | lent ho ht hw hx => exact .lent ho ht hw hx
  | shared ho ht hn => exact .shared ho ht hn
  | slice ho ht hw hx => exact .slice ho ht hw hx
  | zero => exact .zero
  | code ht hp hr hc hcl => exact .code ht hp hr hc hcl

theorem root_write_typed {S : World} {T : Objs} {st st' : St} {o : Nat} {v : Val}
    (old : Typed S T st) (mem : Mem S T st)
    (fit : Fits S false T v (T o).ty)
    (write : st.write {o := o} v = .ok st') : Typed S T st' := by
  have newMem := mem_write mem (a := {o := o}) (fun _ => rfl) (fits_relax fit) write
  refine ⟨?_,newMem.node,fun i b hb ht => (newMem.text i b hb ht).1⟩
  intro i b' hb'
  have bound : i < st.objs.length := by
    rw [← (write_objs write).1]
    exact (List.getElem?_eq_some_iff.mp hb').1
  have hb := List.getElem?_eq_getElem bound
  obtain ⟨b'',hb'',_,he⟩ := (write_objs write).2 i st.objs[i] hb
  rw [hb'] at hb''; cases hb''
  rcases he with ⟨_,eq⟩ | ⟨rfl,_,eq⟩
  · rw [eq]; exact old.fits i _ hb
  · simp only [Val.set,Got.ok.injEq] at eq
    rw [← eq]; exact .inr fit

/-- If a reference is held by an out of a non-node type, writing the
fresh node must not introduce a node reference through that out.
This is the remaining local G/I out correspondence, not post-Typ. -/
def NodeOutDisjoint (c : Cx) (g : Call) (o : Nat) : Prop :=
  ∀ x d k, g.outs x d k → k.o = o → toNode c.D 20 (c.f.types.getD x .void) = false → False

theorem node_root_typ {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o : Nat} {v : Val} {q : Loan} {t : Ty}
    (h : Typ c g ρ st) (wr : Wr c g ρ st {o := o} v st' q t)
    (node : (g.T o).node = true) (disjoint : NodeOutDisjoint c g o) : Typ c g ρ st' := by
  have ty : (g.T o).ty = t := by simpa [tyAt] using wr.ty
  have typed : Typed g.S g.T st' := root_write_typed h.typed wr.mem (ty.symm ▸ wr.new) wr.ok
  refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨e,_,_⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · change n = o at e; rw [← e,h.globs n hn] at node; cases node
  · obtain ⟨b,hb,hl⟩ := h.first
    obtain ⟨b',hb',_,_⟩ := (write_objs wr.ok).2 0 b hb
    exact ⟨b',hb',(wr.lasts 0 b b' hb hb').trans hl⟩
  · intro x d u hu ht r hr hn
    have old : Lies' g ρ st (.out x d) u := by
      rcases hu with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
      · obtain ⟨b0,hb0,_,hbl,h⟩ := wr.back hb
        rcases h with ⟨_,eq⟩ | ⟨e,_,_⟩
        · exact .inl ⟨k,b0,hk,hb0,hbl ▸ hl,eq ▸ hv⟩
        · exact (disjoint x d k hk e ht).elim
      · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
        obtain ⟨b0,hb0,_,hbl,h⟩ := wr.back hb
        rcases h with ⟨_,eq⟩ | ⟨e0,_,_⟩
        · exact .inr ⟨x',d',n,e,hf,⟨j,b0,hi,hb0,hbl ▸ hl,hv.trans eq⟩⟩
        · obtain ⟨rfl,hj⟩ := hi
          change j = o at e0; rw [← e0,h.globs j hj] at node; cases node
    exact h.outs x d u old ht r hr (wr.ofNode.mp hn)

/-- E's Lay/Rely/Kept tell the references in the actual new value.
All old references in unchanged objects retain their existing witnesses. -/
theorem node_root_tab {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o : Nat} {v : Val} {q : Loan} {t : Ty} {A : VF}
    (wr : Wr c g ρ st {o := o} v st' q t) (h : Tab c g ρ st)
    (node : (g.T o).node = true) (kind : ∀ n, n < g.globs → (g.T n).node = false)
    (R : Rely c g ρ) (said : Said g ρ st v t A) (full : A.has = .full) (kept : Kept c q A) :
    Tab c g ρ st' := by
  have told := lay R wr.way (said.val.good (.inl full)) kept
  refine {h with globs := ?_,nodes := ?_}
  · intro n u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨e,_,_⟩
    · rw [eq] at hr
      exact h.globs n b0.val ⟨k,b0,hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨rfl,hn⟩ := hi
      change k = o at e; rw [← e,kind k hn] at node; cases node
  · intro u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,har,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨rfl,_,he⟩
    · rw [eq] at hr
      exact h.nodes b0.val ⟨k,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · simp only [Val.set,Got.ok.injEq] at he
      rw [← he] at hr
      exact (told.told r hr).2 node

theorem fill_node_unmask_keeps {c : Cx} {g : Call} {ρ : Env} {st st' : St}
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
    (disjoint : NodeOutDisjoint c g o)
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans) :
    At c g ρ st' ((Ku.Event.fillStores r G p c) w).2.f := by
  obtain ⟨_,kept⟩ := (Ku.Event.fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨said,hhas⟩ := said_fit hD wr.new hs
  have typ := node_root_typ hc.at_.typ wr kind disjoint
  have tab := node_root_tab wr hc.at_.tab kind hc.at_.typ.globs rely said (hhas.trans hfull) (kept q hq)
  exact fill_node_unmask hc hsize handle hD wr rely hq node kind hs hfull free freeV ok aside typ tab loan_mem

#print axioms fits_relax
#print axioms root_write_typed
#print axioms node_root_typ
#print axioms node_root_tab
#print axioms fill_node_unmask_keeps
end Ku.Event.Revised
