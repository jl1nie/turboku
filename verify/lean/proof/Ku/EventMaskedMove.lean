import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem left_ofNode_back {st s : St} {o : Nat} {r : Ref} (left : Left o st s)
    (h : OfNode s r) : OfNode st r := by
  obtain ⟨b,hb,ha⟩ := h
  obtain ⟨b0,hb0⟩ := left.back _ b hb
  obtain ⟨b1,hb1,har,_,_⟩ := left.objs _ b0 hb0
  rw [hb] at hb1; cases hb1
  exact ⟨b0,hb0,by rwa [har] at ha⟩

theorem move_typ_tab {c : Cx} {g : Call} {ρ : Env} {st s : St} {o x : Nat}
    (h : Typ c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (write : st.write {o := o} .none = .ok s)
    (last : Lasts st s) :
    Typ c g ρ s ∧ Tab c g ρ s := by
  have newMem := mem_write mem (a := {o := o}) (t := (g.T o).ty) (fun _ => rfl) (.none rfl) write
  have left := write_left write last
  have typed : Typed g.S g.T s := by
    refine ⟨?_,newMem.node,fun i b hb ht => (newMem.text i b hb ht).1⟩
    intro i b hb
    by_cases e : i = o
    · subst i
      obtain ⟨b0,hb0⟩ := left.back _ b hb
      obtain ⟨b1,hb1,_,he⟩ := (write_objs write).2 o b0 hb0
      rw [hb] at hb1; cases hb1
      rcases he with ⟨h,_⟩ | ⟨_,_,he⟩
      · exact (h rfl).elim
      · simp only [Val.set,Got.ok.injEq] at he
        exact .inl he.symm
    · rw [left.else_ e] at hb; exact h.typed.fits i b hb
  have typ : Typ c g ρ s := by
    refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
    · intro n hn
      obtain ⟨b,hb,hl,hv⟩ := h.full n hn
      exact ⟨b,by rw [left.else_ (by omega)]; exact hb,hl,hv⟩
    · obtain ⟨b,hb,hl⟩ := h.first
      obtain ⟨b',hb',_,_,_⟩ := left.objs 0 b hb
      exact ⟨b',hb',(last 0 b b' hb hb').trans hl⟩
    · intro x d v hv ht r hr hn
      have old : Lies' g ρ st (.out x d) v := by
        rcases hv with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
        · by_cases e : k.o = o
          · obtain ⟨b0,hb0⟩ := left.back _ b hb
            obtain ⟨b1,hb1,_,_,he⟩ := left.objs _ b0 hb0
            rw [hb] at hb1; cases hb1
            rw [he e hl] at hv
            cases hw : k.way with
            | nil => rw [hw] at hv; cases hv; cases hr
            | cons a l => rw [hw] at hv; cases a <;> simp [Val.get,Val.sel,Got.bind] at hv
          · exact .inl ⟨k,b,hk,by rwa [left.else_ e] at hb,hl,hv⟩
        · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
          have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
          exact .inr ⟨x',d',n,e,hf,⟨j,b,hi,by rwa [left.else_ hn] at hb,hl,hv⟩⟩
      exact h.outs x d v old ht r hr (left_ofNode_back left hn)
  have tab' : Tab c g ρ s := by
    refine {tab with globs := ?_,nodes := ?_}
    · intro n v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by obtain ⟨rfl,hj⟩ := hi; omega
      rw [left.else_ hn] at hb
      exact tab.globs n v ⟨j,b,hi,hb,hl,hv⟩ r hr
    · intro v hv r hr
      obtain ⟨j,b,hi,hb,hl,hv⟩ := hv
      have hn : j ≠ o := by
        intro e
        obtain ⟨b',hb',ha⟩ := hi
        have no : (g.T j).node = true := (newMem.node j b' hb').mpr (by simpa using ha)
        rw [e,(h.vars x o hx).2] at no; cases no
      have old := left_ofNode_back (r := ⟨j,[],false,none,0,false⟩) left hi
      rw [left.else_ hn] at hb
      exact tab.nodes v ⟨j,b,old,hb,hl,hv⟩ r hr
  exact ⟨typ,tab'⟩

end Ku.Event.Revised
