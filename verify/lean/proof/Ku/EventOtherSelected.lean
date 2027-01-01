import Ku.EventTypCore
import Ku.EventPastContract
import Ku.EventCore
import Ku.Lend
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The sibling selected by other is precisely an ordinary element
projection of the actual parent, at the same draw of the machine coin.
The positive count comes from the parent rather than the source slot. -/
theorem other_parent_pick {c : Cx} {g : Call} {ρ : Env} {st : St}
    {par : Base.At} {r : Found} {t u : Ty} {v : Val} {n : Nat}
    (ht : TypCore c g ρ st) (parent : Found' g ρ st par r t false)
    (kind : ∃ room, t = .arr room u ∨ t = .list room u)
    (read : st.read par = .ok v) (cnt : count v = .ok n) (pos : 0 < n) :
    Found' g ρ st.coin.2 {par with way := par.way ++ [.idx (st.coin.1 % n)], s := none}
      (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2) u false := by
  have bare : par.s = none := by
    obtain ⟨_,_,_,hf⟩ := parent.here
    cases e : par.s <;> simp_all
  have ty : stepTy g.S.D (t,false) (.elem .any) = some (u,false) := by
    obtain ⟨room,rfl | rfl⟩ := kind <;> rfl
  have eq : st.at_ ρ false par [.elem .any] = .ok ({par with way := par.way ++ [.idx (st.coin.1 % n)], s := none},st.coin.2) := by
    simp only [St.at_,read,bare,cnt,bind,Got.bind]
    cases v <;> simp [Nat.ne_of_gt pos,St.at_] at *
  have go := goes_elem (ρ := ρ) (r := []) parent.here ty (by trivial) (by decide)
  rcases go with stop | ⟨a',s,same,heq,⟨j,rfl⟩,hf⟩
  · rw [eq] at stop; cases stop
  · change st.at_ ρ false par [.elem .any] = .ok ({par with way := par.way ++ [.idx j], s := none},s) at heq
    rw [eq] at heq
    have hpair := Base.Got.ok.inj heq
    have hfnd : Found' g ρ s {par with way := par.way ++ [.idx j], s := none}
        (r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2) u false := by
      rw [parent.ty,parent.bare_,← ht.D]
      obtain ⟨room,rfl | rfl⟩ := kind
      · exact found_on parent same ⟨rfl,rfl⟩ hf (here_ty parent.here) (by simp [OneStep,Stp,Ty.elem_]) rfl
      · exact found_on parent same ⟨rfl,rfl⟩ hf (here_ty parent.here) (by simp [OneStep,Stp,Ty.elem_,cellOf]) rfl
    have ha := congrArg Prod.fst hpair
    have hs := congrArg Prod.snd hpair
    dsimp only at ha hs
    rw [ha,hs]
    exact hfnd

/-- For other, the actual chosen referent may differ from the original
one, but the abstract loan path is the same. The returned reference is
strictly typed and covered by Judge's real loans, using E's There. -/
theorem other_selected_fit_said {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r source : Found} {u : Ty} {wr : Bool} {born : Nat} {G : Judge.Got}
    (ht : TypCore c g ρ st) (mem : Mem g.S g.T st) (h : Found' g ρ st a r u false)
    (paths : r.at_ = (viewed c.D .other source).at_)
    (text : (g.T a.o).text = true → wr = false ∧ u = .u8)
    (full : G.v.has = .full)
    (firm : ∀ l ∈ (viewed c.D .other source).at_, Firmly c l)
    (loans : ∀ l ∈ (viewed c.D .other source).at_, ∃ l' ∈ G.v.loans, l'.loc = l.loc ∧ l'.way = l.way) :
    Fits g.S false g.T (.ref a.o a.way wr none born false) (.lent u wr) ∧
    Val' g ρ st (.ref a.o a.way wr none born false) G.v := by
  obtain ⟨l,hl,way⟩ := h.loan
  rw [paths] at hl
  obtain ⟨l',hl',loc,wayeq⟩ := loans l hl
  have tell : Tells g ρ l' ⟨a.o,a.way,wr,none,born,false⟩ := by
    unfold Tells Way at *
    rw [loc,wayeq]
    refine ⟨way,(firm l hl).1,?_⟩
    intro hm
    rw [ht.inner]
    apply (firm l hl).2
    rw [← hm]
    cases l.loc <;> simp [mineOf,mineB,ht.mine]
  have there : There st ⟨a.o,a.way,wr,none,born,false⟩ := shows_there h Shows.one (.inl rfl)
  obtain ⟨v,read,_,_⟩ := h.here
  obtain ⟨obj,hb,_,_⟩ := read_get read
  have inBounds : a.o < g.T.n := by rw [← mem.size]; exact (List.getElem?_eq_some_iff.mp hb).1
  refine ⟨.lent inBounds (here_ty h.here) (fun e => e) text,⟨?_,by simp,?_,by simp [codesOf],?_⟩⟩
  · intro e; rw [full] at e; cases e
  · intro _ q hq; rw [refs_one hq]; exact ⟨l',hl',tell⟩
  · intro _ q hq; rw [refs_one hq]; exact ⟨l',hl',tell,fun _ => there⟩

theorem found_same_other {g : Call} {ρ : Env} {s s' : St} {a : Base.At} {r : Found} {t : Ty} {b : Bool}
    (h : Found' g ρ s a r t b) (frame : Same s s') : Found' g ρ s' a r t b := by
  refine ⟨?_,h.ty,h.bare_,h.loan,?_⟩
  · obtain ⟨v,hr,hne,hfit⟩ := h.here
    exact ⟨v,by rw [frame.read]; exact hr,hne,hfit⟩
  · rw [frame.objs]
    intro obj ho ar q hq
    exact frame.there.mpr (h.good obj ho ar q hq)

#print axioms other_parent_pick
#print axioms other_selected_fit_said
#print axioms found_same_other
end Ku.Event.Revised
