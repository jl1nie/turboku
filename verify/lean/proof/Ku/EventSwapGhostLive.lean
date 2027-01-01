import Ku.EventSwapGhost
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem swapGhost_mem {S : World} {T : Objs} {st : St} {o : Nat} {b : Obj}
    (mem : Mem S T st) (hb : st.objs[o]? = some b) :
    Mem S T (swapGhost st o b) := by
  refine ⟨by simp [swapGhost,mem.size],mem.first,mem.plain,?_,?_,?_⟩
  · intro i z hz
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact .none rfl
    · rw [swapGhost_other h] at hz; exact mem.fits i z hz
  · intro i z hz
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact mem.node o b hb
    · rw [swapGhost_other h] at hz; exact mem.node i z hz
  · intro i z hz ht
    by_cases h : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact mem.text o b hb ht
    · rw [swapGhost_other h] at hz; exact mem.text i z hz ht

theorem swapGhost_live {S : World} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {o : Nat} {b : Obj} {d : List Nat}
    (h : Live S g k ρ st d) (hb : st.objs[o]? = some b) :
    Live S g k ρ (swapGhost st o b) d := by
  have fine : Fine g.S g.T k ρ (swapGhost st o b) :=
    ⟨swapGhost_mem h.fine.mem hb,h.fine.env,h.fine.glob,h.fine.ask⟩
  have settled : Settled g ρ (swapGhost st o b) := by
    rw [settled_iff_objects]
    intro x i z ho hz hl
    by_cases e : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact scalar_ready_none _
    · rw [swapGhost_other e] at hz
      exact settled_iff_objects.mp h.settled x i z ho hz hl
  have arenas : ArenasOk g.S g.T (swapGhost st o b) := h.arenas.frame Objs.le_refl (fun i z a hz ha => by
    by_cases e : i = o
    · subst i; rw [swapGhost_slot hb] at hz; cases hz; exact .inr ⟨o,b,hb,ha⟩
    · rw [swapGhost_other e] at hz; exact .inr ⟨i,z,hz,ha⟩) rfl
  refine ⟨h.toLiveBase.grown_same_env (Grown.refl _) fine rfl rfl settled arenas,h.injective,?_⟩
  intro x i hm hd ho
  obtain ⟨z,hz,hl⟩ := h.alive x i hm hd ho
  obtain ⟨z',hz',_,_,_⟩ := (swapGhost_left hb).objs i z hz
  exact ⟨z',hz',((swapGhost_lasts hb) i z z' hz hz').trans hl⟩

theorem swapGhost_typ_tab {c : Cx} {g : Call} {ρ : Env} {st : St} {o x : Nat} {b : Obj}
    (h : Typ c g ρ st) (tab : Tab c g ρ st)
    (mem : Mem g.S g.T st) (hx : ρ.lookup x = some o)
    (local_ : g.globs ≤ o) (hb : st.objs[o]? = some b) :
    Typ c g ρ (swapGhost st o b) ∧ Tab c g ρ (swapGhost st o b) := by
  let s := swapGhost st o b
  have newMem := swapGhost_mem mem hb
  have left := swapGhost_left hb
  have last := swapGhost_lasts hb
  have typed : Typed g.S g.T s := by
    refine ⟨?_,newMem.node,fun i z hz ht => (newMem.text i z hz ht).1⟩
    intro i z hz
    by_cases e : i = o
    · subst i
      change (swapGhost st o b).objs[o]? = some z at hz
      rw [swapGhost_slot hb] at hz
      cases hz
      exact .inl rfl
    · rw [left.else_ e] at hz
      exact h.typed.fits i z hz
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

#print axioms swapGhost_mem
#print axioms swapGhost_live
#print axioms swapGhost_typ_tab
end Ku.Event.Revised
