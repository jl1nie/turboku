import Ku.EventAssignChecked
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

/-- Growing the table does not change what lies in the old store.
Even for text the object has an actual table row, so the old bound
follows from Mem, not a separate mark premise. -/
theorem lies_newVar_back {g : Call} {ρ : Env} {st : St} {l : Loc} {v : Val} {k x : Nat}
    (mem : Mem g.S g.T st)
    (h : Lies (newVarG g k x) ρ st l v) : Lies g ρ st l v := by
  cases l with
  | text =>
    obtain ⟨o,b,ht,hb,hl,hv⟩ := h
    have bound : o < g.T.n := by rw [← mem.size]; exact (List.getElem?_eq_some_iff.mp hb).1
    have eq := (Objs.le_push (T := g.T) (i := ⟨g.S.ty k x,false,false⟩)).2 o bound
    exact ⟨o,b,by simpa only [Is,eq] using ht,hb,hl,hv⟩
  | _ => exact h

/-- No new text entry is inserted when a variable slot is declared.
An old arena name is therefore stable, provided its text witness is
an actual old table row. The static check below avoids fictitious text
witnesses altogether. -/
theorem is_newVar_nontext {g : Call} {ρ : Env} {st : St} {l : Loc} {o k x : Nat}
    (hn : l ≠ .text) (h : Is g ρ st l o) : Is (newVarG g k x) ρ st l o := by
  cases l <;> first | exact h | exact (hn rfl).elim

def arenaNamesCheck (f : Fact) : Bool :=
  f.last.all (fun a => a.1 != .text) &&
    f.marks.all (fun m => m.arenas.all (fun a => a.1 != .text))

theorem mark_newVar_of_check {g : Call} {ρ : Env} {st : St} {m : MF} {a since k x : Nat}
    (mem : Mem g.S g.T st) (h : Mark' g ρ st m a since)
    (check : m.arenas.all (fun a => a.1 != .text) = true) :
    Mark' (newVarG g k x) ρ st m a since := by
  refine ⟨?_,?_,?_⟩
  · rcases h.arena with empty | ⟨l,t,o,hm,hi,ha⟩
    · exact .inl empty
    · have hn : l ≠ .text := by
        have z := List.all_eq_true.mp check (l,t) hm
        simpa using z
      exact .inr ⟨l,t,o,hm,is_newVar_nontext hn hi,ha⟩
  · intro l v hr ht hl r hm ho
    exact h.young l v hr ht (lies_newVar_back mem hl) r hm ho
  · intro l y v hn hl hy r hm ho
    exact h.sure l y v hn (lies_newVar_back mem hl) hy r hm ho

/-- The pre-allocation Aside is obtained from Cov itself: numerical
values have not changed, and marked arena witnesses and Lies transport
over the appended type-table entry. Only the executable non-text
arena-name check is used. -/
theorem aside_newVar_of_cov {g : Call} {ρ : Env} {st : St} {f : Fact} {k x : Nat}
    (mem : Mem g.S g.T st) (h : Cov g ρ st f) (check : arenaNamesCheck f = true) :
    Aside (newVarG g k x) ρ st f := by
  simp only [arenaNamesCheck,Bool.and_eq_true,List.all_eq_true] at check
  refine ⟨⟨?_,?_,?_,?_⟩,h.nums⟩
  · intro l n v j a s hn hl hm
    obtain ⟨m,hm',hv,hmark⟩ := h.marks l n v j a s hn (lies_newVar_back mem hl) hm
    exact ⟨m,hm',hv,mark_newVar_of_check mem hmark (List.all_eq_true.mpr (check.2 _ hm'))⟩
  · obtain ⟨m,hm,hn,hy,hs⟩ := h.made
    exact ⟨m,hm,hn,fun l v hr ht hl r ho hb => hy l v hr ht (lies_newVar_back mem hl) r ho hb,
      fun l y v hn hl hx r hr ho => hs l y v hn (lies_newVar_back mem hl) hx r hr ho⟩
  · intro l v a hr ht hl r hm ho
    obtain ⟨m,hmem,hcl,hy,har⟩ := h.classes l v a hr ht (lies_newVar_back mem hl) r hm ho
    refine ⟨m,hmem,hcl,hy,?_⟩
    rcases har with empty | ⟨l',t,o,hm,hi,ha⟩
    · exact .inl empty
    · have hn : l' ≠ .text := by simpa using check.2 m hmem (l',t) hm
      exact .inr ⟨l',t,o,hm,is_newVar_nontext hn hi,ha⟩
  · rcases h.last with empty | ⟨l,t,o,hm,hi,ha⟩
    · exact .inl empty
    · have hn : l ≠ .text := by simpa using check.1 (l,t) hm
      exact .inr ⟨l,t,o,hm,is_newVar_nontext hn hi,ha⟩

-- Post-write mark/number obligations are still H/I. The old Aside

-- is no longer a field of this shared assignment contract.

structure AssignAfterContracts (c : Cx) (g : Call) (k : Nat) (ρ : Env) (st : St)
    (w : W) (x : Nat) (v : Val) (G : Judge.Got) : Prop where
  entry : ApartEntry c g
  /-- what a value with no arena in it lies in is the arena of no node (`Live.no_arena`); for the others H has to say so -/
  arena : arenaTy c.D (handTy c x) = false ∨ ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o
  newAside : ρ.lookup x = none → Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (gets x G c w).2.f
  existingAside : ∀ s, Base.set st ρ x v = .ok (s,ρ) → Aside g ρ s (gets x G c w).2.f

theorem AssignAfterContracts.noLive {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat} (h : AssignAfterContracts c g k ρ st w x v G)
    (ht : TypCore c g ρ st) (live : Live S g k ρ st d) : ∀ o, ρ.lookup x = some o → NoLiveArenaAt st o := by
  rcases h.arena with h | h
  · intro o ho i b hb e
    have hn := live.no_arena ho (by rw [ht.D,(ht.vars x o ho).1]; exact h) i b hb
    rw [hn] at e; cases e
  · exact h

theorem assign_checked_grow_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    {m : Fun} {e : Ev}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (he : e ∈ m.evs) (hx : x ∈ writesSlot e.what)
    (check : assignSiteCheck c.f m e d w.f = true ∧ arenaNamesCheck w.f = true)
    (contract : AssignAfterContracts c g k ρ st w x v G)
    (ok : Ok c (gets x G c w).2) :
    Safe (Base.set st ρ x v) fun (s,r) =>
      ∃ g', Grown g g' ∧ s.var r x = .ok v ∧
        AtCore c g' r s (gets x G c w).2.f ∧ Live S g' k r s d :=
  assign_checked_core h live fit ready world said full he hx check.1
    ⟨contract.entry,contract.noLive h.typ live,fun _ => aside_newVar_of_cov live.fine.mem h.cov check.2,
      contract.newAside,contract.existingAside⟩ ok

/-- A variable that is there already: no name leads elsewhere afterwards, and a value on its way is still told of by what told of it, if it
does not lead into what the variable had. -/
theorem assign_checked_keep_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o : Nat} {v : Val} {G : Judge.Got} {d : List Nat}
    {m : Fun} {e : Ev}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k x)) (ready : ScalarReady (g.S.ty k x) v)
    (world : g.S.ty k x = handTy c x)
    (said : Said g ρ st v (handTy c x) G.v) (full : G.v.has = .full)
    (he : e ∈ m.evs) (hx : x ∈ writesSlot e.what)
    (check : assignSiteCheck c.f m e d w.f = true ∧ arenaNamesCheck w.f = true)
    (contract : AssignAfterContracts c g k ρ st w x v G)
    (ok : Ok c (gets x G c w).2) (bound : ρ.lookup x = some o) :
    Safe (Base.set st ρ x v) fun (s,r) => r = ρ ∧ AtCore c g ρ s (gets x G c w).2.f ∧ Live S g k ρ s d ∧
      ∀ u t A, Fits g.S false g.T u t → Said g ρ st u t A → Free c {loc := .var x} (turns g.S.D (handTy c x)) A.loans → Said g ρ s u t A := by
  have rule := assign_entry_of_site h.typ he hx check.1
    ⟨contract.entry,contract.noLive h.typ live,fun _ => aside_newVar_of_cov live.fine.mem h.cov check.2,contract.newAside,contract.existingAside⟩
  obtain ⟨b,hb,hl⟩ := live.alive x o rule.mine (rule.notDead o bound) bound
  have apart : Apart c g ρ {loc := .var x} (turns g.S.D (handTy c x)) := apart_mine h.typ live rule.mine rule.entry
  have core := existing_set_no_live_core h live fit ready world said full ⟨⟨o,b,bound,hb,hl⟩,rule.arena,apart⟩ ok rule.existingAside
  cases hs : Base.set st ρ x v with
  | stop => trivial
  | bad _ => rw [hs] at core; exact core.elim
  | ok sr =>
    obtain ⟨s,r⟩ := sr
    rw [hs] at core
    obtain ⟨er,_,ha,hlive⟩ := core
    rw [er] at hs ha hlive
    refine ⟨er,er ▸ ha,er ▸ hlive,fun u t A fu su free => ?_⟩
    have read : st.read {o := o} = .ok b.val := by simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
    have hr : st.var ρ x = .ok b.val := by simpa [St.var,Env.obj,bound,bind,Got.bind] using read
    have same : Same st (st.loses b.val) := same_loses
    obtain ⟨z,write⟩ := read_write_exists (same.read.trans read) v
    have eq : z = s := by simpa [Base.set,bound,hr,bind,Got.bind,write] using hs
    subst eq
    have noArena : NoLiveArenaAt (st.loses b.val) o := by
      intro i b' hb' ha'
      rw [same.objs] at hb'
      exact rule.arena o bound i b' hb' ha'
    have tyeq : (g.T o).ty = handTy c x := (h.typ.vars x o bound).1
    have wr : Wr c g ρ (st.loses b.val) {o := o} v z {loc := .var x} (handTy c x) :=
      ⟨same.mem live.fine.mem,write,whole_write_lasts_dead write noArena,by simpa [tyAt] using tyeq,
        world ▸ fit,variable_way bound,same.tab h.tab,apart,by intro hnode; rw [(h.typ.vars x o bound).2] at hnode; cases hnode⟩
    have su' := Ku.Event.same_said same su
    exact ⟨wr.val_else su'.val (fun r hr => reft_of (refs_sees (fits_relax fu) hr)) (fun _ => .inr free),su'.node⟩

end Ku.Event.Revised
