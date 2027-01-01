import Ku.EventMask
import Ku.EventNew
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem pending_obj_old {st : St} {o : Nat} (h : o < st.objs.length) :
    (pendingSt st).objs[o]? = st.objs[o]? := by simp [pendingSt,List.getElem?_append,h]

theorem pending_obj_new (st : St) :
    (pendingSt st).objs[st.objs.length]? = some {val := .none, arena := some st.last} := by simp [pendingSt]

theorem pending_obj_forward {st : St} {o : Nat} {b : Obj} (h : st.objs[o]? = some b) :
    (pendingSt st).objs[o]? = some b := by rwa [pending_obj_old (List.getElem?_eq_some_iff.mp h).1]

theorem pending_obj_cases {st : St} {o : Nat} {b : Obj}
    (h : (pendingSt st).objs[o]? = some b) :
    st.objs[o]? = some b ∨ o = st.objs.length ∧ b = {val := .none, arena := some st.last} := by
  by_cases hlt : o < st.objs.length
  · exact .inl (by rwa [pending_obj_old hlt] at h)
  · have hh := (List.getElem?_eq_some_iff.mp h).1
    simp [pendingSt] at hh
    have e : o = st.objs.length := by omega
    subst o
    rw [pending_obj_new] at h; cases h
    exact .inr ⟨rfl,rfl⟩

theorem pending_read_old {st : St} {a : Base.At} {v : Val} (h : st.read a = .ok v) :
    (pendingSt st).read a = .ok v := by
  obtain ⟨b,hb,hl,hv⟩ := read_get h
  simp [St.read,St.obj,pending_obj_forward hb,hl,bind,Got.bind,hv]

theorem pending_reach_back {st : St} {r k : Ref} (h : Reach (pendingSt st) r k) :
    Reach st r k := by
  induction h with
  | here => exact .here
  | on prev hb hn hr ih =>
    rcases pending_obj_cases hb with old | ⟨_,rfl⟩
    · exact .on ih old hn hr
    · cases hr

theorem pending_there_old {st : St} {r : Ref} (h : There st r) :
    There (pendingSt st) r := by
  intro k hk
  obtain ⟨v,hv,hn,hs⟩ := h k (pending_reach_back hk)
  exact ⟨v,pending_read_old hv,hn,hs⟩

theorem pending_is_old {g : Call} {ρ : Env} {st : St} {l : Loc} {o : Nat}
    (h : Is g ρ st l o) : Is g ρ (pendingSt st) l o := by
  cases l <;> try exact h
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,pending_obj_forward hb,hn⟩

theorem pending_val_old {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) : Val' g ρ (pendingSt st) v A := by
  refine ⟨h.empty,h.full,h.loans,?_,?_⟩
  · intro k hk
    obtain ⟨hc,hi⟩ := h.codes k hk
    exact ⟨hc,fun nb p hp => by obtain ⟨l,hl,h⟩ := hi nb p hp; exact ⟨l,hl,pending_is_old h⟩⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,ht,fun h => pending_there_old (hg h)⟩

theorem pending_var_eq {g : Call} {ρ : Env} {st : St}
    (bound : NewBoundary g ρ st) (x : Nat) :
    (pendingSt st).var ρ x = st.var ρ x := by
  simp only [St.var,Env.obj]
  cases h : ρ.lookup x with
  | none => rfl
  | some o => simp [bind,Got.bind,St.read,St.obj,pending_obj_old (bound.vars x o h)]

theorem pending_out_back {g : Call} {ρ : Env} {st : St} {x d : Nat} {v : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (pendingSt st) (.out x d) v) : Lies g ρ st (.out x d) v := by
  obtain ⟨k,b,hk,hb,hl,hv⟩ := h
  exact ⟨k,b,hk,by rwa [pending_obj_old (bound.outs x d k hk)] at hb,hl,hv⟩

theorem pending_glob_back {g : Call} {ρ : Env} {st : St} {n : Nat} {v : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (pendingSt st) (.glob n) v) : Lies g ρ st (.glob n) v := by
  obtain ⟨o,b,hi,hb,hl,hv⟩ := h
  have ho : o < st.objs.length := by obtain ⟨rfl,hn⟩ := hi; exact Nat.lt_of_lt_of_le hn bound.globs
  exact ⟨o,b,hi,by rwa [pending_obj_old ho] at hb,hl,hv⟩

theorem pending_ofNode_old {st : St} {r : Ref} (h : OfNode st r) :
    OfNode (pendingSt st) r := by
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,pending_obj_forward hb,hn⟩

theorem pending_alloc_cov {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (bound : NewBoundary g ρ st)
    (aside : Aside g ρ (pendingSt st) f) : Cov g ρ (pendingSt st) f := by
  refine ⟨h.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := h.there x hx
    exact ⟨o,b,ho,pending_obj_forward hb,hl⟩
  · intro x o b ho hb hl
    rw [pending_obj_old (bound.vars x o ho)] at hb
    exact pending_val_old (h.vars x o b ho hb hl)
  · intro x d v hx hv r hr
    obtain ⟨l,hl,ht,hg⟩ := h.outs x d v hx (pending_out_back bound hv) r hr
    exact ⟨l,hl,ht,fun stale old safe hot => pending_there_old (hg stale (fun h hn => old h (pending_ofNode_old hn)) safe hot)⟩
  · intro x l hx
    have hh := h.flags x l hx
    simpa only [Flag,pending_var_eq bound] using hh
  · intro l v n hl hv hot stale r hr renew
    exact pending_there_old (h.stale l v n hl (pending_glob_back bound hv) hot stale r hr (fun old node => renew old (pending_ofNode_old node)))
  · have hh := h.asked
    cases e : f.asked with
    | none => trivial
    | some item =>
      obtain ⟨p,t,L⟩ := item
      rw [e] at hh
      obtain ⟨a,ha,hw,hv⟩ := hh
      exact ⟨a,ha,hw,fun ht => by obtain ⟨u,l,hr,hm⟩ := hv ht; exact ⟨u,l,pending_read_old hr,hm⟩⟩

theorem pending_alloc_cov_marks {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : Cov g ρ st f) (bound : NewBoundary g ρ st)
    (aside : Aside g ρ (pendingSt st) {f with marks := m}) : Cov g ρ (pendingSt st) {f with marks := m} := by
  refine ⟨h.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := h.there x hx
    exact ⟨o,b,ho,pending_obj_forward hb,hl⟩
  · intro x o b ho hb hl
    rw [pending_obj_old (bound.vars x o ho)] at hb
    exact pending_val_old (h.vars x o b ho hb hl)
  · intro x d v hx hv r hr
    obtain ⟨l,hl,ht,hg⟩ := h.outs x d v hx (pending_out_back bound hv) r hr
    exact ⟨l,hl,ht,fun stale old safe hot => pending_there_old (hg stale (fun h hn => old h (pending_ofNode_old hn)) safe hot)⟩
  · intro x l hx
    have hh := h.flags x l hx
    simpa only [Flag,pending_var_eq bound] using hh
  · intro l v n hl hv hot stale r hr renew
    exact pending_there_old (h.stale l v n hl (pending_glob_back bound hv) hot stale r hr (fun old node => renew old (pending_ofNode_old node)))
  · have hh := h.asked
    cases e : f.asked with
    | none => trivial
    | some item =>
      obtain ⟨p,t,L⟩ := item
      rw [e] at hh
      obtain ⟨a,ha,hw,hv⟩ := hh
      exact ⟨a,ha,hw,fun ht => by obtain ⟨u,l,hr,hm⟩ := hv ht; exact ⟨u,l,pending_read_old hr,hm⟩⟩

theorem pending_alloc_tab {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : Tab c g ρ st) (bound : NewBoundary g ρ st) :
    Tab c g ρ (pendingSt st) := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n v hv r hr
    exact h.globs n v (pending_glob_back bound hv) r hr
  · intro v hv r hr
    obtain ⟨o,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨b',hb',hn⟩ := hi
    rw [hb] at hb'; cases hb'
    rcases pending_obj_cases hb with old | ⟨_,rfl⟩
    · exact h.nodes b.val ⟨o,b,⟨b,old,hn⟩,old,hl,rfl⟩ r hr
    · cases hr

theorem pending_alloc_typed {g : Call} {st : St}
    (h : Typed g.S g.T st) (kind : (g.T st.objs.length).node = true)
    (text : (g.T st.objs.length).text = false) :
    Typed g.S g.T (pendingSt st) := by
  refine ⟨?_,?_,?_⟩
  · intro o b hb
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.fits o b old
    · exact .inl rfl
  · intro o b hb
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.node o b old
    · simp [kind]
  · intro o b hb ht
    rcases pending_obj_cases hb with old | ⟨rfl,rfl⟩
    · exact h.text o b old ht
    · rw [text] at ht; cases ht

/-- Old refs have old addresses (H); the fresh node therefore cannot
appear as an old value's target. This is needed even for bad contents. -/
def OldRefBounds (st : St) : Prop :=
  ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∀ r ∈ refs b.val, r.o < st.objs.length

theorem fits_refs_bounds {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty} {r : Ref}
    (h : Fits S H T v t) (hr : r ∈ refs v) : r.o < T.n := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | own _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | alt _ h1 _ ih =>
    obtain ⟨n,v,t,g1,g2,_,g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    exact ih n v t g1 g2 g4
  | arr _ _ ih =>
    obtain ⟨v,hv,hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    exact ih v hv hr
  | list _ _ _ ih =>
    obtain ⟨v,hv,hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hv
    exact ih n v (.inl (by rintro rfl; cases hr)) hn hr
  | lent ho => rw [refs_ref (by simp)] at hr; cases List.mem_singleton.mp hr; exact ho
  | shared ho => rw [refs_ref (by simp)] at hr; cases List.mem_singleton.mp hr; exact ho
  | @slice o w n t m wr s b ho _ _ _ =>
    by_cases hz : o = 0 ∧ w = [] ∧ some s = some (0,0)
    · obtain ⟨rfl,rfl,hs⟩ := hz
      cases Option.some.inj hs
      cases hr
    · rw [refs_ref hz] at hr
      cases List.mem_singleton.mp hr
      exact ho
  | _ => simp [refs] at hr

theorem oldRefBounds_of_mem {S : World} {T : Objs} {st : St} (h : Mem S T st) :
    OldRefBounds st := by
  intro o b hb r hr
  rw [h.size]
  exact fits_refs_bounds (h.fits o b hb) hr

theorem pending_alloc_typ {c : Cx} {g : Call} {ρ : Env} {st : St}
    (h : Typ c g ρ st) (bound : NewBoundary g ρ st)
    (kind : (g.T st.objs.length).node = true)
    (oldRefs : OldRefBounds st) : Typ c g ρ (pendingSt st) := by
  have text : (g.T st.objs.length).text = false := by
    cases e : (g.T st.objs.length).text
    · rfl
    · rw [h.text _ e] at kind; cases kind
  refine {h with typed := pending_alloc_typed h.typed kind text,full := ?_,first := ?_,outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    exact ⟨b,pending_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    exact ⟨b,pending_obj_forward hb,hl⟩
  · intro x d v hv ht r hr hn
    have ⟨old,limit⟩ : Lies' g ρ st (.out x d) v ∧ r.o < st.objs.length := by
      rcases hv with hv | ⟨x',d',n,e,hf,hg⟩
      · have old := pending_out_back bound hv
        obtain ⟨k,b,hk,hb,hl,hv⟩ := old
        exact ⟨.inl ⟨k,b,hk,hb,hl,hv⟩,oldRefs _ _ hb _ (refs_of hv _ hr)⟩
      · have old := pending_glob_back bound hg
        obtain ⟨o,b,hi,hb,hl,hv⟩ := old
        exact ⟨.inr ⟨x',d',n,e,hf,⟨o,b,hi,hb,hl,hv⟩⟩,oldRefs _ _ hb _ (by rwa [← hv])⟩
    obtain ⟨b,hb,hn⟩ := hn
    rw [pending_obj_old limit] at hb
    exact h.outs x d v old ht r hr ⟨b,hb,hn⟩

theorem pending_alloc_at {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    (h : At c g ρ st f) (bound : NewBoundary g ρ st)
    (kind : (g.T st.objs.length).node = true) (oldRefs : OldRefBounds st)
    (aside : Aside g ρ (pendingSt st) f) : At c g ρ (pendingSt st) f :=
  ⟨pending_alloc_cov h.cov bound aside,pending_alloc_typ h.typ bound kind oldRefs,pending_alloc_tab h.tab bound⟩

#print axioms oldRefBounds_of_mem
#print axioms pending_alloc_cov
#print axioms pending_alloc_typ
#print axioms pending_alloc_tab
#print axioms pending_alloc_at
end Ku.Event.Revised
