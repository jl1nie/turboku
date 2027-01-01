import Ku.EventDefLendSlice
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem append_is_old {g : Call} {ρ : Env} {st : St} {l : Loc} {o : Nat} {v : Val}
    (h : Is g ρ st l o) : Is g ρ (newSt st v) l o := by
  cases l <;> try exact h
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,new_obj_forward hb,hn⟩

theorem append_val_old {g : Call} {ρ : Env} {st : St} {v u : Val} {A : VF}
    (h : Val' g ρ st v A) : Val' g ρ (newSt st u) v A := by
  refine ⟨h.empty,h.full,h.loans,?_,?_⟩
  · intro k hk
    obtain ⟨hc,hi⟩ := h.codes k hk
    exact ⟨hc,fun nb p hp => by obtain ⟨l,hl,h⟩ := hi nb p hp; exact ⟨l,hl,append_is_old h⟩⟩
  · intro ha r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good ha r hr
    exact ⟨l,hl,ht,fun hh => new_there (hg hh)⟩

theorem append_var_eq {g : Call} {ρ : Env} {st : St} {u : Val}
    (bound : NewBoundary g ρ st) (x : Nat) : (newSt st u).var ρ x = st.var ρ x := by
  simp only [St.var,Env.obj]
  cases h : ρ.lookup x with
  | none => rfl
  | some o => simp [bind,Got.bind,St.read,St.obj,new_obj_old (bound.vars x o h)]

theorem append_out_back {g : Call} {ρ : Env} {st : St} {x d : Nat} {v u : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (newSt st u) (.out x d) v) : Lies g ρ st (.out x d) v := by
  obtain ⟨k,b,hk,hb,hl,hv⟩ := h
  exact ⟨k,b,hk,by rwa [new_obj_old (bound.outs x d k hk)] at hb,hl,hv⟩

theorem append_glob_back {g : Call} {ρ : Env} {st : St} {n : Nat} {v u : Val}
    (bound : NewBoundary g ρ st)
    (h : Lies g ρ (newSt st u) (.glob n) v) : Lies g ρ st (.glob n) v := by
  obtain ⟨o,b,hi,hb,hl,hv⟩ := h
  have ho : o < st.objs.length := by obtain ⟨rfl,hn⟩ := hi; exact Nat.lt_of_lt_of_le hn bound.globs
  exact ⟨o,b,hi,by rwa [new_obj_old ho] at hb,hl,hv⟩

theorem append_ofNode_old {st : St} {r : Ref} {u : Val} (h : OfNode st r) : OfNode (newSt st u) r := by
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,new_obj_forward hb,hn⟩

theorem append_plain_cov {g : Call} {ρ : Env} {st : St} {u : Val} {f : Fact}
    (h : Cov g ρ st f) (bound : NewBoundary g ρ st)
    (aside : Aside g ρ (newSt st u) f) : Cov g ρ (newSt st u) f := by
  refine ⟨h.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := h.there x hx
    exact ⟨o,b,ho,new_obj_forward hb,hl⟩
  · intro x o b ho hb hl
    rw [new_obj_old (bound.vars x o ho)] at hb
    exact append_val_old (h.vars x o b ho hb hl)
  · intro x d v hx hv r hr
    obtain ⟨l,hl,ht,hg⟩ := h.outs x d v hx (append_out_back bound hv) r hr
    exact ⟨l,hl,ht,fun stale old safe hot => new_there (hg stale (fun h hn => old h (append_ofNode_old hn)) safe hot)⟩
  · intro x l hx
    have hh := h.flags x l hx
    simpa only [Flag,append_var_eq bound] using hh
  · intro l v n hl hv hot stale r hr renew
    exact new_there (h.stale l v n hl (append_glob_back bound hv) hot stale r hr (fun old node => renew old (append_ofNode_old node)))
  · have hh := h.asked
    cases e : f.asked with
    | none => trivial
    | some item =>
      obtain ⟨p,t,L⟩ := item
      rw [e] at hh
      obtain ⟨a,ha,hw,hv⟩ := hh
      exact ⟨a,ha,hw,fun ht => by obtain ⟨u,l,hr,hm⟩ := hv ht; exact ⟨u,l,new_read hr,hm⟩⟩

theorem append_plain_tab {c : Cx} {g : Call} {ρ : Env} {st : St} {u : Val}
    (h : Tab c g ρ st) (bound : NewBoundary g ρ st) :
    Tab c g ρ (newSt st u) := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n v hv r hr
    exact h.globs n v (append_glob_back bound hv) r hr
  · intro v hv r hr
    obtain ⟨o,b,hi,hb,hl,rfl⟩ := hv
    obtain ⟨b',hb',hn⟩ := hi
    rw [hb] at hb'; cases hb'
    have old := new_node_back hb hn
    exact h.nodes b.val ⟨o,b,⟨b,old,hn⟩,old,hl,rfl⟩ r hr

theorem append_plain_typ {c : Cx} {g : Call} {ρ : Env} {st : St} {u : Val}
    (h : Typ c g ρ st) (bound : NewBoundary g ρ st)
    (typed : Typed g.S g.T (newSt st u)) :
    Typ c g ρ (newSt st u) := by
  refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    exact ⟨b,new_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    exact ⟨b,new_obj_forward hb,hl⟩
  · intro x d v hv ht r hr hn
    have old : Lies' g ρ st (.out x d) v := by
      rcases hv with hv | ⟨x',d',n,e,hf,hg⟩
      · exact .inl (append_out_back bound hv)
      · exact .inr ⟨x',d',n,e,hf,append_glob_back bound hg⟩
    obtain ⟨b,hb,hn⟩ := hn
    exact h.outs x d v old ht r hr ⟨b,new_node_back hb hn,hn⟩

#print axioms append_plain_cov
#print axioms append_plain_tab
#print axioms append_plain_typ
end Ku.Event.Revised
