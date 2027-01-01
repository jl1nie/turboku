import Ku.EventNew
import Ku.EventTypeKeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A variable write is neither a global write nor a node write.
The existing E Apart witness rules out hot aliases; I must also exclude
cold/non-node out witnesses from the destination or account for them. -/
def VarOutDisjoint (c : Cx) (g : Call) (o : Nat) : Prop :=
  ∀ x d k, g.outs x d k → k.o = o → toNode c.D 20 (c.f.types.getD x .void) = false → False

theorem var_root_typ {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o x : Nat} {v : Val} {t : Ty}
    (h : Typ c g ρ st) (wr : Wr c g ρ st {o := o} v st' {loc := .var x} t)
    (local_ : g.globs ≤ o) (disjoint : VarOutDisjoint c g o) : Typ c g ρ st' := by
  have ty : (g.T o).ty = t := by simpa [tyAt] using wr.ty
  have typed : Typed g.S g.T st' := root_write_typed h.typed wr.mem (ty.symm ▸ wr.new) wr.ok
  refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨e,_,_⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · change n = o at e; omega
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
          change j = o at e0; omega
    exact h.outs x d u old ht r hr (wr.ofNode.mp hn)

theorem var_root_tab {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o x : Nat} {v : Val} {t : Ty}
    (wr : Wr c g ρ st {o := o} v st' {loc := .var x} t)
    (h : Tab c g ρ st) (local_ : g.globs ≤ o) (notNode : (g.T o).node = false) :
    Tab c g ρ st' := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨e,_,_⟩
    · rw [eq] at hr
      exact h.globs n b0.val ⟨k,b0,hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨rfl,hn⟩ := hi
      change k = o at e; omega
  · intro u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,har,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨rfl,_,he⟩
    · rw [eq] at hr
      exact h.nodes b0.val ⟨k,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨bb,hbb,hna⟩ := wr.is.mp hi
      rw [hb0] at hbb; cases hbb
      have hn := (wr.mem.node _ _ hb0).mpr (by simpa using hna)
      rw [notNode] at hn; cases hn

theorem mem_le_same_size {S : World} {T U : Objs} {st : St}
    (h : Mem S T st) (le : Objs.le T U) (size : T.n = U.n) : Mem S U st := by
  refine ⟨h.size.trans size,by rw [← size]; exact h.first,?_,?_,?_,?_,fun nb o ho => by rw [le.2 o (size ▸ ho)]; exact h.bare nb o (size ▸ ho)⟩
  · rw [le.2 0 h.first]; exact h.plain
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact fits_le le (h.fits o b hb)
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact h.node o b hb
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact h.text o b hb

theorem fine_le_same_size {S : World} {T U : Objs} {k : Nat} {ρ : Env} {st : St}
    (h : Fine S T k ρ st) (le : Objs.le T U) (size : T.n = U.n) : Fine S U k ρ st :=
  ⟨mem_le_same_size h.mem le size,h.env.le le,h.glob.le le,h.ask.le le⟩

/-- C set_keeps chooses a grown table. Since unused entries have no
meaning, choose its canonical representative T.push for a fresh name. -/
theorem fresh_set_fine_push {g : Call} {k x : Nat} {ρ : Env} {st : St} {v : Val}
    (h : Fine g.S g.T k ρ st) (fit : Fits g.S false g.T v (g.S.ty k x))
    (fresh : ρ.lookup x = none) :
    Fine g.S (g.T.push ⟨g.S.ty k x,false,false⟩) k (newEnv ρ st x) (newSt st v) := by
  have he : Base.set st ρ x v = .ok (newSt st v,newEnv ρ st x) := by simp [Base.set,fresh,new]
  obtain ⟨U,le,keep⟩ := set_keeps h (fits_relax fit) he
  let V := g.T.push ⟨g.S.ty k x,false,false⟩
  have size : U.n = V.n := by
    rw [← keep.mem.size]
    simp [V,Objs.push,h.mem.size]
  have slotBound : g.T.n < U.n := by simp [size,V,Objs.push]
  have he := keep.env x st.objs.length (new_lookup_self ρ st x)
  have hb := keep.mem.node st.objs.length {val := v} (new_obj_self st v)
  have slot : U g.T.n = ⟨g.S.ty k x,false,false⟩ := by
    rw [h.mem.size] at he hb
    have nn : (U g.T.n).node = false := by cases e : (U g.T.n).node <;> simp_all
    cases eq : U g.T.n with
    | mk t node text =>
      simp only [eq] at he nn
      rw [he.2.1,nn,he.2.2]
  have ul : Objs.le U V := by
    refine ⟨Nat.le_of_eq size,fun o ho => ?_⟩
    by_cases e : o = g.T.n
    · subst o; simp [V,Objs.push,slot]
    · have hlt : o < g.T.n := by simp [V,Objs.push] at size; omega
      simp [V,Objs.push,e,le.2 o hlt]
  exact fine_le_same_size keep ul size

end Ku.Event.Revised
