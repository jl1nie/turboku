import Ku.EventMoreFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem empty_root_not_list {st : St} {o : Nat} {a : Base.At} {l : List Val} {k : Nat}
    (empty : st.read {o := o} = .ok .none)
    (read : st.read a = .ok (.list l k)) : a.o ≠ o := by
  intro eq
  obtain ⟨b,hb,_,hv⟩ := read_get empty
  obtain ⟨b',hb',_,hv'⟩ := read_get read
  rw [eq,hb] at hb'; cases hb'
  have bv : b.val = .none := by simpa [Val.get] using hv
  rw [bv] at hv'
  cases ha : a.way with
  | nil => simp [ha,Val.get] at hv'
  | cons w r => cases w <;> simp [ha,Val.get,Val.sel,Got.bind] at hv'

theorem More.empty_list_distinct {g : Call} {ρ : Env} {st : St} {f : Fact}
    {p : Place} {o : Nat} {a : Base.At}
    (h : More g ρ st f) (hm : f.more = some p)
    (empty : st.read {o := o} = .ok .none)
    (hp : st.place ρ p = .ok (a,st)) : a.o ≠ o := by
  obtain ⟨_,hh⟩ := h p hm
  obtain ⟨b,l,k,room,t,v,hp',hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
  rw [hp] at hp'; cases hp'
  exact empty_root_not_list empty hr

theorem More.empty_root_distinct {g : Call} {ρ : Env} {st : St} {f : Fact}
    {p : Place} {o : Nat}
    (h : More g ρ st f) (hm : f.more = some p)
    (empty : st.read {o := o} = .ok .none) :
    ¬ (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) := by
  intro root
  obtain ⟨shape,hh⟩ := h p hm
  obtain ⟨a,l,k,room,t,v,hp,hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
  have hpath : st.at_ ρ false {o := o} p.way = .ok (a,st) := by
    rcases root with ho | ⟨x,ho,hx⟩
    · simpa [St.place,ho,bind,Got.bind] using hp
    · simpa [St.place,ho,Env.obj,hx,bind,Got.bind] using hp
  rcases shape with parts | ⟨w,hw,parts⟩
  · exact empty_root_not_list empty hr (at_parts_obj parts hpath)
  · rw [hw] at hpath
    simp [St.at_,empty,bind,Got.bind] at hpath

/-- If a variable had no value before its assignment, it could not
have been the root or containing object of an existing More record. -/
theorem More.write_empty_root {g : Call} {ρ : Env} {st s : St} {f f' : Fact}
    {o : Nat} {v : Val}
    (h : More g ρ st f) (size : g.T.n = st.objs.length)
    (empty : st.read {o := o} = .ok .none)
    (hw : st.write {o := o} v = .ok s) (lasts : Lasts st s)
    (keep : f'.more = f.more ∨ f'.more = Option.none) : More g ρ s f' := by
  exact h.write_other size hw lasts keep
    (fun p j hm hp e => h.empty_root_distinct hm (e.symm ▸ empty) hp)
    (fun p b hm hp => h.empty_list_distinct hm empty hp)

#print axioms empty_root_not_list
#print axioms More.write_empty_root
end Ku.Event.Revised
