import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem at_parts_env {st s end_ : St} {ρ ρ' : Env} {a b : Base.At} {w : List Step}
    {more : Bool} (parts : PartSteps w) (h : st.at_ ρ more a w = .ok (b,end_)) :
    s.at_ ρ' more a w = .ok (b,s) := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons q w ih =>
    obtain ⟨n,rfl⟩ := parts q (List.mem_cons_self ..)
    exact ih (fun q hq => parts q (List.mem_cons_of_mem _ hq)) h

/-- The strong place resolves using its root lookup and, if there is
a leading .to, one root read. Retaining those two facts is sufficient
even when other memory or the environment changes. -/
theorem place_more_frame {st s : St} {ρ ρ' : Env} {a : Base.At} {p : Place}
    (shape : MorePlace p) (place : st.place ρ p = .ok (a,st))
    (lookup : ∀ x, p.root = .var x → ρ'.lookup x = ρ.lookup x)
    (rootRead : ∀ o v, (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) →
      st.read {o := o} = .ok v → s.read {o := o} = .ok v) :
    s.place ρ' p = .ok (a,s) := by
  obtain ⟨o,root,hpath⟩ := place_ok place
  have hr : s.at_ ρ' false {o := o} p.way = .ok (a,s) := by
    rcases shape with parts | ⟨w,hw,parts⟩
    · exact at_parts_env parts hpath
    · rw [hw] at hpath ⊢
      simp only [St.at_,bind] at hpath ⊢
      obtain ⟨v,hv,ht⟩ := Got.bind_ok hpath
      have hv' := rootRead o v root hv
      rw [hv']
      simp only [Got.bind]
      cases v <;> try (simp at ht; done)
      exact at_parts_env parts ht
  rcases root with hg | ⟨x,hx,ho⟩
  · simp [St.place,hg,bind,Got.bind,hr]
  · simp [St.place,hx,Env.obj,lookup x hx,ho,bind,Got.bind,hr]

end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem More.transport {g g' : Call} {ρ ρ' : Env} {st s : St} {f f' : Fact}
    (h : More g ρ st f) (grow : Grown g g')
    (size : g.T.n = st.objs.length)
    (keep : f'.more = f.more ∨ f'.more = Option.none)
    (lookup : ∀ p x, f.more = some p → p.root = .var x → ρ'.lookup x = ρ.lookup x)
    (rootRead : ∀ p o v, f.more = some p →
      (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) →
      st.read {o := o} = .ok v → s.read {o := o} = .ok v)
    (listRead : ∀ p a l k, f.more = some p → st.place ρ p = .ok (a,st) →
      st.read a = .ok (.list l k) → s.read a = .ok (.list l k)) :
    More g' ρ' s f' := by
  rcases keep with keep | keep
  · intro p hp
    have hm : f.more = some p := keep.symm.trans hp
    obtain ⟨shape,hh⟩ := h p hm
    obtain ⟨a,l,k,room,t,v,hp0,hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
    have hp' := place_more_frame shape hp0 (lookup p · hm ·)
      (fun o v ho hr => rootRead p o v hm ho hr)
    have hr' := listRead p a l k hm hp0 hr
    have bound : a.o < g.T.n := by
      obtain ⟨b,hb,_,_⟩ := read_get hr
      rw [size]
      exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨U,rfl,le⟩ := grow
    refine ⟨shape,fun s' same => ⟨a,l,k,room,t,v,?_,?_,?_,hb,hv,hn,fits_le le hfit⟩⟩
    · exact (more_place_replay shape same hp').1
    · simpa only [St.read,St.obj,same] using hr'
    · simpa only [le.2 a.o bound] using ht
  · exact More.none keep

theorem new_read_same {st : St} {a : Base.At} {u v : Val}
    (h : st.read a = .ok u) : (newSt st v).read a = .ok u := by
  obtain ⟨b,hb,hl,hg⟩ := read_get h
  have hb' := new_obj_forward (v := v) hb
  simp [St.read,St.obj,hb',hl,bind,Got.bind,hg]

/-- begin and new variable allocation preserve the recorded extra slot
when the new variable is not the root of that recorded place. No
restriction on the new value itself is needed. -/
theorem More.new_env {g g' : Call} {ρ : Env} {st : St} {f f' : Fact} {v : Val} {x : Nat}
    (h : More g ρ st f) (grow : Grown g g')
    (size : g.T.n = st.objs.length)
    (keep : f'.more = f.more ∨ f'.more = Option.none)
    (root : ∀ p, f.more = some p → p.root ≠ .var x) :
    More g' (newEnv ρ st x) (newSt st v) f' := by
  refine h.transport grow size keep ?_ ?_ ?_
  · intro p y hm hy
    have ne : y ≠ x := by intro eq; subst y; exact root p hm hy
    exact new_lookup_other ne
  · intro p o v hm ho hr
    exact new_read_same hr
  · intro p a l k hm hp hr
    exact new_read_same hr

/-- Any real write whose other objects' live bits are not changed,
and whose destination is distinct from the object being read, preserves
the exact read. This includes numeric assignment to an existing slot. -/
theorem write_read_other {st s : St} {a b : Base.At} {x u : Val}
    (hw : st.write a x = .ok s) (lasts : Lasts st s)
    (other : b.o ≠ a.o) (hr : st.read b = .ok u) :
    s.read b = .ok u := by
  obtain ⟨obj,hobj,hl,hget⟩ := read_get hr
  obtain ⟨obj',hobj',_,h⟩ := (write_objs hw).2 _ _ hobj
  have hl' := (lasts b.o obj obj' hobj hobj').trans hl
  rcases h with ⟨_,he⟩ | ⟨bad,_,_⟩
  · simp [St.read,St.obj,hobj',hl',he,bind,Got.bind,hget]
  · exact (other bad).elim

theorem More.write_other {g : Call} {ρ : Env} {st s : St} {f f' : Fact} {a : Base.At} {v : Val}
    (h : More g ρ st f) (size : g.T.n = st.objs.length)
    (write : st.write a v = .ok s) (lasts : Lasts st s)
    (keep : f'.more = f.more ∨ f'.more = Option.none)
    (root : ∀ p o, f.more = some p →
      (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) → o ≠ a.o)
    (list : ∀ p b, f.more = some p → st.place ρ p = .ok (b,st) → b.o ≠ a.o) :
    More g ρ s f' := by
  refine h.transport (Grown.refl _) size keep (fun _ _ _ _ => rfl) ?_ ?_
  · intro p o v hm ho hr
    exact write_read_other write lasts (root p o hm ho) hr
  · intro p b l k hm hp hr
    exact write_read_other write lasts (list p b hm hp) hr

#print axioms place_more_frame
#print axioms More.transport
#print axioms new_read_same
#print axioms More.new_env
#print axioms write_read_other
#print axioms More.write_other
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem at_parts_obj {st s : St} {a b : Base.At} {w : List Step} {ρ : Env} {more : Bool}
    (parts : PartSteps w) (h : st.at_ ρ more a w = .ok (b,s)) : b.o = a.o := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons q w ih =>
    obtain ⟨n,rfl⟩ := parts q (List.mem_cons_self ..)
    exact ih (a := {a with way := a.way ++ [.part n],s := Option.none}) (fun q hq => parts q (List.mem_cons_of_mem _ hq)) h

theorem scalar_tyAt_not_list {D : Defs} {t : Ty} {w : List Sel}
    (scalar : t.int = true ∨ t = .bool) :
    tyAt D t w ≠ some (.list n u) := by
  cases w with
  | nil => cases t <;> simp_all [tyAt,Ty.int]
  | cons sel w => cases t <;> cases sel <;> simp_all [tyAt,tySel,Ty.int]

theorem scalar_ref_not_fit {S : World} {T : Objs} {t : Ty}
    (scalar : t.int = true ∨ t = .bool) :
    ¬ Fits S false T (.ref o w wr sl b node) t := by
  intro fit
  cases fit <;> simp_all [Ty.int]

theorem More.scalar_root_distinct {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {p : Place} {o : Nat}
    (h : More g ρ st f) (typ : Typ c g ρ st) (hm : f.more = some p)
    (scalar : (g.T o).ty.int = true ∨ (g.T o).ty = .bool) :
    ¬ (p.root = .glob o ∨ ∃ x, p.root = .var x ∧ ρ.lookup x = some o) := by
  intro root
  obtain ⟨shape,hh⟩ := h p hm
  obtain ⟨a,l,k,room,t,v,hp,hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
  have hpath : st.at_ ρ false {o := o} p.way = .ok (a,st) := by
    rcases root with ho | ⟨x,ho,hx⟩
    · simpa [St.place,ho,bind,Got.bind] using hp
    · simpa [St.place,ho,Env.obj,hx,bind,Got.bind] using hp
  rcases shape with parts | ⟨w,hw,parts⟩
  · have eq := at_parts_obj parts hpath
    rw [eq] at ht
    exact scalar_tyAt_not_list scalar ht
  · rw [hw] at hpath
    simp only [St.at_,bind] at hpath
    obtain ⟨u,hu,hpath⟩ := Got.bind_ok hpath
    cases u <;> try (simp at hpath; done)
    obtain ⟨obj,hobj,_,hget⟩ := read_get hu
    simp only [Val.get,Got.ok.injEq] at hget
    rcases typ.typed.fits o obj hobj with he | hf
    · rw [hget] at he; cases he
    · rw [hget] at hf
      exact scalar_ref_not_fit scalar hf

theorem More.scalar_list_distinct {g : Call} {ρ : Env} {st : St} {f : Fact}
    {p : Place} {o : Nat} {b : Base.At}
    (h : More g ρ st f) (hm : f.more = some p)
    (scalar : (g.T o).ty.int = true ∨ (g.T o).ty = .bool)
    (hp : st.place ρ p = .ok (b,st)) : b.o ≠ o := by
  intro eq
  obtain ⟨shape,hh⟩ := h p hm
  obtain ⟨a,l,k,room,t,v,hp',hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
  rw [hp] at hp'; cases hp'
  rw [eq] at ht
  exact scalar_tyAt_not_list scalar ht

theorem More.new_scalar {S : World} {c : Cx} {g g' : Call} {ρ : Env} {st : St}
    {f f' : Fact} {v : Val} {x k : Nat} {d : List Nat}
    (h : More g ρ st f) (typ : Typ c g ρ st) (live : Live S g k ρ st d)
    (grow : Grown g g') (keep : f'.more = f.more ∨ f'.more = Option.none)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool) :
    More g' (newEnv ρ st x) (newSt st v) f' := by
  refine h.new_env grow live.fine.mem.size.symm keep ?_
  intro p hm he
  obtain ⟨_,hh⟩ := h p hm
  obtain ⟨a,l,n,room,t,v,hp,hr,ht,hb,hv,hn,hfit⟩ := hh st rfl
  cases hx : ρ.lookup x with
  | none => simp [St.place,he,Env.obj,hx,bind,Got.bind] at hp
  | some o =>
    have hty := (live.fine.env x o hx).2.1
    exact h.scalar_root_distinct typ hm (by rwa [hty]) (.inr ⟨x,he,hx⟩)

theorem More.write_scalar {c : Cx} {g : Call} {ρ : Env} {st s : St} {f f' : Fact}
    {o : Nat} {v : Val}
    (h : More g ρ st f) (typ : Typ c g ρ st) (size : g.T.n = st.objs.length)
    (hw : st.write {o := o} v = .ok s) (lasts : Lasts st s)
    (keep : f'.more = f.more ∨ f'.more = Option.none)
    (scalar : (g.T o).ty.int = true ∨ (g.T o).ty = .bool) :
    More g ρ s f' := by
  refine h.write_other size hw lasts keep ?_ ?_
  · intro p o' hm root eq
    subst o'
    exact h.scalar_root_distinct typ hm scalar root
  · intro p b hm hp
    exact h.scalar_list_distinct hm scalar hp

#print axioms More.scalar_root_distinct
#print axioms More.scalar_list_distinct
#print axioms More.new_scalar
#print axioms More.write_scalar
end Ku.Event.Revised
