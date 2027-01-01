import Ku.EventCountShape
import Ku.EventSet
import Ku.EventCarry
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A reference may shorten its slice, never change its address. -/
structure Narrow (r r' : Ref) : Prop where
  obj : r'.o = r.o
  way : r'.way = r.way
  slice : r'.s.isSome = r.s.isSome
  bound : ∀ i k, r'.s = some (i,k) → ∃ n, r.s = some (i,n) ∧ k ≤ n

theorem Narrow.refl (r : Ref) : Narrow r r := ⟨rfl,rfl,rfl,fun _ k h => ⟨k,h,Nat.le_refl _⟩⟩

theorem Narrow.tells {g : Call} {ρ : Env} {r r' : Ref} {l : Loan}
    (h : Narrow r r') (ht : Tells g ρ l r) : Tells g ρ l r' := by
  unfold Tells at *
  rw [h.obj,h.way,h.slice]
  exact ht

theorem Narrow.firm {g : Call} {r r' : Ref} (h : Narrow r r') : Firm g r' ↔ Firm g r := by
  unfold Firm Plain
  rw [h.obj,h.way,h.slice]

/-- The value-level update of length, with no other field changed.
The list version does not modify the backing storage. -/
inductive LenValue : Val → Val → Prop
  | same (v : Val) : LenValue v v
  | slice (h : k ≤ n) : LenValue (.ref o w wr (some (i,n)) b node) (.ref o w wr (some (i,k)) b node)
  | list : LenValue (.list l n) (.list l k)
  | count : eraseCount v = eraseCount v' → LenValue v v'

theorem LenValue.none (h : LenValue v v') : v' = .none ↔ v = .none := by
  cases h <;> try simp
  rename_i he
  constructor
  · rintro rfl
    exact erase_none.mp he
  · rintro rfl
    exact erase_none.mp he.symm

theorem LenValue.int (h : LenValue v v') (hv : v' = .int n) : v = .int n := by
  cases h <;> try simp_all
  rename_i he
  subst v'
  exact erase_int.mp he

theorem LenValue.int_forward (h : LenValue v v') (hv : v = .int n) : v' = .int n := by
  cases h <;> try simp_all
  rename_i he
  subst v
  exact erase_int.mp he.symm

theorem LenValue.alt (h : LenValue v v') (hv : v = .alt t l) : ∃ l', v' = .alt t l' := by
  cases h <;> try simp_all
  rename_i he
  subst v
  exact erase_alt he.symm

theorem LenValue.codes (h : LenValue v v') : codesOf v' = codesOf v := by
  cases h <;> try rfl
  rename_i he
  rw [← erase_codes v',← erase_codes v,he]

theorem LenValue.sel_forward (h : LenValue v v') (hu : v.sel s = .ok u) :
    ∃ u', v'.sel s = .ok u' ∧ LenValue u u' := by
  cases h
  case same => exact ⟨u,hu,.same _⟩
  case slice => cases s <;> cases hu
  case list => exact ⟨u,by cases s <;> exact hu,.same _⟩
  case count he =>
    obtain ⟨u',hs,hr⟩ := erase_sel_forward he hu
    exact ⟨u',hs,.count hr⟩

theorem LenValue.sel_back (h : LenValue v v') (hu : v'.sel s = .ok u') :
    ∃ u, v.sel s = .ok u ∧ LenValue u u' := by
  cases h
  case same => exact ⟨u',hu,.same _⟩
  case slice => cases s <;> cases hu
  case list => exact ⟨u',by cases s <;> exact hu,.same _⟩
  case count he =>
    obtain ⟨u,hs,hr⟩ := erase_sel_forward he.symm hu
    exact ⟨u,hs,.count hr.symm⟩

theorem LenValue.get_forward (h : LenValue v v') (hv : v.get w = .ok u) :
    ∃ u', v'.get w = .ok u' ∧ LenValue u u' := by
  induction w generalizing v v' with
  | nil => cases hv; exact ⟨v',rfl,h⟩
  | cons s w ih =>
    obtain ⟨v0,hv0,hg⟩ := Got.bind_ok hv
    obtain ⟨v1,hv1,hr⟩ := h.sel_forward hv0
    obtain ⟨u',hu',hrel⟩ := ih hr hg
    exact ⟨u',by simp [Val.get,hv1,Got.bind,hu'],hrel⟩

theorem LenValue.get_back (h : LenValue v v') (hv : v'.get w = .ok u') :
    ∃ u, v.get w = .ok u ∧ LenValue u u' := by
  induction w generalizing v v' with
  | nil => cases hv; exact ⟨v,rfl,h⟩
  | cons s w ih =>
    obtain ⟨v1,hv1,hg⟩ := Got.bind_ok hv
    obtain ⟨v0,hv0,hr⟩ := h.sel_back hv1
    obtain ⟨u,hu,hrel⟩ := ih hr hg
    exact ⟨u,by simp [Val.get,hv0,Got.bind,hu],hrel⟩

theorem LenValue.refs (h : LenValue v v') {r' : Ref} (hr : r' ∈ Ku.Cover.refs v') :
    ∃ r, r ∈ Ku.Cover.refs v ∧ Narrow r r' := by
  cases h with
  | same v => exact ⟨r',hr,.refl _⟩
  | list => exact ⟨r',hr,.refl _⟩
  | count he =>
    rw [← erase_refs v',← he,erase_refs v] at hr
    exact ⟨r',hr,.refl _⟩
  | @slice k n o w wr i b node hle =>
    by_cases hz : o = 0 ∧ w = [] ∧ i = 0 ∧ n = 0 ∧ node = false
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hz
      have hk : k = 0 := by omega
      subst k
      simp [Ku.Cover.refs] at hr
    · have hold : Ku.Cover.refs (Val.ref o w wr (some (i,n)) b node) = [⟨o,w,wr,some (i,n),b,node⟩] := by
        by_cases h0 : o = 0 ∧ w = [] ∧ i = 0 ∧ n = 0
        · obtain ⟨rfl,rfl,rfl,rfl⟩ := h0
          cases node <;> simp_all [Ku.Cover.refs]
        · apply refs_ref
          intro ⟨ho,hw,hs⟩
          cases hs
          exact h0 ⟨ho,hw,rfl,rfl⟩
      have hnew : Ku.Cover.refs (Val.ref o w wr (some (i,k)) b node) = [] ∨
          Ku.Cover.refs (Val.ref o w wr (some (i,k)) b node) = [⟨o,w,wr,some (i,k),b,node⟩] := by
        by_cases h0 : o = 0 ∧ w = [] ∧ i = 0 ∧ k = 0
        · obtain ⟨rfl,rfl,rfl,rfl⟩ := h0
          cases node <;> simp [Ku.Cover.refs]
        · exact .inr (refs_ref (by intro ⟨ho,hw,hs⟩; cases hs; exact h0 ⟨ho,hw,rfl,rfl⟩))
      rcases hnew with e | e
      · simp [e] at hr
      · rw [e] at hr
        cases List.mem_singleton.mp hr
        refine ⟨⟨o,w,wr,some (i,n),b,node⟩,by rw [hold]; simp,⟨rfl,rfl,rfl,?_⟩⟩
        intro j len he
        cases he
        exact ⟨n,rfl,hle⟩

/-- Same objects, live bits, and arenas; a length update can only change
values by LenValue. Arena contents must have the same outgoing edges. -/
structure LenFrame (st st' : St) : Prop where
  forward : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, st'.objs[o]? = some b' ∧ b'.live = b.live ∧ b'.arena = b.arena ∧ LenValue b.val b'.val
  back : ∀ (o : Nat) (b' : Obj), st'.objs[o]? = some b' → ∃ b : Obj, st.objs[o]? = some b ∧ b'.live = b.live ∧ b'.arena = b.arena ∧ LenValue b.val b'.val
  node : ∀ (o : Nat) (b b' : Obj), st.objs[o]? = some b → st'.objs[o]? = some b' → b'.arena.isSome = true → refs b'.val = refs b.val
  asked : st'.asked = st.asked
  last : st'.last = st.last

variable {st st' : St}

theorem LenFrame.read_forward (h : LenFrame st st') (hv : st.read a = .ok v) :
    ∃ v', st'.read a = .ok v' ∧ LenValue v v' := by
  obtain ⟨b,hb,hl,hget⟩ := read_get hv
  obtain ⟨b',hb',hl',_,rel⟩ := h.forward a.o b hb
  obtain ⟨v',hg,hr⟩ := rel.get_forward hget
  exact ⟨v',by simp [St.read,St.obj,hb',hl'.trans hl,bind,Got.bind,hg],hr⟩

theorem LenFrame.read_back (h : LenFrame st st') (hv : st'.read a = .ok v') :
    ∃ v, st.read a = .ok v ∧ LenValue v v' := by
  obtain ⟨b',hb',hl',hget⟩ := read_get hv
  obtain ⟨b,hb,hl,_,rel⟩ := h.back a.o b' hb'
  obtain ⟨v,hg,hr⟩ := rel.get_back hget
  exact ⟨v,by simp [St.read,St.obj,hb,hl.symm.trans hl',bind,Got.bind,hg],hr⟩

theorem LenFrame.is (h : LenFrame st st') : Is g ρ st' l o ↔ Is g ρ st l o := by
  cases l <;> try rfl
  constructor
  · rintro ⟨b',hb',ha'⟩
    obtain ⟨b,hb,_,ha,_⟩ := h.back o b' hb'
    exact ⟨b,hb,by rwa [← ha]⟩
  · rintro ⟨b,hb,ha⟩
    obtain ⟨b',hb',_,ha',_⟩ := h.forward o b hb
    exact ⟨b',hb',by rwa [ha']⟩

theorem LenFrame.ofNode (h : LenFrame st st') (hn : Narrow r r') :
    OfNode st' r' ↔ OfNode st r := by
  unfold OfNode
  rw [hn.obj]
  constructor
  · rintro ⟨b',hb',ha'⟩
    obtain ⟨b,hb,_,ha,_⟩ := h.back r.o b' hb'
    exact ⟨b,hb,by rwa [← ha]⟩
  · rintro ⟨b,hb,ha⟩
    obtain ⟨b',hb',_,ha',_⟩ := h.forward r.o b hb
    exact ⟨b',hb',by rwa [ha']⟩

theorem LenFrame.leads (h : LenFrame st st') (hn : Narrow r r') (hl : Leads st r) : Leads st' r' := by
  obtain ⟨v,hv,hne,hslots⟩ := hl
  obtain ⟨v',hv',hrel⟩ := h.read_forward hv
  refine ⟨v',by rwa [hn.obj,hn.way],fun he => hne (hrel.none.mp he),?_⟩
  intro i k hk j hj
  obtain ⟨n,hn0,hle⟩ := hn.bound i k hk
  obtain ⟨u,hu,hne0⟩ := hslots i n hn0 j (Nat.lt_of_lt_of_le hj hle)
  obtain ⟨u',hu',huRel⟩ := hrel.sel_forward hu
  exact ⟨u',hu',fun he => hne0 (huRel.none.mp he)⟩

theorem LenFrame.reach (h : LenFrame st st') (hn : Narrow r r')
    (hk : Reach st' r' k') : ∃ k, Reach st r k ∧ Narrow k k' := by
  induction hk with
  | here => exact ⟨r,.here,hn⟩
  | @on k b' l h1 hb' ha' hm ih =>
    obtain ⟨k0,hk0,hrel⟩ := ih
    obtain ⟨b,hb,_,ha,_⟩ := h.back k.o b' hb'
    have hr := h.node k.o b b' hb hb' ha'
    rw [hr] at hm
    exact ⟨l,.on hk0 (by rwa [← hrel.obj]) (by rwa [← ha]) hm,.refl _⟩

theorem LenFrame.there (h : LenFrame st st') (hn : Narrow r r') (ht : There st r) : There st' r' := by
  intro k' hk'
  obtain ⟨k,hk,hr⟩ := h.reach hn hk'
  exact h.leads hr (ht k hk)

theorem LenFrame.lies (h : LenFrame st st') (hv : Lies g ρ st' l v') :
    ∃ v, Lies g ρ st l v ∧ LenValue v v' := by
  cases l with
  | out x d =>
    obtain ⟨k,b',hk,hb',hl',hg⟩ := hv
    obtain ⟨b,hb,hl,_,rel⟩ := h.back k.o b' hb'
    obtain ⟨v,hv,hrel⟩ := rel.get_back hg
    exact ⟨v,⟨k,b,hk,hb,hl.symm.trans hl',hv⟩,hrel⟩
  | _ =>
    all_goals
      obtain ⟨o,b',hi,hb',hl',rfl⟩ := hv
      obtain ⟨b,hb,hl,_,rel⟩ := h.back o b' hb'
      exact ⟨b.val,⟨o,b,h.is.mp hi,hb,hl.symm.trans hl',rfl⟩,rel⟩

theorem LenFrame.var_back (h : LenFrame st st') (hv : st'.var ρ x = .ok v') :
    ∃ v, st.var ρ x = .ok v ∧ LenValue v v' := by
  obtain ⟨o,b',ho,hb',hl',rfl⟩ := var_ok ρ st' hv
  obtain ⟨b,hb,hl,_,rel⟩ := h.back o b' hb'
  exact ⟨b.val,by simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl.symm.trans hl',bind,Got.bind,Val.get],rel⟩

theorem LenFrame.var_forward (h : LenFrame st st') (hv : st.var ρ x = .ok v) :
    ∃ v', st'.var ρ x = .ok v' ∧ LenValue v v' := by
  obtain ⟨o,b,ho,hb,hl,rfl⟩ := var_ok ρ st hv
  obtain ⟨b',hb',hl',_,rel⟩ := h.forward o b hb
  exact ⟨b'.val,by simp [St.var,Env.obj,ho,St.read,St.obj,hb',hl'.trans hl,bind,Got.bind,Val.get],rel⟩

theorem LenFrame.val (h : LenFrame st st') (hv : LenValue v v') (ha : Val' g ρ st v A) :
    Val' g ρ st' v' A := by
  refine ⟨fun he => hv.none.mpr (ha.empty he),fun he hnone => ha.full he (hv.none.mp hnone),?_,?_,?_⟩
  · intro nb r' hr'
    obtain ⟨r,hr,hrel⟩ := hv.refs hr'
    obtain ⟨l,hl,ht⟩ := ha.loans nb r hr
    exact ⟨l,hl,hrel.tells ht⟩
  · intro c hc
    rw [hv.codes] at hc
    obtain ⟨h1,h2⟩ := ha.codes c hc
    exact ⟨h1,fun nb p hp => by obtain ⟨l,hl,hi⟩ := h2 nb p hp; exact ⟨l,hl,h.is.mpr hi⟩⟩
  · intro e r' hr'
    obtain ⟨r,hr,hrel⟩ := hv.refs hr'
    obtain ⟨l,hl,ht,hgood⟩ := ha.good e r hr
    refine ⟨l,hl,hrel.tells ht,fun h' => h.there hrel (hgood ?_)⟩
    exact h'.imp id hrel.firm.mp

#print axioms Narrow.tells
#print axioms LenValue.refs
#print axioms LenFrame.there
#print axioms LenFrame.val
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {st st' : St}

theorem LenFrame.flag (h : LenFrame st st') (hf : Flag ρ st x l) : Flag ρ st' x l := by
  cases l with
  | none =>
    intro v' hv'
    obtain ⟨v,hv,rel⟩ := h.var_back hv'
    rcases hf v hv with he | he
    · exact .inl (rel.none.mpr he)
    · exact .inr (rel.int_forward he)
  | some l =>
    intro n hn hn0 y hy
    obtain ⟨v,hv,rel⟩ := h.var_back hn
    have he := rel.int rfl
    subst v
    obtain ⟨u,hu,hne⟩ := hf n hv hn0 y hy
    obtain ⟨u',hu',hrel⟩ := h.var_forward hu
    exact ⟨u',hu',fun e => hne (hrel.none.mp e)⟩

theorem LenFrame.asked_cov (h : LenFrame st st') {f : Fact}
    (ha : Asked g ρ st f.asked) : Asked g ρ st' f.asked := by
  cases he : f.asked with
  | none => trivial
  | some z =>
    obtain ⟨p,tags,v⟩ := z
    rw [he] at ha
    simp only [Asked] at ha ⊢
    obtain ⟨a,ha,hw,ht⟩ := ha
    refine ⟨a,by rwa [h.asked],hw,?_⟩
    intro hn
    obtain ⟨t,l,hr,hm⟩ := ht hn
    obtain ⟨u,hu,rel⟩ := h.read_forward hr
    obtain ⟨l',he⟩ := rel.alt rfl
    rw [he] at hu
    exact ⟨t,l',hu,hm⟩

/-- Memory facts, loan paths, and all references reachable through nodes
survive the length edit. The H/I fields are passed separately, as in E. -/
theorem LenFrame.cov (h : LenFrame st st') {f : Fact} {ns : Num.State}
    (hc : Cov g ρ st f) (aside : Aside g ρ st' {f with nums := ns}) :
    Cov g ρ st' {f with nums := ns} := by
  refine ⟨hc.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := hc.there x hx
    obtain ⟨b',hb',hl',_,_⟩ := h.forward o b hb
    exact ⟨o,b',ho,hb',hl'.trans hl⟩
  · intro x o b' ho hb' hl'
    obtain ⟨b,hb,hl,_,rel⟩ := h.back o b' hb'
    exact h.val rel (hc.vars x o b ho hb (hl.symm.trans hl'))
  · intro x d v' hot hv' r' hr'
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨a,hm,ht,hgood⟩ := hc.outs x d v hot hv r hr
    refine ⟨a,hm,hn.tells ht,fun hs ho hf hhot => h.there hn (hgood hs ?_ hf (hhot.imp id hn.firm.mp))⟩
    exact fun old node => ho old ((h.ofNode hn).mpr node)
  · intro x l hx
    exact h.flag (hc.flags x l hx)
  · intro l v' n he hv' hot stale r' hr' old
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    exact h.there hn (hc.stale l v n he hv hot stale r hr (fun o node => old o ((h.ofNode hn).mpr node)))
  · exact h.asked_cov hc.asked

theorem LenFrame.tab (h : LenFrame st st') (ht : Tab c g ρ st) : Tab c g ρ st' := by
  refine ⟨?_,?_,ht.only,ht.onlyN⟩
  · intro n v' hv' r' hr'
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨l,hl,hh⟩ := ht.globs n v hv r hr
    exact ⟨l,hl,hn.tells hh⟩
  · intro v' hv' r' hr'
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨l,hl,hh⟩ := ht.nodes v hv r hr
    exact ⟨l,hl,hn.tells hh⟩

theorem LenFrame.typ (h : LenFrame st st') (ht : Typ c g ρ st)
    (fit : ∀ o b', st'.objs[o]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T o).ty) :
    Typ c g ρ st' := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.text,ht.globs,?_⟩
  · refine ⟨fun o b hb => by by_cases hn : b.val = .none; exact .inl hn; exact .inr (fit o b hb hn),?_,?_⟩
    · intro o b' hb'
      obtain ⟨b,hb,_,ha,_⟩ := h.back o b' hb'
      rw [ha]; exact ht.typed.node o b hb
    · intro o b' hb' hh
      obtain ⟨b,hb,_,_,_⟩ := h.back o b' hb'
      exact ht.typed.text o b hb hh
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    obtain ⟨b',hb',hl',_,rel⟩ := h.forward n b hb
    exact ⟨b',hb',hl'.trans hl,fun he => hv (rel.none.mp he)⟩
  · obtain ⟨b,hb,hl⟩ := ht.first
    obtain ⟨b',hb',hl',_,_⟩ := h.forward 0 b hb
    exact ⟨b',hb',hl'.trans hl⟩
  · intro x d v' hv' hn r' hr' node
    rcases hv' with hv' | ⟨x',d',n,he,hf,hv'⟩
    · obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr,hrel⟩ := rel.refs hr'
      exact ht.outs x d v (.inl hv) hn r hr ((h.ofNode hrel).mp node)
    · obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr,hrel⟩ := rel.refs hr'
      exact ht.outs x d v (.inr ⟨x',d',n,he,hf,hv⟩) hn r hr ((h.ofNode hrel).mp node)

theorem root_len_frame {o : Nat} {b : Obj} {v : Val}
    (hb : st.objs[o]? = some b)
    (hw : st.write {o := o} v = .ok st') (arena : NoArenaAt st o)
    (rel : LenValue b.val v) (node : b.arena.isSome = true → refs v = refs b.val) :
    LenFrame st st' := by
  have lasts := whole_write_lasts hw arena
  have objs := write_objs hw
  have forward : ∀ (i : Nat) (a : Obj), st.objs[i]? = some a →
      ∃ a', st'.objs[i]? = some a' ∧ a'.live = a.live ∧ a'.arena = a.arena ∧ LenValue a.val a'.val := by
    intro i a ha
    obtain ⟨a',ha',har,h⟩ := objs.2 i a ha
    refine ⟨a',ha',lasts i a a' ha ha',har,?_⟩
    rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]; exact .same _
    · rw [hb] at ha; cases ha
      simp only [Val.set,Base.Got.ok.injEq] at e
      rw [← e]; exact rel
  refine ⟨forward,?_,?_,?_,?_⟩
  · intro i a' ha'
    have hi := (List.getElem?_eq_some_iff.mp ha').1
    rw [objs.1] at hi
    obtain ⟨a,ha⟩ : ∃ a, st.objs[i]? = some a := ⟨st.objs[i],List.getElem?_eq_getElem hi⟩
    obtain ⟨a'',ha'',hl,har,hrel⟩ := forward i a ha
    rw [ha'] at ha''; cases ha''
    exact ⟨a,ha,hl,har,hrel⟩
  · intro i a a' ha ha' hnode
    obtain ⟨b',hb',har,h⟩ := objs.2 i a ha
    rw [ha'] at hb'; cases hb'
    rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]
    · rw [hb] at ha; cases ha
      simp only [Val.set,Base.Got.ok.injEq] at e
      rw [← e]; exact node (by rwa [← har])
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl

theorem root_len_fit {c : Cx} {g : Call} {ρ : Env} {o : Nat} {v : Val}
    (ht : Typ c g ρ st) (hw : st.write {o := o} v = .ok st')
    (hv : Fits g.S false g.T v (g.T o).ty) :
    ∀ i b', st'.objs[i]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T i).ty := by
  intro i b' hb' hn
  have objs := write_objs hw
  have hi := (List.getElem?_eq_some_iff.mp hb').1
  rw [objs.1] at hi
  have hb : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨a',ha',_,h⟩ := objs.2 i _ hb
  rw [hb'] at ha'; cases ha'
  rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · rw [e] at hn ⊢
    exact (ht.typed.fits i _ hb).resolve_left hn
  · simp only [Val.set,Base.Got.ok.injEq] at e
    rw [← e]; exact hv

#print axioms LenFrame.flag
#print axioms LenFrame.asked_cov
#print axioms LenFrame.cov
#print axioms LenFrame.tab
#print axioms LenFrame.typ
#print axioms root_len_frame
#print axioms root_len_fit
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {st st' : St}

theorem LenValue.mark_mem (h : LenValue v v') :
    (.mark k a s : Val) ∈ v'.owned ↔ .mark k a s ∈ v.owned := by
  cases h <;> try rfl
  rename_i he
  rw [← erase_mark v',← erase_mark v,he]

theorem LenFrame.of (h : LenFrame st st') (hn : Narrow r r') :
    Of st' a since r' ↔ Of st a since r := by
  unfold Of
  rw [hn.obj]
  constructor
  · rintro ⟨hi,b',hb',ha'⟩
    obtain ⟨b,hb,_,ha,_⟩ := h.back r.o b' hb'
    exact ⟨hi,b,hb,by rwa [← ha]⟩
  · rintro ⟨hi,b,hb,ha⟩
    obtain ⟨b',hb',_,ha',_⟩ := h.forward r.o b hb
    exact ⟨hi,b',hb',by rwa [ha']⟩

theorem LenFrame.mark (h : LenFrame st st') (hm : Mark' g ρ st m a since) :
    Mark' g ρ st' m a since := by
  refine ⟨?_,?_,?_⟩
  · rcases hm.arena with h0 | ⟨l,t,o,h0,hi,ha⟩
    · exact .inl h0
    · exact .inr ⟨l,t,o,h0,h.is.mpr hi,ha⟩
  · intro l v' hr ht hl r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hl
    obtain ⟨r,hr0,hn⟩ := rel.refs hr'
    exact hm.young l v hr ht hv r hr0 ((h.of hn).mp ho)
  · intro l x v' hx hl hs r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hl
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    rw [hn.obj]
    exact hm.sure l x v hx hv hs r hr ((h.ofNode hn).mp ho)

theorem LenFrame.marks (h : LenFrame st st') {f : Fact} {ns : Num.State}
    (hc : Cov g ρ st f) : MarksOk g ρ st' {f with nums := ns} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l n v' k a s hn hv' hm
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    have hm' := rel.mark_mem.mp hm
    obtain ⟨m,hm,hvar,hmark⟩ := hc.marks l n v k a s hn hv hm'
    exact ⟨m,hm,hvar,h.mark hmark⟩
  · obtain ⟨m,hm,hn,hy,hs⟩ := hc.made
    refine ⟨m,hm,hn,?_,?_⟩
    · intro l v' hr ht hv' r' hr' node hstart
      obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr0,hrel⟩ := rel.refs hr'
      exact hy l v hr ht hv r hr0 ((h.ofNode hrel).mp node) (by rwa [← hrel.obj])
    · intro l x v' hx hv' hs0 r' hr' node
      obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr,hrel⟩ := rel.refs hr'
      rw [hrel.obj]
      exact hs l x v hx hv hs0 r hr ((h.ofNode hrel).mp node)
  · intro l v' a hl ht hv' r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨m,hm,hclass,hy,harenas⟩ := hc.classes l v a hl ht hv r hr ((h.of hn).mp ho)
    refine ⟨m,hm,hclass,hy,?_⟩
    rcases harenas with e | ⟨l,t,o,h1,h2,h3⟩
    · exact .inl e
    · exact .inr ⟨l,t,o,h1,h.is.mpr h2,h3⟩
  · rcases hc.last with e | ⟨l,t,o,h1,h2,h3⟩
    · exact .inl e
    · exact .inr ⟨l,t,o,h1,h.is.mpr h2,by rwa [h.last]⟩

#print axioms LenFrame.mark
#print axioms LenFrame.marks
end Ku.Event.Revised
