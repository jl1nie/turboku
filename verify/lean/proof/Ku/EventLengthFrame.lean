import Ku.EventCountShape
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

theorem LenFrame.tab (h : LenFrame st st') (ht : Tab c g ρ st) : Tab c g ρ st' := by
  refine ⟨?_,?_,ht.only,ht.onlyN, ht.far⟩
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

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {st st' : St}

end Ku.Event.Revised
