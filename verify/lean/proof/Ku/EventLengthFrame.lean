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

theorem eraseCounts_map : ∀ l : List Val, eraseCounts l = l.map eraseCount
  | [] => rfl
  | v :: l => by simp only [eraseCounts,List.map_cons,eraseCounts_map l]

theorem parts_erase (v : Val) : parts (eraseCount v) = (parts v).map eraseCount := by
  cases v <;> simp only [eraseCount,parts,eraseCounts_map,List.map_nil]

theorem down_erase {v : Val} {p : List (Nat × Nat)} : down (eraseCount v) p = (down v p).map eraseCount := by
  induction p generalizing v with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨c,n⟩ := q
    have ht : tagOf (eraseCount v) = tagOf v := by cases v <;> rfl
    simp only [down,ht,parts_erase,List.getElem?_map]
    split
    · cases (parts v)[n]? with
      | none => rfl
      | some u => exact ih
    · rfl

/-- The references lie where they lay when only counts of lists are others. -/
theorem refAt_erase {v v' : Val} {p : List (Nat × Nat)} {r : Ref} (h : eraseCount v = eraseCount v') (hr : RefAt v' p r) : RefAt v p r := by
  obtain ⟨u,h1,h2,h3⟩ := hr
  have h4 : down (eraseCount v) p = some (eraseCount u) := by rw [h,down_erase,h1]; rfl
  rw [down_erase] at h4
  obtain ⟨y,h5,h6⟩ := Option.map_eq_some_iff.mp h4
  refine ⟨y,h5,?_,by rw [← erase_refs,h6,erase_refs]; exact h3⟩
  have h7 := congrArg parts h6
  rw [parts_erase,parts_erase,h2] at h7
  exact List.map_eq_nil_iff.mp h7

/-- What was there before the call is as it was but for counts of lists, and those are told. -/
def CountPast (g : Call) (st st' : St) : Prop := ∀ (o : Nat) (b b' : Obj), o < g.start → g.kept o → b.arena = none → st.objs[o]? = some b → st'.objs[o]? = some b' →
  b'.val = b.val ∨ (eraseCount b.val = eraseCount b'.val ∧ ∃ w, g.hit o w)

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

theorem LenFrame.since_ (h : LenFrame st st') {O O' : List (Loc × VF)} (hc : Since g ρ st O) (past : CountPast g st st')
    (ho : ∀ l u, (l,u) ∈ O → ∃ u', (l,u') ∈ O' ∧ LessV u u') : Since g ρ st' O' := by
  have lead : ∀ {r}, Leads st r → Leads st' r := fun h1 => h.leads (.refl _) h1
  refine ⟨fun o b0 h0 h1 h2 => ?_,fun r hr => have ⟨h1,h2,h3,h4⟩ := hc.safe r hr; ⟨h1,h2,h3,lead h4⟩,hc.size⟩
  obtain ⟨b,h3,h4,h5,h6,h7,h8⟩ := hc.old o b0 h0 h1 h2
  have lt : o < g.start := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h0).1 hc.size
  obtain ⟨b',k1,k2,k3,k4⟩ := h.forward o b h3
  have fast : ∀ {r}, Fast g st r → Fast g st' r := fun h => h.imp id fun ⟨h1,h2⟩ => ⟨h1,lead h2⟩
  have more : ∀ p r, RefAt b.val p r → RefAt b0.val p r ∨ PutIn g ρ st' O' o p r := fun p r hr =>
    (h8 p r hr).imp id (.imp (.imp id fast) fun ⟨l,m,e1,e2,e3,⟨u,e5,e6⟩,e7⟩ => by
      obtain ⟨u',e8,e9⟩ := ho l u e5
      refine ⟨l,m,e1,e2,e3,⟨u',e8,by rw [e9.1]; exact e6⟩,e7.imp fast fun ⟨e4,e7⟩ => ⟨e4,fun fine hot => lead (e7 (fun v w hv hw => ?_) hot)⟩⟩
      obtain ⟨v',i1,i2⟩ := ho l v hv
      rcases i2.2.2 with i3 | ⟨w',i3⟩
      · exact fine v' w i1 (i3.trans hw)
      · exact fine v' w' i1 i3)
  refine ⟨b',k1,k3.trans h4,k2.trans h5,fun e e' => h6 e (k4.none.mp e'),fun nh => ?_,fun p r hr => ?_⟩
  · rcases past o b b' lt h1 h4 h3 k1 with e | ⟨_,w,e⟩
    · rw [e]; exact h7 nh
    · exact absurd e (nh w)
  · rcases past o b b' lt h1 h4 h3 k1 with e | ⟨e,_⟩
    · exact more p r (e ▸ hr)
    · exact more p r (refAt_erase e hr)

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
