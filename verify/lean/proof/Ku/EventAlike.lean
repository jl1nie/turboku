import Ku.EventPastWrites

/-! # Two memories that are the same but for when something was written

When a part is taken out, its name gets it and then what is left is given up, memory ends up as if what is left had been given
up first: only the times of the writes differ. No fact speaks of those. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {i : Nat} {c : Cx} {g : Call} {ρ : Env} {st s : St} {S : World} {T : Objs} {f : Fact}

def bareObj (b : Obj) : Obj := {b with log := []}

/-- The same objects, but for what was written when. -/
structure Alike (st s : St) : Prop where
  objs : ∀ i : Nat, (s.objs[i]?).map bareObj = (st.objs[i]?).map bareObj
  last : s.last = st.last
  asked : s.asked = st.asked
  small : s.small = st.small

theorem Alike.rfl_ : Alike st st := ⟨fun _ => rfl,rfl,rfl,rfl⟩
theorem Alike.symm (h : Alike st s) : Alike s st := ⟨fun i => (h.objs i).symm,h.last.symm,h.asked.symm,h.small.symm⟩
theorem Alike.trans {a b c : St} (h : Alike a b) (k : Alike b c) : Alike a c :=
  ⟨fun i => (k.objs i).trans (h.objs i),k.last.trans h.last,k.asked.trans h.asked,k.small.trans h.small⟩
theorem Alike.of_same (h : Same st s) : Alike st s := ⟨fun _ => by rw [h.objs],h.last,h.asked,h.small⟩

theorem Alike.obj {b : Obj} (h : Alike st s) (hb : s.objs[i]? = some b) :
    ∃ b' : Obj, st.objs[i]? = some b' ∧ b'.val = b.val ∧ b'.live = b.live ∧ b'.arena = b.arena := by
  have e := h.objs i
  rw [hb] at e
  cases hs : st.objs[i]? with
  | none => rw [hs] at e; cases e
  | some b' =>
    rw [hs] at e
    simp only [Option.map_some,Option.some.injEq,bareObj,Obj.mk.injEq] at e
    exact ⟨b',rfl,e.1.symm,e.2.1.symm,e.2.2.1.symm⟩

theorem Alike.ex (h : Alike st s) (P : Val → Bool → Option Nat → Prop) :
    (∃ b : Obj, s.objs[i]? = some b ∧ P b.val b.live b.arena) ↔ ∃ b : Obj, st.objs[i]? = some b ∧ P b.val b.live b.arena :=
  ⟨fun ⟨b,hb,hp⟩ => by obtain ⟨b',h1,h2,h3,h4⟩ := h.obj hb; exact ⟨b',h1,by rw [h2,h3,h4]; exact hp⟩,
   fun ⟨b,hb,hp⟩ => by obtain ⟨b',h1,h2,h3,h4⟩ := h.symm.obj hb; exact ⟨b',h1,by rw [h2,h3,h4]; exact hp⟩⟩

theorem Alike.length (h : Alike st s) : s.objs.length = st.objs.length := by
  have key : ∀ {a b : St}, Alike a b → a.objs.length ≤ b.objs.length := by
    intro a b h
    by_cases le : a.objs.length ≤ b.objs.length
    · exact le
    · have lt : b.objs.length < a.objs.length := by omega
      obtain ⟨c,hc,_⟩ := h.symm.obj (List.getElem?_eq_getElem lt)
      rw [List.getElem?_eq_none (by omega)] at hc; cases hc
  exact Nat.le_antisymm (key h.symm) (key h)

theorem Alike.read (h : Alike st s) : s.read a = st.read a := by
  simp only [St.read,St.obj]
  cases hb : s.objs[a.o]? with
  | none =>
    cases hb' : st.objs[a.o]? with
    | none => rfl
    | some b' => obtain ⟨b,h1,_⟩ := h.symm.obj hb'; rw [hb] at h1; cases h1
  | some b =>
    obtain ⟨b',h1,h2,h3,_⟩ := h.obj hb
    rw [h1]
    simp only [h3]
    split <;> simp [bind,Got.bind,h2]
theorem Alike.var (h : Alike st s) : s.var ρ x = st.var ρ x := by simp only [St.var,h.read]
theorem Alike.is (h : Alike st s) : Is g ρ s l o ↔ Is g ρ st l o := by
  cases l <;> simp only [Is]
  exact h.ex fun _ _ a => a.isSome = true
theorem Alike.lies (h : Alike st s) : Lies g ρ s l v ↔ Lies g ρ st l v := by
  have key : ∀ {a b : St}, Alike a b → Lies g ρ b l v → Lies g ρ a l v := by
    intro a b h
    cases l
    case out x d =>
      rintro ⟨k,c,h1,h2,h3,h4⟩
      obtain ⟨c',e1,e2,e3,_⟩ := h.obj h2
      exact ⟨k,c',h1,e1,e3.trans h3,by rw [e2]; exact h4⟩
    all_goals
      rintro ⟨o,c,h1,h2,h3,h4⟩
      obtain ⟨c',e1,e2,e3,_⟩ := h.obj h2
      exact ⟨o,c',h.is.mp h1,e1,e3.trans h3,h4.trans e2.symm⟩
  exact ⟨key h,key h.symm⟩
theorem Alike.reach (h : Alike st s) (hk : Reach st r k) : Reach s r k := by
  induction hk with
  | here => exact .here
  | on _ h1 h2 h3 ih =>
    obtain ⟨b,e1,e2,_,e4⟩ := h.symm.obj h1
    exact .on ih e1 (by rw [e4]; exact h2) (by rw [e2]; exact h3)
theorem Alike.there (h : Alike st s) : There s r ↔ There st r := by
  have hl : ∀ k, Leads s k ↔ Leads st k := by intro k; simp only [Leads,h.read]
  exact ⟨fun x k hk => (hl k).mp (x k (h.reach hk)),fun x k hk => (hl k).mpr (x k (h.symm.reach hk))⟩

/-- What the judge knows is so whenever it was written. -/
theorem Alike.cov (h : Alike st s) (hc : Cov g ρ st f) : Cov g ρ s f := by
  have hi : ∀ l o, Is g ρ s l o ↔ Is g ρ st l o := fun l o => h.is
  have hl : ∀ l v, Lies g ρ s l v ↔ Lies g ρ st l v := fun l v => h.lies
  have hr : ∀ r, There s r ↔ There st r := fun r => h.there
  have ho : ∀ a t r, Of s a t r ↔ Of st a t r := by
    intro a t r; simp only [Of]; exact and_congr_right fun _ => h.ex fun _ _ b => b = some a
  have hn : ∀ r, OfNode s r ↔ OfNode st r := by
    intro r; simp only [OfNode]; exact h.ex fun _ _ b => b.isSome = true
  have hv : ∀ v a, Val' g ρ st v a → Val' g ρ s v a := by
    intro v a hv
    exact ⟨hv.empty,hv.full,hv.loans,by simp only [hi]; exact hv.codes,by simp only [hr]; exact hv.good⟩
  have hm : ∀ m a t, Mark' g ρ st m a t → Mark' g ρ s m a t := by
    intro m a t hm
    exact ⟨by simp only [hi]; exact hm.arena,by simp only [hl,ho]; exact hm.young,by simp only [hl,hn]; exact hm.sure⟩
  refine ⟨hc.size,?_,?_,by simp only [hl,hr,hn]; exact hc.outs,?_,by simp only [hl,hn]; exact hc.made,by simp only [hl,ho,hi]; exact hc.classes,?_,
    by simp only [hl,hr,hn]; exact hc.stale,?_,by simp only [hi,h.last]; exact hc.last,?_,
    hc.since.keep (fun o b _ _ h1 h2 => by obtain ⟨b',e1,e2,e3,e4⟩ := h.symm.obj h2; exact ⟨b',e1,e4.trans h1,e3,e2⟩) (fun _ u hu => ⟨u,hu,fun _ h => h,fun w hw => ⟨w,hw⟩⟩) fun r _ _ => by simp only [Leads,h.read]; exact id⟩
  · intro x hx
    obtain ⟨o,b,h1,h2,h3⟩ := hc.there x hx
    obtain ⟨b',e1,_,e3,_⟩ := h.symm.obj h2
    exact ⟨o,b',h1,e1,e3.trans h3⟩
  · intro x o b hx hb hli
    obtain ⟨b',e1,e2,e3,_⟩ := h.obj hb
    rw [← e2]
    exact hv _ _ (hc.vars x o b' hx e1 (e3.trans hli))
  · intro l n v k a t e hv hk
    obtain ⟨m,h1,h2,h3⟩ := hc.marks l n v k a t e ((hl _ _).mp hv) hk
    exact ⟨m,h1,h2,hm _ _ _ h3⟩
  · intro x l hx
    have := hc.flags x l hx
    cases l <;> simp only [Flag,h.var] at this ⊢ <;> exact this
  · obtain ⟨ν,h1,h2⟩ := hc.nums
    exact ⟨ν,by simp only [numOf,h.var] at h1 ⊢; exact h1,h2⟩
  · have := hc.asked
    cases e : f.asked with
    | none => trivial
    | some q => obtain ⟨p,t,l⟩ := q; rw [e] at this; simp only [Asked,h.asked,h.read] at this ⊢; exact this

theorem Alike.typed (h : Alike st s) (ht : Typed S T st) : Typed S T s := by
  refine ⟨fun o b hb => ?_,fun o b hb => ?_,fun o b hb => ?_⟩ <;> obtain ⟨b',e1,e2,_,e4⟩ := h.obj hb
  · rw [← e2]; exact ht.fits o b' e1
  · rw [← e4]; exact ht.node o b' e1
  · exact ht.text o b' e1

theorem Alike.mem (h : Alike st s) (hm : Mem S T st) : Mem S T s := by
  refine ⟨h.length.trans hm.size,hm.first,hm.plain,fun o b hb => ?_,fun o b hb => ?_,fun o b hb => ?_,hm.bare⟩ <;> obtain ⟨b',e1,e2,_,e4⟩ := h.obj hb
  · rw [← e2]; exact hm.fits o b' e1
  · rw [← e4]; exact hm.node o b' e1
  · exact hm.text o b' e1

theorem AtCore.alike (h : AtCore c g ρ st f) (a : Alike st s) (none_ : f.more = none) : AtCore c g ρ s f := by
  refine ⟨a.cov h.cov,?_,?_,by intro p hp; rw [none_] at hp; cases hp⟩
  · refine {h.typ with typed := a.typed h.typ.typed,full := ?_,first := ?_}
    · intro n hn
      exact (a.ex fun v l _ => l = true ∧ v ≠ .none).mpr (h.typ.full n hn)
    · exact (a.ex fun _ l _ => l = true).mpr h.typ.first
  · have hl : ∀ l v, Lies g ρ s l v ↔ Lies g ρ st l v := fun _ _ => a.lies
    exact ⟨by simp only [hl]; exact h.tab.globs,by simp only [hl]; exact h.tab.nodes,h.tab.only,h.tab.onlyN,h.tab.far⟩

theorem Live.alike (h : Live S g k ρ st d) (a : Alike st s) : Live S g k ρ s d := by
  have fine : Fine g.S g.T k ρ s := ⟨a.mem h.fine.mem,h.fine.env,h.fine.glob,by rw [a.asked]; exact h.fine.ask⟩
  have shape : ∀ p b, s.asked = some (p,b) → ∃ q, Shape.place g.S k p = some q := by rw [a.asked]; exact h.asked_shape
  have real : s.small = false := a.small.trans h.real
  refine ⟨⟨fine,h.base_le,h.globals_le,h.globals_pos,h.outs_before,h.locals,shape,real,?_,h.world,?_⟩,h.injective,?_⟩
  · intro x o ho ht; rw [a.var]; exact h.settled x o ho ht
  · refine ⟨fun i b n hb hn => ?_,by rw [a.last]; exact h.arenas.last⟩
    obtain ⟨b',e1,_,_,e4⟩ := a.obj hb
    exact h.arenas.nodes i b' n e1 (e4.trans hn)
  · intro x o mine hx ho
    exact (a.ex fun _ l _ => l = true).mpr (h.alive x o mine hx ho)

end Ku.Event.Revised
