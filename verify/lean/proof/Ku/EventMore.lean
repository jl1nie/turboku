import Ku.EventLiveChange
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The compiler's exact location for a pending last-slot write.
The final .last is not part of this prefix. Ordinary fields may follow
either a root or exactly one dereference of the root. -/
def PartSteps (w : List Step) : Prop := ∀ q ∈ w, ∃ n, q = .part n

def MorePlace (p : Place) : Prop :=
  PartSteps p.way ∨ ∃ w, p.way = .to :: w ∧ PartSteps w

theorem MorePlace.no_random (h : MorePlace p) :
    ∀ q ∈ p.way, q ≠ .elem .any ∧ q ≠ .elem .near := by
  intro q hq
  rcases h with h | ⟨w,hw,h⟩
  · obtain ⟨n,rfl⟩ := h q hq
    simp
  · rw [hw] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · obtain ⟨n,rfl⟩ := h q hq
      simp

theorem MorePlace.no_index (h : MorePlace p) :
    ∀ i, .elem i ∈ p.way → False := by
  intro i hi
  rcases h with h | ⟨w,hw,h⟩
  · obtain ⟨n,hn⟩ := h _ hi; cases hn
  · rw [hw] at hi
    rcases List.mem_cons.mp hi with h0 | h0
    · cases h0
    · obtain ⟨n,hn⟩ := h _ h0; cases hn

/-- Semantic meaning of one extra stored slot. The result is demanded
for every memory-equivalent state, since reading the length first may
consume an oracle value or update the changed flag. This strengthens
the plain At with a fact about the actual machine location, not just
the judge's abstract path. -/
def More (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop :=
  ∀ p, f.more = some p → MorePlace p ∧
    ∀ (s : St), s.objs = st.objs → ∃ a l k room t v,
      s.place ρ p = .ok (a,s) ∧ s.read a = .ok (.list l k) ∧
      tyAt g.S.D (g.T a.o).ty a.way = some (.list room t) ∧
      k < l.length ∧ l[k]? = some v ∧ v ≠ .none ∧ Fits g.S false g.T v t

theorem More.none (h : f.more = none) : More g ρ st f := by
  intro p hp; rw [h] at hp; cases hp

theorem More.same (h : More g ρ st f) (hs : Same st s) : More g ρ s f := by
  intro p hp
  obtain ⟨clean,slot⟩ := h p hp
  exact ⟨clean,fun s' he => slot s' (he.trans hs.objs)⟩

theorem More.has (h : a.has b = true) (hm : More g ρ st b) : More g ρ st a := by
  unfold Fact.has at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvs,houts⟩,hmarks⟩,hstale⟩,hold⟩,hrenew⟩,hfresh⟩,hnums⟩,hasked⟩,hmore⟩,hlast⟩,hflags⟩ := h
  intro p hp
  simp [hp] at hmore
  exact hm p hmore.symm

theorem More.actOn {c : Cx} (h : More g ρ st f) (q : Loan) (how : Hit)
    (now : Nat) (by_ : List Nat) (busy : Bool) :
    More g ρ st (c.actOn now q how by_ busy f) := by
  by_cases he : how = .read
  · subst how
    intro p hp
    apply h p
    cases busy <;> simpa [Cx.actOn] using hp
  · apply More.none
    have hb : (how == .read) = false := by simpa using he
    simp [Cx.actOn,hb]

theorem More.join (ha : More g ρ st a) (_hb : More g ρ st b) :
    More g ρ st (a.join b) := by
  intro p hp
  simp only [Fact.join] at hp
  split at hp
  · exact ha p hp
  · cases hp

theorem More.same_objects {st s : St} (h : More g ρ st f) (hs : s.objs = st.objs) :
    More g ρ s f := by
  intro p hp
  obtain ⟨clean,slot⟩ := h p hp
  exact ⟨clean,fun s' he => slot s' (he.trans hs)⟩

/-- At plus the semantic fact about the slot written just past the end.
The composition proofs migrate to this refinement; no current At
constructor is silently admitted to contain a More witness. -/
structure AtMore (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop extends At c g ρ st f where
  more : More g ρ st f

theorem AtMore.has (h : AtMore c g ρ st b) (hh : a.has b = true) (hs : a.vs.size = b.vs.size) :
    AtMore c g ρ st a :=
  ⟨h.toAt.has hh hs,h.more.has hh⟩

theorem AtMore.same (h : AtMore c g ρ st f) (hs : Same st s) : AtMore c g ρ s f :=
  ⟨h.toAt.same hs,h.more.same hs⟩

theorem AtMore.no_more (h : At c g ρ st f) (none : f.more = Option.none) : AtMore c g ρ st f :=
  ⟨h,More.none none⟩

/-- If a successful change sees the very place recorded by put, the
new active element is supplied by More, with no assumption about the
resulting whole state. -/
theorem More.next {p : Place} {a : Base.At} {st s : St} {l : List Val} {k room : Nat} {t : Ty}
    (h : More g ρ st f) (hm : f.more = some p) (hs : Same st s)
    (hp : s.place ρ p = .ok (a,s)) (hr : s.read a = .ok (.list l k))
    (ht : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t)) :
    ∃ v, k < l.length ∧ l[k]? = some v ∧ v ≠ .none ∧ Fits g.S false g.T v t := by
  obtain ⟨_,h⟩ := h p hm
  obtain ⟨a',l',k',room',t',v,hp',hr',ht',hb,hv,hn,hfit⟩ := h s hs.objs
  rw [hp] at hp'; cases hp'
  rw [hr] at hr'; cases hr'
  rw [ht] at ht'; cases ht'
  exact ⟨v,hb,hv,hn,hfit⟩

#print axioms More.none
#print axioms More.same
#print axioms More.has
#print axioms More.actOn
#print axioms More.join
#print axioms More.same_objects
#print axioms AtMore.has
#print axioms AtMore.same
#print axioms More.next
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The fourth R1 case: the recorded place has a concrete nonempty slot
at the count, so len(p)+1 really selects one more typed element.
Neither the new count nor the new active slot is assumed. -/
theorem More.inc_fit {p : Place} {a : Base.At} {st s s' : St} {l : List Val}
    {old room : Nat} {t : Ty} {z : Int}
    (h : More g ρ st f) (hm : f.more = some p)
    (eval : (NumE.bin 0 (.len p) (.lit 1)).eval st ρ = .ok (z,s))
    (place : s.place ρ p = .ok (a,s')) (read : s'.read a = .ok (.list l old))
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (fit : Fits g.S false g.T (.list l old) (.list room t)) :
    z = (old : Int) + 1 ∧ Fits g.S false g.T (.list l z.toNat) (.list room t) := by
  obtain ⟨_,witness⟩ := h p hm
  obtain ⟨a0,l0,k0,r0,t0,v,hp,hr,ht,hb,hv,hn,hvfit⟩ := witness st rfl
  have eval0 : (NumE.bin 0 (.len p) (.lit 1)).eval st ρ = .ok ((k0 : Int)+1,st) := by
    simp [NumE.eval,hp,hr,bind,Got.bind,count,ops]
  rw [eval0] at eval
  have ez := (Prod.mk.inj (Got.ok.inj eval)).1
  have es := (Prod.mk.inj (Got.ok.inj eval)).2
  subst s
  rw [hp] at place
  have ea := (Prod.mk.inj (Got.ok.inj place)).1
  have es' := (Prod.mk.inj (Got.ok.inj place)).2
  subst a
  subst s'
  rw [hr] at read
  have eq := Val.list.inj (Got.ok.inj read)
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨ez.symm,?_⟩
  apply list_count_fit fit
  · omega
  · intro j hj hnew _
    have e : j = k0 := by omega
    subst j
    intro bad
    rw [hv] at bad
    exact hn (Option.some.inj bad)

#print axioms More.inc_fit
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem numeric_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) (bound : n ≤ l.length)
    (num : S.D.numbers Defs.deep t = true) :
    Fits S false T (.list l n) (.list room t) :=
  list_count_fit fit bound (by intro _ _ _ h; simp [num] at h)

theorem zero_count_fit {S : World} {T : Objs} {l : List Val} {old room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) :
    Fits S false T (.list l 0) (.list room t) :=
  list_count_fit fit (Nat.zero_le _) (by intro _ _ h; omega)

theorem shrink_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) (hn : n ≤ old) :
    Fits S false T (.list l n) (.list room t) := by
  have ho : old ≤ l.length := by cases fit; assumption
  exact list_count_fit fit (Nat.le_trans hn ho) (by intro _ _ h; omega)

/-- The third R1 case: replay of the same exact place returns the very
same list count. Deriving such replay from stable index variables and
no nondeterministic selectors is a separate place lemma, not a fact
about the resulting state. -/
def ListPlaceExact (ρ : Env) (st : St) (p : Place) : Prop :=
  ∃ a l k, ∀ (s : St), s.objs = st.objs →
    s.place ρ p = .ok (a,s) ∧ s.read a = .ok (.list l k)

theorem exact_sub_fit {g : Call} {p : Place} {a : Base.At} {st s s' : St} {l : List Val}
    {old room : Nat} {t : Ty} {z k : Int}
    (h : ListPlaceExact ρ st p) (nonneg : k ≥ 0)
    (eval : (NumE.bin 1 (.len p) (.lit k)).eval st ρ = .ok (z,s))
    (place : s.place ρ p = .ok (a,s')) (read : s'.read a = .ok (.list l old))
    (fit : Fits g.S false g.T (.list l old) (.list room t)) :
    z ≤ old ∧ Fits g.S false g.T (.list l z.toNat) (.list room t) := by
  obtain ⟨a0,l0,k0,hw⟩ := h
  obtain ⟨hp,hr⟩ := hw st rfl
  have eval0 : (NumE.bin 1 (.len p) (.lit k)).eval st ρ = .ok ((k0 : Int)-k,st) := by
    simp [NumE.eval,hp,hr,bind,Got.bind,count,ops]
  rw [eval0] at eval
  have ez := (Prod.mk.inj (Got.ok.inj eval)).1
  have es := (Prod.mk.inj (Got.ok.inj eval)).2
  subst s
  rw [hp] at place
  have ea := (Prod.mk.inj (Got.ok.inj place)).1
  have es' := (Prod.mk.inj (Got.ok.inj place)).2
  subst a
  subst s'
  rw [hr] at read
  obtain ⟨rfl,rfl⟩ := Val.list.inj (Got.ok.inj read)
  exact ⟨by omega,shrink_count_fit fit (by omega)⟩

#print axioms numeric_count_fit
#print axioms zero_count_fit
#print axioms shrink_count_fit
#print axioms exact_sub_fit
end Ku.Event.Revised
