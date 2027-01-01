import Ku.EventCore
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

end Ku.Event.Revised
