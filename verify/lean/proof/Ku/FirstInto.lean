import Ku.FirstPut
import Ku.FirstWrite

/-! # A value goes into what a reference leads to, or into a part of a thing, in an accepted program: `put` -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-! ## Where it may be -/

/-- One may lead there without that anybody has a node. -/
def landLoc : Loc → Bool | .var _ | .glob _ | .out .. | .text => true | _ => false
def landLoans (L : List Loan) : Bool := L.all fun l => landLoc l.loc

/-- A write there, where that is not of this function, is told to the caller. -/
def toldLoans (c : Cx) (L : List Loan) (es : List Nat) : Bool := L.all fun l => match l.loc with
  | .out .. => c.said.writes.contains (l.loc,(if c.exact l.loc then l.way else []),es)
  | _ => true

/-- No parameter is a closure. -/
def noClosure (c : Cx) : Bool := c.f.types.all fun t => match t with | .clo .. => false | _ => true

theorem no_closure {c : Cx} (h : noClosure c = true) (x y : Nat) : cloB c (.out x y) = false := by
  have key : ∀ t, c.f.types.getD x .void = t → cloB c (.out x y) = (match t with | .clo .. => true | _ => false) := by rintro t rfl; rfl
  rw [key _ rfl]
  by_cases lt : x < c.f.types.size
  · have := Array.all_eq_true.mp h x lt
    have e : c.f.types.getD x .void = c.f.types[x] := by simp [Array.getD,lt]
    rw [e]
    revert this
    generalize c.f.types[x] = t
    intro this
    cases t <;> first | rfl | cases this
  · have e : c.f.types.getD x .void = .void := by simp [Array.getD,lt]
    rw [e]

section
variable {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat}

theorem land_no_node {l : Loc} {k0 : Ref} (typ : TypCore c g ρ st) (near : NearOk c g ρ) (from_ : From g ρ l k0)
    (ok : landLoc l = true) : (g.T k0.o).node = false := by
  cases l with
  | var y => exact (typ.vars y k0.o from_.1).2
  | glob n => rw [from_.1]; exact typ.globs n from_.2.1
  | text => exact typ.text k0.o from_.1
  | out x d =>
    rcases from_ with h | ⟨l,hb,_,spot,_⟩
    · exact near.outs x d k0 h
    · rcases here_cases spot with ⟨_,h⟩ | ⟨_,h⟩ | ⟨rfl,_⟩
      · exact typ.globs k0.o h
      · exact typ.text k0.o h
      · exact (near.far x d hb.firm).elim
  | _ => cases ok

theorem way_no_node {L : List Loan} {q : Loan} {a : Base.At} (typ : TypCore c g ρ st) (near : NearOk c g ρ) (ok : landLoans L = true) (hq : q ∈ L) (way : Way g ρ q false a.o a.way) :
    (g.T a.o).node = false := by
  obtain ⟨k0,_,_,h1,h2,_⟩ := way
  rw [← h2]; exact land_no_node typ near h1 (List.all_eq_true.mp ok q hq)

theorem apart_of {S : World} {L : List Loan} {q : Loan} {es : List Nat} (typ : TypCore c g ρ st) (live : Live S g k ρ st d) (near : NearOk c g ρ) (clo : noClosure c = true)
    (told : toldLoans c L es = true) (hq : q ∈ L) : Apart c g ρ q es :=
  Ku.G.clear_apart near.clear typ live near.solo (no_closure clo) fun ⟨x,y,e⟩ => by
    have := List.all_eq_true.mp told q hq
    rw [e] at this
    refine .inr (.inr (.inr ?_))
    have : (q.loc,(if c.exact q.loc then q.way else []),es) ∈ c.said.writes := by rw [e]; simpa only [List.contains_iff_mem] using this
    cases es <;> exact this

/-- Each of them that is not of this function is among what it says that it writes. -/
def saidLoans (c : Cx) (L : List Loan) : Bool := L.all fun l => match l.loc with
  | .out .. => c.said.writes.any fun p => p.1 == l.loc
  | _ => true

/-- What is written for the caller is told. -/
theorem hit_of {S : World} {L : List Loan} {q : Loan} (live : Live S g k ρ st d) (near : NearOk c g ρ) (said : saidLoans c L = true) (hq : q ∈ L) : Hit g ρ q := by
  rintro a ⟨k0,_,_,h1,h2,_⟩ lt _
  rcases Ku.G.from_cases h1 with ⟨x,_,g1,_⟩ | ⟨x,d,e,g1⟩ | ⟨_,_,_,_,_,g1⟩ | ⟨_,g1,_⟩
  · have := live.locals x _ g1
    rw [near.solo x _ g1,ite_eq_left rfl,h2] at this; omega
  · have := List.all_eq_true.mp said q hq
    rw [e] at this
    obtain ⟨p,hp,e'⟩ := List.any_eq_true.mp this
    rw [← h2]; exact near.clear.hit.2 p hp x d k0 (eq_of_beq e') g1 _
  · exact near.clear.hit.1 _ lt (h2 ▸ g1.1) _
  · exact near.clear.hit.1 _ lt (h2 ▸ g1) _
end

def changeTold (p : Loaded) (C : Cert) (k i : Nat) (q : Place) : Bool := saidLoans (cx p C k) (changeFind (cx p C k) (start C k i) q).1.at_

theorem change_hits {p : Loaded} {C : Cert} {G : Calls} (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (fit : ∀ k i, Reached p C k i → ∀ q n, (mev p C k i).what = .change q n → changeTold p C k i q = true)
    {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call} {q : Place} {n : NumE} (h : Here p C G rest k i ρ st g) (hw : (mev p C k i).what = .change q n) :
    ∀ l ∈ (changeFind (cx p C k) (start C k i) q).1.at_, Hit g ρ l := fun _ hl => hit_of h.lives (near k g ρ h.ent) (fit k i h.r q n hw) hl

/-! ## What is computed -/
section
variable (p : Loaded) (C : Cert) (k i x : Nat) (q : Place)

def intoFind : Found × W := find q false (cx p C k) (putC p C k i x)
def intoPrep : W := putPrepW (cx p C k) (intoFind p C k i x q).1 (intoFind p C k i x q).2
def intoWrites : W := putWritesW (cx p C k) (intoFind p C k i x q).1 (putG p C k i x) (intoPrep p C k i x q)
def intoStores : W :=
  let b := putBaseW (cx p C k) q (intoFind p C k i x q).1 (intoWrites p C k i x q)
  putStoresW (cx p C k) (intoFind p C k i x q).1 (putG p C k i x) b.1 b.2
def intoEnd : W := ordinaryPutAfterClean (cx p C k) (putC p C k i x) q (putG p C k i x)

def intoConds : List (String × Bool) :=
  let c := cx p C k
  let L := (intoFind p C k i x q).1.at_
  giveConds p C k i x ++
  [("find", decide (Ok c (intoFind p C k i x q).2)), ("prepare", decide (Ok c (intoPrep p C k i x q))), ("writes", decide (Ok c (intoWrites p C k i x q))), ("stores", decide (Ok c (intoStores p C k i x q))),
   ("lands", landLoans L), ("closure", noClosure c), ("told", toldLoans c L (turns c.D (handTy c x))),
   ("marks", marksFit none (putC p C k i x).f (intoEnd p C k i x q).f), ("numbers", numsOff L (putC p C k i x).f.nums (intoEnd p C k i x q).f.nums),
   ("raw", decide (0 < p.case.pr.globs.length))]

/-- Of the place, or of the list or array that it is an element of. -/
def atConds : List (String × Bool) :=
  let c := cx p C k
  [("place", !(putC p C k i x).f.old && placeFit c (putC p C k i x).f (bound C k i) q),
   ("root", match q.root with | .var y => ((putC p C k i x).f.vs.getD y {}).has == .full | _ => true)]
end

section
variable {p : Loaded} {C : Cert} {G : Calls} {rest : Rest} {k i x : Nat} {ρ : Env} {st : St} {g : Call} {q : Place}

structure Into (p : Loaded) (C : Cert) (k i x : Nat) (q : Place) : Prop where
  give : Gives p C k i x
  find : Ok (cx p C k) (intoFind p C k i x q).2
  prep : Ok (cx p C k) (intoPrep p C k i x q)
  writes : Ok (cx p C k) (intoWrites p C k i x q)
  stores : Ok (cx p C k) (intoStores p C k i x q)
  lands : landLoans (intoFind p C k i x q).1.at_ = true
  clo : noClosure (cx p C k) = true
  told : toldLoans (cx p C k) (intoFind p C k i x q).1.at_ (turns (cx p C k).D (handTy (cx p C k) x)) = true
  marks : marksFit none (putC p C k i x).f (intoEnd p C k i x q).f = true
  nums : numsOff (intoFind p C k i x q).1.at_ (putC p C k i x).f.nums (intoEnd p C k i x q).f.nums = true
  raw : 0 < p.case.pr.globs.length

theorem into_of (h : (intoConds p C k i x q).all (·.2) = true) : Into p C k i x q := by
  simp only [intoConds,List.all_append,Bool.and_eq_true] at h
  have q := gives_of h.1
  have h := h.2
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  exact ⟨q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

theorem at_of {g' : Call} {s' : St} {v : Val} (on : InHand p C k i x ρ g' s' v) (names : ∀ y ∈ bound C k i, ∃ o, ρ.lookup y = some o) (h : (atConds p C k i x q).all (·.2) = true) :
    FindReady (cx p C k) g' ρ s' (putC p C k i x).f q ∧ (∀ y, q.root = .var y → ((putC p C k i x).f.vs.getD y {}).has = .full) ∧
      ∃ t d, tyOf (cx p C k) q = some (t,d) ∧ ReadType (cx p C k) g' ρ q t d := by
  simp only [atConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at h
  refine ⟨find_ready h.1.1,fun y e => ?_,place_fit on.at_ names h.1.2⟩
  have := h.2; rw [e] at this; exact eq_of_beq this

/-- What is so afterwards of marks and numbers. -/
theorem into_aside {g' : Call} {s' s s1 : St} {v u : Val} {a : Base.At} {l : Loan} (f : Into p C k i x q) (on : InHand p C k i x ρ g' s' v)
    (full : (putG p C k i x).v.has = .full) (near : NearOk (cx p C k) g' ρ) (same : Same s' s) (root : a.way = [] → NoArenaAt s' a.o)
    (hl : l ∈ (intoFind p C k i x q).1.at_) (way : Way g' ρ l false a.o a.way) (hw : (s.loses u).write a v = .ok s1) : Aside g' ρ s1 (intoEnd p C k i x q).f := by
  have same' : Same s' (s.loses u) := same.trans same_loses
  have vb := on.bland f.give full near
  have vb' : Bland (s.loses u) v := ⟨fun r hr ⟨b,hb,ha⟩ => vb.1 r hr ⟨b,same'.objs ▸ hb,ha⟩,vb.2⟩
  have root' : a.way = [] → NoArenaAt (s.loses u) a.o := fun e i b hb => root e i b (same'.objs ▸ hb)
  have cov := same'.cov on.at_.cov
  obtain ⟨ν,h1,h2⟩ := cov.nums
  exact ⟨marks_calmer (write_calmer vb' hw root') cov f.marks,
    write_nums (on.at_.same same').typ (on.live.same same') near.solo hw root' hl way f.nums h1 h2⟩

/-- A value that is put as a whole is put where no arena is. -/
theorem into_root {g' : Call} {s' : St} {v : Val} {a : Base.At} (f : Into p C k i x q) (on : InHand p C k i x ρ g' s' v)
    (ty : tyAt g'.S.D (g'.T a.o).ty a.way = some (handTy (cx p C k) x)) (raw : (S p).glob 0 ≠ handTy (cx p C k) x) : a.way = [] → NoArenaAt s' a.o := fun e => by
  rw [e] at ty
  exact no_arena_ty on.live.toLiveBase (by simpa [tyAt] using ty) f.give.arena f.raw raw

end
end Ku.First
