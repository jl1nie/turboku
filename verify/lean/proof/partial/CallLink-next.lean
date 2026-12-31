import Ku.Finds
/-! # The places of one who is called, in the words of the caller

A function speaks of what lies outside of it as `out x d`: where its variable `x` leads by `d` references. `seenAs` says which places
of the caller that is. Here: what the machine hands over is told by that, whatever it is (`tri_seenAs`), all that is handed over is
there (`tri_deep`), and all functions that lie there are known (`tri_funsAt`). -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
/-! ## From one object to the next -/
/-- One reference on. -/
def On1 (st : St) (P : Nat → Prop) (o : Nat) : Prop := ∃ m b r, P m ∧ st.objs[m]? = some b ∧ b.live = true ∧ r ∈ refs b.val ∧ r.o = o
/-- By so many. -/
def OnBy (st : St) (P : Nat → Prop) : Nat → Nat → Prop | 0 => P | n + 1 => On1 st (OnBy st P n)
/-- By any number of them. -/
inductive OnAny (st : St) (P : Nat → Prop) : Nat → Prop
  | here : P o → OnAny st P o
  | on : OnAny st P m → st.objs[m]? = some b → b.live = true → r ∈ refs b.val → r.o = o → OnAny st P o
/-- **What `out x d` of a function is when it begins**; `first x`: what the value leads to that `x` gets, or, for a variable outside of a
closure, that lies there. From 3 on it is all that comes behind. -/
def outsAt (st : St) (first : Nat → Nat → Prop) (x : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | d + 1, o => if d ≥ 2 then OnAny st (OnBy st (first x) d) o else OnBy st (first x) d o
/-- If it is a node then all is there where it leads. -/
def Good (st : St) (o : Nat) : Prop := ∀ b, st.objs[o]? = some b → b.arena.isSome = true → ∀ k ∈ refs b.val, There st k
/-- These objects are told by these loans. -/
def Told (g : Call) (ρ : Env) (st : St) (P : Nat → Prop) (l : List Loan) : Prop := ∀ o, P o → Good st o ∧ ∃ a ∈ l, Is g ρ st a.loc o
theorem Told.mono (h : Told g ρ st P l) (hs : ∀ a ∈ l, a ∈ k) : Told g ρ st P k := fun o ho => ⟨(h o ho).1, let ⟨a, ha, hi⟩ := (h o ho).2; ⟨a, hs a ha, hi⟩⟩
theorem reach_on (h : Reach st r k) : ∀ {r0 : Ref} {b}, st.objs[r0.o]? = some b → b.arena.isSome = true → r ∈ refs b.val → Reach st r0 k := by
  induction h with
  | here => intro r0 b h1 h2 h3; exact .on .here h1 h2 h3
  | on _ h4 h5 h6 ih => intro r0 b h1 h2 h3; exact .on (ih h1 h2 h3) h4 h5 h6
/-- What a reference leads to whose all is there. -/
theorem There.good (h : There st r) : Good st r.o := fun _ h1 h2 _ hk _ hr => h _ (reach_on hr h1 h2 hk)
theorem tri_all {ι : Type} [Inhabited ι] {m : J α} {Q : ι → α → W → Prop} (h : ∀ i, Tri c P m (Q i)) : Tri c P m fun a w => ∀ i, Q i a w :=
  ⟨(h default).mono, fun w hp he i => (h i).spec w hp he⟩
/-- A loan is somewhere in a text: no reference lies there. -/
theorem text_none (ht : Typ c g ρ st) (hi : Is g ρ st .text o) (ho : st.objs[o]? = some b) : refs b.val = [] := by
  rcases ht.typed.fits o b ho with e | e
  · rw [e]; rfl
  · rw [ht.typed.text o b ho hi] at e; exact text_refs e
/-- **One reference on**: what the judge says leads on tells all that the machine finds. -/
theorem tri_ahead (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (ahead l) fun r w => w.f = f ∧ Told g ρ st (On1 st P) r := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun a r => ∀ o, Is g ρ st a.loc o → Good st o → ∀ b, st.objs[o]? = some b → b.live = true →
    ∀ k ∈ refs b.val, There st k ∧ ∃ m ∈ r, Is g ρ st m.loc k.o) fun a _ => ?_) fun r => tri_pure fun w hw => ⟨hw.1, fun o ho => ?_⟩
  · refine (tri_all (Q := fun (o : Nat) r w => w.f = f ∧ (Is g ρ st a.loc o → Good st o → ∀ b, st.objs[o]? = some b → b.live = true →
      ∀ k ∈ refs b.val, There st k ∧ ∃ m ∈ r, Is g ρ st m.loc k.o)) fun o => ?_).post fun r w hw => ⟨(hw 0).1, fun o => (hw o).2⟩
    refine tri_ite (fun e => tri_pure fun w hw => ⟨hw, fun hi _ b ho _ k hk => ?_⟩) fun _ => ?_
    · rw [show a.loc = .text by simpa using e] at hi
      rw [text_none ht hi ho] at hk; simp at hk
    · by_cases hh : Is g ρ st a.loc o ∧ Good st o ∧ ∃ b, st.objs[o]? = some b ∧ b.live = true
      · obtain ⟨hi, hg, b, ho, hl⟩ := hh
        refine tri_bind (tri_inLoc ht hb hc hi ho hl (hg b ho)) fun r => tri_pure fun w hw => ⟨hw.1, fun _ _ b' ho' _ k hk => ?_⟩
        rw [ho] at ho'; cases ho'
        obtain ⟨h1, m, hm, h2⟩ := hw.2 k hk
        refine ⟨h1, ?_⟩
        split
        · exact ⟨_, List.mem_map_of_mem hm, h2.1⟩
        · exact ⟨m, hm, h2.1⟩
      · refine tri_bind tri_inLoc_f fun r => tri_pure fun w hw => ⟨hw, fun hi hg b ho hl => absurd ⟨hi, hg, b, ho, hl⟩ hh⟩
  · obtain ⟨m, b, k, hm, hb1, hl, hk, rfl⟩ := ho
    obtain ⟨hg, a, ha, hi⟩ := h m hm
    obtain ⟨r1, hr, hz⟩ := hw.2 a ha
    obtain ⟨h1, n, hn, h2⟩ := hz m hi hg b hb1 hl k hk
    exact ⟨h1.good, n, mem_uns.mpr (.inr ⟨r1, hr, hn⟩), h2⟩
theorem on_flip : OnBy st (On1 st P) n o ↔ OnBy st P (n + 1) o := by
  induction n generalizing o with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨m, b, r, h, h1⟩; exact ⟨m, b, r, ih.mp h, h1⟩
    · rintro ⟨m, b, r, h, h1⟩; exact ⟨m, b, r, ih.mpr h, h1⟩
theorem tri_aheadBy (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) : ∀ {n l} {P : Nat → Prop}, Told g ρ st P l →
    Tri c (fun w => w.f = f) (aheadBy n l) fun r w => w.f = f ∧ Told g ρ st (OnBy st P n) r
  | 0, _, _, h => tri_pure fun _ hw => ⟨hw, h⟩
  | n + 1, l, P, h => by
    unfold aheadBy
    refine ⟨fun w he => (tri_ahead ht hb hc h).mono w ((tri_aheadBy ht hb hc (n := n) (l := ((ahead l c) w).1) (P := fun _ => False) (fun _ h => h.elim)).mono _ he), fun w hw he => ?_⟩
    have h0 := (tri_aheadBy ht hb hc (n := n) (l := ((ahead l c) w).1) (P := fun _ => False) (fun _ h => h.elim)).mono _ he
    have h1 := (tri_ahead ht hb hc h).spec w hw h0
    have h2 := (tri_aheadBy ht hb hc (n := n) h1.2).spec _ h1.1 he
    exact ⟨h2.1, fun o ho => h2.2 o (on_flip.mpr ho)⟩
/-- **By any number of references**: it stops only where nothing new comes. -/
theorem tri_aheadAll (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) : ∀ {n l}, Told g ρ st P l →
    Tri c (fun w => w.f = f) (aheadAll n l) fun r w => w.f = f ∧ Told g ρ st (OnAny st P) r
  | 0, _, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l, h => by
    unfold aheadAll
    -- What `l` tells: that is all we need of it.
    have hl : Told g ρ st (fun o => Good st o ∧ ∃ a ∈ l, Is g ρ st a.loc o) l := fun _ h => h
    have rec_ := fun (r : List Loan) => tri_aheadAll ht hb hc (n := n) (l := un l r) (h.mono fun a ha => mem_un.mpr (.inl ha))
    refine tri_bind (tri_ahead ht hb hc hl) fun r => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun o ho => ?_⟩) fun _ => (rec_ r).pre fun _ h => h.1
    have hs := sub_mem e
    induction ho with
    | here hp => exact h _ hp
    | on _ h1 h2 h3 h4 ih =>
      obtain ⟨hg, a, ha, hi⟩ := hw.2 _ ⟨_, _, _, ih, h1, h2, h3, h4⟩
      exact ⟨hg, a, hs a (mem_un.mpr (.inr ha)), hi⟩
theorem tri_aheadFrom (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (aheadFrom n d l) fun r w => w.f = f ∧ Told g ρ st (fun o => if d ≥ 3 then OnAny st (OnBy st P n) o else OnBy st P n o) r := by
  unfold aheadFrom
  have h0 : ∀ m r, Told g ρ st (OnBy st P n) r → Tri c (fun w => w.f = f) (aheadAll m r) fun r w => w.f = f ∧ Told g ρ st (OnAny st (OnBy st P n)) r := fun m r hr => tri_aheadAll ht hb hc hr
  refine tri_bind (tri_aheadBy ht hb hc h) fun r => tri_pull' ?_ fun hr => ?_
  · refine tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    exact tri_bind (Q := fun _ _ => False) ⟨fun _ h => h, fun _ h _ => h⟩ fun n => (tri_aheadAll (P := fun _ => False) ht hb hc fun _ h => h.elim).no
  · refine tri_ite (fun e => ?_) fun e => tri_pure fun w hw => ⟨hw, by simpa only [if_neg e] using hr⟩
    refine tri_bind (Q := fun _ w => w.f = f) ⟨fun _ h => h, fun _ h _ => h⟩ fun m => ?_
    simpa only [if_pos e] using h0 m r hr
/-! ## The places of the one who is called -/
/-- **What the machine hands over**: when the function begins, memory is `st`, and its variables are `ρ'`. A parameter leads to what the
value leads to that it gets; a variable outside of a closure is one of the objects that the closure has. -/
structure Handed (g : Call) (ρ : Env) (st : St) (as : List (Nat × Judge.Got)) (via : List Loan) (ρ' : Env) (first : Nat → Nat → Prop) : Prop where
  told : ∀ x a, as.lookup x = some a → Told g ρ st (first x) a.v.loans
  outer : ∀ x o, as.lookup x = none → ρ'.lookup x = some o → Told g ρ st (· = o) (outerOf via x)
  first : ∀ x o, as.lookup x = none → (first x o ↔ On1 st (fun m => ρ'.lookup x = some m) o)
/-- The function that is called sees memory like this. -/
def Call.of (g : Call) (st : St) (first : Nat → Nat → Prop) (S : Sig) : Call := { start := st.objs.length, globs := g.globs, outs := outsAt st first, S, T := g.T }
/-- **The places are right.** What function `k` calls `l` when it begins is told by what `seenAs` makes of it. `h`: of its own variables
it says nothing to others. -/
theorem tri_seenAs {S : Sig} (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (hh : Handed g ρ st as via ρ' first)
    (h : ∀ x, l.loc = .var x → as.lookup x = none) :
    Tri c (fun w => w.f = f) (seenAs as via l) fun r w => w.f = f ∧ ∀ o, Is (g.of st first S) ρ' st l.loc o → ∃ a ∈ r, Is g ρ st a.loc o := by
  unfold seenAs
  split
  · rename_i x e
    refine tri_pure fun w hw => ⟨hw, fun o ho => ?_⟩
    rw [e] at ho
    obtain ⟨_, a, ha, hi⟩ := hh.outer x o (h x e) ho o rfl
    exact ⟨_, List.mem_map_of_mem ha, hi⟩
  · rename_i x d e
    -- From where on, and how many references.
    have key : ∃ P : Nat → Prop, Told g ρ st P (whence as via x d).1 ∧
        ∀ o, outsAt st first x d o → if d ≥ 3 then OnAny st (OnBy st P (whence as via x d).2) o else OnBy st P (whence as via x d).2 o := by
      unfold whence
      cases hx : as.lookup x with
      | some a =>
        refine ⟨first x, hh.told x a hx, fun o ho => ?_⟩
        cases d with
        | zero => exact ho.elim
        | succ d => simpa [outsAt, Nat.succ_le_succ_iff] using ho
      | none =>
        refine ⟨fun m => ρ'.lookup x = some m, fun o ho => hh.outer x o hx ho o rfl, fun o ho => ?_⟩
        have e1 : first x = On1 st (fun m => ρ'.lookup x = some m) := funext fun o => propext (hh.first x o hx)
        cases d with
        | zero => exact ho.elim
        | succ d =>
          have e2 : OnBy st (first x) d = OnBy st (fun m => ρ'.lookup x = some m) (d + 1) := funext fun o => propext (by rw [e1]; exact on_flip)
          simpa [outsAt, Nat.succ_le_succ_iff, e2] using ho
    obtain ⟨P, h1, h2⟩ := key
    refine tri_bind (tri_aheadFrom ht hb hc h1) fun r => tri_pure fun w hw => ⟨hw.1, fun o ho => ?_⟩
    rw [e] at ho
    obtain ⟨_, a, ha, hi⟩ := hw.2 o (h2 o ho)
    exact ⟨_, List.mem_map_of_mem ha, hi⟩
  · rename_i h1 h2
    refine tri_pure fun w hw => ⟨hw, fun o ho => ⟨l, List.mem_singleton.mpr rfl, ?_⟩⟩
    cases e : l.loc with
    | var x => exact absurd e (h1 x)
    | out x d => exact absurd e (h2 x d)
    | glob n => rw [e] at ho; exact ho
    | node => rw [e] at ho; exact ho
    | text => rw [e] at ho; exact ho
    | raw => rw [e] at ho; exact ho
/-! ## All that is there -/
/-- It goes on until nothing new comes: then all that comes next is in it. -/
theorem tri_onward {next : Loc → J (List Loc)} {N : Loc → List Loc → Prop} (hn : ∀ a, Tri c (fun w => w.f = f) (next a) fun r w => w.f = f ∧ N a r) : ∀ {n l},
    Tri c (fun w => w.f = f) (onward next n l) fun r w => w.f = f ∧ (∀ a ∈ l, a ∈ r) ∧ ∀ a ∈ r, ∃ m, N a m ∧ ∀ b ∈ m, b ∈ r
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | n + 1, l => by
    unfold onward
    refine tri_bind (tri_mapM (Z := N) fun a _ => hn a) fun m => tri_ite (fun e => tri_pure fun w hw => ⟨hw.1, fun _ h => h, fun a ha => ?_⟩) fun _ => ?_
    · obtain ⟨r, hr, hz⟩ := hw.2 a ha
      exact ⟨r, hz, fun b hb => sub_mem e b (mem_uns.mpr (.inr ⟨r, hr, hb⟩))⟩
    · exact ((tri_onward hn (n := n) (l := m.foldl un l)).pre fun _ h => h.1).post fun r w hw => ⟨hw.1, fun a ha => hw.2.1 a (mem_uns.mpr (.inl ha)), hw.2.2⟩
theorem tri_places {P : W → Prop} : Tri c P places fun _ w => P w := ⟨fun _ h => h, fun _ h _ => h⟩
theorem mem_locs {l : List Loan} {x : Loc} : x ∈ un [] (l.map (·.loc)) ↔ ∃ a ∈ l, a.loc = x := by simp [mem_un]
/-- **Who is handed over has a value, and so has all behind it**: each variable that one gets to from there by references that lie in
variables is there, and so is where those lead. `own`: one that began here; nothing else is a name for it. -/
inductive OnVars (ρ : Env) (st : St) (own : Nat → Prop) (P : Nat → Prop) : Nat → Prop
  | here : P o → OnVars ρ st own P o
  | on : OnVars ρ st own P m → own x → ρ.lookup x = some m → st.objs[m]? = some b → r ∈ refs b.val → r.o = o → OnVars ρ st own P o
theorem tri_deep (hc : Cov g ρ st f) (h : Told g ρ st P l) (ho : ∀ x o k, own x → ρ.lookup x = some o → Is g ρ st k o → k = .var x) :
    Tri c (fun w => w.f = f) (deep l) fun r w => w.f = f ∧ ∀ o, OnVars ρ st own P o → (∃ k ∈ r, Is g ρ st k o) ∧
      ∀ x, own x → ρ.lookup x = some o → (f.vs.getD x {}).has = .full ∧ ∀ b, st.objs[o]? = some b → b.val ≠ .none ∧ ∀ k ∈ refs b.val, There st k := by
  unfold deep
  refine tri_bind tri_places fun n => (tri_onward (N := fun k m => ∀ x, k = .var x → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ m) fun a => ?_).post fun r w hw => ⟨hw.1, ?_⟩
  · split
    · rename_i y
      refine tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ?_
      obtain ⟨rfl, e, hu⟩ := hw
      rw [e] at hu ⊢
      refine ⟨rfl, fun x hx => ?_⟩
      cases hx
      exact ⟨hu, fun a ha => List.mem_map_of_mem ha⟩
    · rename_i hne
      exact tri_pure fun w hw => ⟨hw, fun x hx => absurd hx (hne x)⟩
  · obtain ⟨_, h1, h2⟩ := hw
    have full : ∀ x o, own x → ρ.lookup x = some o → (∃ k ∈ r, Is g ρ st k o) → (f.vs.getD x {}).has = .full ∧ ∀ a ∈ (f.vs.getD x {}).loans, a.loc ∈ r := by
      intro x o hx hr ⟨k, hk, hi⟩
      rw [ho x o k hx hr hi] at hk
      obtain ⟨m, hm, hs⟩ := h2 _ hk
      exact ⟨(hm x rfl).1, fun a ha => hs _ ((hm x rfl).2 a ha)⟩
    have told : ∀ o, OnVars ρ st own P o → ∃ k ∈ r, Is g ρ st k o := by
      intro o hr
      induction hr with
      | here hp => obtain ⟨_, a, ha, hi⟩ := h _ hp; exact ⟨_, h1 _ (mem_locs.mpr ⟨a, ha, rfl⟩), hi⟩
      | on _ h3 h4 h5 h6 h7 ih =>
        obtain ⟨a, ha, ht⟩ := (hc.vars _ _ _ h4 h5).loans _ h6
        exact ⟨a.loc, (full _ _ h3 h4 ih).2 a ha, h7 ▸ ht.1⟩
    refine fun o hr => ⟨told o hr, fun x hx hl => ?_⟩
    have hf := (full x o hx hl (told o hr)).1
    exact ⟨hf, fun b hb => ⟨(hc.vars _ _ _ hl hb).full hf, (hc.vars _ _ _ hl hb).good (.inl hf)⟩⟩
/-! ## All functions that are there -/
/-- The tables are right about functions: which ones lie in a global variable, in a node, and where the variables of the caller lead. -/
structure TabFuns (c : Cx) (g : Call) (ρ : Env) (st : St) (f : Fact) : Prop where
  globs : ∀ n v, Lies g ρ st (.glob n) v → ∀ k ∈ codesOf v, k.1 ∈ (c.t.globs.getD n {}).codes
  nodes : ∀ v, Lies g ρ st .node v → ∀ k ∈ codesOf v, k.1 ∈ c.t.nodes.codes
  outs : ∀ x d v, Lies g ρ st (.out x d) v → ∀ k ∈ codesOf v, k.1 ∈ ((c.t.gets.getD c.me []).lookup (FUNS x)).getD [] ∨ ∃ e u, (Loc.out x e, u) ∈ f.outs ∧ k.1 ∈ u.codes
/-- One of these places, or one that lies further behind the same variable of the caller. -/
def Near (g : Call) (ρ : Env) (st : St) (r : List Loc) (o : Nat) : Prop := ∃ k ∈ r, Is g ρ st k o ∨ ∃ x d e, k = .out x d ∧ Is g ρ st (.out x e) o
theorem tri_lies {l : Loc} : Tri c (fun w => w.f = f) (lies l) fun r w => w.f = f ∧ (∀ x, l = .var x → f.vs.getD x {} ∈ r) ∧ (∀ n, l = .glob n → c.t.globs.getD n {} ∈ r) ∧
    (l = .node → c.t.nodes ∈ r) ∧ ∀ x d e u, l = .out x d → (Loc.out x e, u) ∈ f.outs → u ∈ r := by
  unfold lies
  cases l with
  | var x => exact by_vf fun v => tri_pure fun w hw => ⟨hw.2, fun y e => by cases e; simp [hw.1, hw.2], by simp, by simp, by simp⟩
  | glob n => exact by_read (tri_pure fun w hw => ⟨hw, by simp, fun y e => by cases e; simp, by simp, by simp⟩)
  | node => exact by_read (tri_pure fun w hw => ⟨hw, by simp, by simp, by simp, by simp⟩)
  | out x d =>
    refine by_get fun k => tri_pure fun w hw => ⟨hw.2, by simp, by simp, by simp, fun y d' e u h1 h2 => ?_⟩
    cases h1
    refine List.mem_filterMap.mpr ⟨_, by rw [← hw.1, hw.2]; exact h2, by simp⟩
  | text => exact tri_pure fun w hw => ⟨hw, by simp, by simp, by simp, by simp⟩
  | raw => exact tri_pure fun w hw => ⟨hw, by simp, by simp, by simp, by simp⟩
/-- What is known of what lies in place `a` is all in `r`. -/
def Lying (c : Cx) (f : Fact) (a : Loc) (r : List VF) : Prop := (∀ x, a = .var x → f.vs.getD x {} ∈ r) ∧ (∀ n, a = .glob n → c.t.globs.getD n {} ∈ r) ∧
  (a = .node → c.t.nodes ∈ r) ∧ ∀ x d e u, a = .out x d → (Loc.out x e, u) ∈ f.outs → u ∈ r
/-- The functions that the caller of this one put behind `x`. -/
def behindOf (c : Cx) (x : Nat) : List Nat := ((c.t.gets.getD c.me []).lookup (FUNS x)).getD []
theorem codesL_mem {l : List Val} : r ∈ codesL l ↔ ∃ v ∈ l, r ∈ codesOf v := by
  induction l with
  | nil => simp [codesL]
  | cons v l ih => simp [codesL, ih]
theorem text_codes {s : Sig} (h : Fits s false T v (.arr 0 .u8)) : codesOf v = [] := by
  cases h with
  | arr h =>
    simp only [codesOf]
    cases e : codesL _ with
    | nil => rfl
    | cons r l =>
      obtain ⟨v, hv, hr⟩ := codesL_mem.mp (e ▸ List.mem_cons_self ..)
      cases h v hv <;> simp_all [codesOf]
  | _ => first | rfl | (exfalso; simp_all; done) | (rename_i h; rcases h with h | h <;> cases h)
theorem tri_behindAt : Tri c (fun w => w.f = f) (behindAt a) fun own w => w.f = f ∧ ∀ x d, a = .out x d → ∀ j ∈ behindOf c x, j ∈ own := by
  unfold behindAt
  split
  · exact ⟨fun _ h => h, fun _ h _ => ⟨h, fun y e e1 j hj => by cases e1; exact hj⟩⟩
  · rename_i hne; exact tri_pure fun w hw => ⟨hw, fun x d e => absurd e (hne x d)⟩
/-- **Every function that lies there, however far, is one of these.** -/
theorem tri_funsAt (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hf : TabFuns c g ρ st f) (hc : Cov g ρ st f) (h : Told g ρ st P l) :
    Tri c (fun w => w.f = f) (funsAt l) fun r w => w.f = f ∧ ∀ o, OnAny st P o → ∀ b, st.objs[o]? = some b → b.live = true → ∀ k ∈ codesOf b.val, k.1 ∈ r := by
  unfold funsAt
  refine tri_bind tri_places fun n => tri_bind (tri_onward (N := fun a m => ∃ vs, Lying c f a vs ∧ ∀ v ∈ vs, ∀ b ∈ v.loans, b.loc ∈ m) fun a => ?_) fun r => ?_
  · exact tri_bind (Q := fun r w => w.f = f ∧ Lying c f a r) tri_lies fun vs => tri_pure fun w hw => ⟨hw.1, vs, hw.2, fun v hv b hb => List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hb⟩⟩
  · refine tri_pull' ?_ fun hr => tri_bind (tri_mapM (Z := fun a (k : List Nat) => ∃ vs, Lying c f a vs ∧ (∀ v ∈ vs, ∀ j ∈ v.codes, j ∈ k) ∧ ∀ x d, a = .out x d → ∀ j ∈ behindOf c x, j ∈ k) fun a _ => ?_) fun k => tri_pure fun w hw => ⟨hw.1, ?_⟩
    · refine (tri_bind (tri_mapM (P := fun w => w.f = f) (Z := fun _ (_ : List Nat) => True) fun a _ => ?_) fun k => tri_pure (Q := fun _ _ => True) fun w hw => trivial).no
      exact tri_bind (tri_behindAt (c := c)) fun own => tri_bind (Q := fun r w => w.f = f ∧ Lying c f a r) (tri_lies.pre fun _ h => h.1) fun vs => tri_pure fun w hw => ⟨hw.1, trivial⟩
    · refine tri_bind tri_behindAt fun own => tri_pull' ?_ fun ho => tri_bind (Q := fun r w => w.f = f ∧ Lying c f a r) tri_lies fun vs => tri_pure fun w hw => ?_
      · exact (tri_bind (Q := fun r w => w.f = f ∧ Lying c f a r) tri_lies fun vs => tri_pure (Q := fun _ _ => True) fun _ _ => trivial).no
      · exact ⟨hw.1, vs, hw.2, fun v hv j hj => List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v, hv, hj⟩)), fun x d e j hj => List.mem_append.mpr (.inl (ho x d e j hj))⟩
    · obtain ⟨h1, h2⟩ := hr
      -- Each object is in one of the places that were gone through.
      have near : ∀ o, OnAny st P o → Near g ρ st r o := by
        intro o ho
        induction ho with
        | here hp => obtain ⟨_, a, ha, hi⟩ := h _ hp; exact ⟨_, h1 _ (mem_locs.mpr ⟨a, ha, rfl⟩), .inl hi⟩
        | on _ h3 h4 h5 h6 ih =>
          rename_i m b q o _
          subst h6
          obtain ⟨a, ha, hi⟩ := ih
          obtain ⟨m1, ⟨vs, hL, hv⟩, hm⟩ := h2 a ha
          have go : ∀ v ∈ vs, ∀ l ∈ v.loans, Tells g ρ st l q → Near g ρ st r q.o := fun v hv1 l hl ht => ⟨_, hm _ (hv v hv1 l hl), .inl ht.1⟩
          rcases hi with hi | ⟨x, d, e, rfl, hi⟩
          · cases a with
            | var x => obtain ⟨l, hl, ht1⟩ := (hc.vars x m b hi h3).loans q h5; exact go _ (hL.1 x rfl) l hl ht1
            | glob n => obtain ⟨l, hl, ht1⟩ := hb.globs n _ ⟨m, b, hi, h3, h4, rfl⟩ q h5; exact go _ (hL.2.1 n rfl) l hl ht1
            | node => obtain ⟨l, hl, ht1⟩ := hb.nodes _ ⟨m, b, hi, h3, h4, rfl⟩ q h5; exact go _ (hL.2.2.1 rfl) l hl ht1
            | text => rw [text_none ht hi h3] at h5; simp at h5
            | raw => exact hi.elim
            | out x d =>
              rcases hc.outs x d _ ⟨m, b, hi, h3, h4, rfl⟩ q h5 with h7 | ⟨u, hu, l, hl, h7⟩
              · exact ⟨_, ha, .inr ⟨x, d, _, rfl, h7.1⟩⟩
              · exact go u (hL.2.2.2 x d d u rfl hu) l hl h7
          · rcases hc.outs x e _ ⟨m, b, hi, h3, h4, rfl⟩ q h5 with h7 | ⟨u, hu, l, hl, h7⟩
            · exact ⟨_, ha, .inr ⟨x, d, _, rfl, h7.1⟩⟩
            · exact go u (hL.2.2.2 x d e u rfl hu) l hl h7
      intro o ho b h3 h4 j hj
      obtain ⟨a, ha, hi⟩ := near o ho
      obtain ⟨k1, hk1, vs, hL, hv, hown⟩ := hw.2 a ha
      suffices hs : j.1 ∈ k1 from mem_uns.mpr (.inr ⟨k1, hk1, hs⟩)
      have far : ∀ x d e, a = .out x d → Is g ρ st (.out x e) o → j.1 ∈ k1 := by
        intro x d e h5 h6
        rcases hf.outs x e _ ⟨o, b, h6, h3, h4, rfl⟩ j hj with h7 | ⟨e', u, hu, h7⟩
        · exact hown x d h5 _ h7
        · exact hv u (hL.2.2.2 x d e' u h5 hu) _ h7
      rcases hi with hi | ⟨x, d, e, h5, hi⟩
      · cases a with
        | var x => exact hv _ (hL.1 x rfl) _ ((hc.vars x o b hi h3).codes j hj).1
        | glob n => exact hv _ (hL.2.1 n rfl) _ (hf.globs n _ ⟨o, b, hi, h3, h4, rfl⟩ j hj)
        | node => exact hv _ (hL.2.2.1 rfl) _ (hf.nodes _ ⟨o, b, hi, h3, h4, rfl⟩ j hj)
        | text =>
          exfalso
          rcases ht.typed.fits o b h3 with e | e
          · rw [e] at hj; simp [codesOf] at hj
          · rw [ht.typed.text o b h3 hi] at e; exact absurd hj (by rw [text_codes e]; simp)
        | raw => exact hi.elim
        | out x d => exact far x d d rfl hi
      · exact far x d e h5 hi
/-! ## What the machine does when it calls -/
/-- The objects that a value leads to: by a reference, or as a variable that a closure has. -/
def LeadsTo (v : Val) (o : Nat) : Prop := (∃ r ∈ refs v, r.o = o) ∨ ∃ k ∈ codesOf v, ∃ p ∈ k.2, p.2 = o
/-- The parameters get their values: each is a new object. This is what `step` does for `.call`. -/
def enter (st : St) (vars : Env) (vals : List (Nat × Val)) : St × Env := vals.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)
/-- What each variable leads to when the function begins. -/
def firstOf (st : St) (ρ' : Env) (vals : List (Nat × Val)) (x o : Nat) : Prop := match vals.lookup x with
  | some v => LeadsTo v o
  | none => On1 st (fun m => ρ'.lookup x = some m) o
theorem enter_objs : ∀ {vals : List (Nat × Val)} {st : St} {vars : Env}, (enter st vars vals).1.objs = st.objs ++ vals.map fun p => { val := p.2 }
  | [], st, vars => by simp [enter]
  | (x, v) :: l, st, vars => by
    show (enter _ _ l).1.objs = _
    rw [enter_objs (vals := l)]; simp [new]
theorem enter_other : ∀ {vals : List (Nat × Val)} {st : St} {vars : Env}, vals.lookup x = none → (enter st vars vals).2.lookup x = vars.lookup x
  | [], _, _, _ => rfl
  | (y, v) :: l, st, vars, h => by
    rw [List.lookup_cons] at h
    split at h
    · simp at h
    · rename_i hne
      show (enter _ _ l).2.lookup x = _
      rw [enter_other (vals := l) h]
      show List.lookup x ((y, st.objs.length) :: vars) = _
      rw [List.lookup_cons, hne]
theorem enter_param : ∀ {vals : List (Nat × Val)} {st : St} {vars : Env}, (vals.map (·.1)).Nodup → vals.lookup x = some v →
    ∃ o, (enter st vars vals).2.lookup x = some o ∧ st.objs.length ≤ o ∧ (enter st vars vals).1.objs[o]? = some { val := v }
  | [], _, _, _, h => by simp at h
  | (y, u) :: l, st, vars, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      have he : x = y := by simpa using he
      subst he; cases h
      have h0 : l.lookup x = none := by
        cases hl : l.lookup x with
        | none => rfl
        | some w => exact absurd (List.mem_map_of_mem (Num.lookup_mem hl)) hn.1
      refine ⟨st.objs.length, ?_, Nat.le_refl _, ?_⟩
      · show (enter _ _ l).2.lookup x = _
        rw [enter_other h0]; show List.lookup x ((x, st.objs.length) :: vars) = _; simp
      · rw [enter_objs]; simp
    · obtain ⟨o, h1, h2, h3⟩ := enter_param (vals := l) (st := (new st vars y u).1) (vars := (new st vars y u).2) hn.2 h
      refine ⟨o, h1, ?_, h3⟩
      simp only [new, List.length_append, List.length_singleton] at h2; omega
/-- What is known where a function is called. -/
structure Calling (g : Call) (ρ : Env) (st : St) (vars' : Env) (ps : List Nat) (vs : List Val) (gs : List Judge.Got) (via : List Loan) : Prop where
  /-- each argument is known, and is there -/
  args : ∀ x v a, (ps.zip vs).lookup x = some v → (ps.zip gs).lookup x = some a → Val' g ρ st v a.v ∧ ∀ r ∈ refs v, There st r
  size : vs.length = ps.length ∧ gs.length = ps.length
  /-- the variables that the closure has are told by its loans; one that has a name here is the one of that name -/
  vars : ∀ x o, (x, o) ∈ vars' → (∃ l ∈ via, Is g ρ st l.loc o) ∧ ((∃ l ∈ via, l.loc = .var x) → ρ.lookup x = some o) ∧ Good st o
  /-- a closure has variables, not nodes -/
  plain : ∀ v ∈ vs, ∀ k ∈ codesOf v, ∀ p ∈ k.2, Good st p.2
theorem zip_none {ps : List Nat} {a : List α} {b : List β} (h : a.length = ps.length) (h' : b.length = ps.length) : (ps.zip a).lookup x = none ↔ (ps.zip b).lookup x = none := by
  induction ps generalizing a b with
  | nil => simp
  | cons p ps ih =>
    cases a with
    | nil => simp at h
    | cons u a =>
      cases b with
      | nil => simp at h'
      | cons w b =>
        simp only [List.zip_cons_cons, List.lookup_cons]
        split
        · simp
        · exact ih (by simpa using h) (by simpa using h')
/-- **What the machine hands over is what the judge says is handed over.** -/
theorem Calling.handed (h : Calling g ρ st vars' ps vs gs via) : Handed g ρ st (ps.zip gs) via (enter st vars' (ps.zip vs)).2 (firstOf st (enter st vars' (ps.zip vs)).2 (ps.zip vs)) := by
  have hz := fun x => zip_none (x := x) h.size.1 h.size.2
  refine ⟨fun x a ha o ho => ?_, fun x o hx ho m hm => ?_, fun x o hx => ?_⟩
  · unfold firstOf at ho
    cases hv : (ps.zip vs).lookup x with
    | none => rw [(hz x).mp hv] at ha; simp at ha
    | some v =>
      rw [hv] at ho
      obtain ⟨h1, h2⟩ := h.args x v a hv ha
      rcases ho with ⟨r, hr, rfl⟩ | ⟨k, hk, p, hp, rfl⟩
      · obtain ⟨l, hl, ht⟩ := h1.loans r hr; exact ⟨(h2 r hr).good, l, hl, ht.1⟩
      · obtain ⟨l, hl, ht⟩ := (h1.codes k hk).2 p hp
        exact ⟨h.plain v (List.of_mem_zip (Num.lookup_mem hv)).2 k hk p hp, l, hl, ht⟩
  · subst hm
    rw [enter_other ((hz x).mpr hx)] at ho
    obtain ⟨⟨l, hl, hi⟩, h2, h3⟩ := h.vars x m (Num.lookup_mem ho)
    refine ⟨h3, ?_⟩
    unfold outerOf
    dsimp only
    split
    · exact ⟨l, hl, hi⟩
    · rename_i hne
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (fun e => hne (List.isEmpty_iff.mpr e))
      have hk' := List.mem_filter.mp hk
      have e : k.loc = .var x := by simpa using hk'.2
      exact ⟨k, hk, by rw [e]; exact h2 ⟨k, hk'.1, e⟩⟩
  · unfold firstOf; rw [(hz x).mpr hx]
/-- What was there goes on being there, and no place of the caller is another one. -/
theorem enter_is {S : Sig} (h : Is (Call.of g st first S) ρ' (enter st vars vals).1 l o) : Is (Call.of g st first S) ρ' st l o := by
  cases l with
  | node =>
    obtain ⟨b, h1, h2⟩ := h
    refine ⟨b, ?_, h2⟩
    rw [enter_objs, List.getElem?_append] at h1
    split at h1
    · exact h1
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨_, _, rfl⟩ := h1; simp at h2
  | _ => exact h
/-- **A call, from both sides**: what one of its places is when the function begins, which the machine has put its arguments into, is told
by what the judge makes of that place for the caller. -/
theorem tri_call_place {S : Sig} (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (hn : Calling g ρ st vars' ps vs gs via) (hl : ∀ x, l.loc = .var x → (ps.zip gs).lookup x = none) :
    Tri c (fun w => w.f = f) (seenAs (ps.zip gs) via l) fun r w => w.f = f ∧
      ∀ o, Is (Call.of g st (firstOf st (enter st vars' (ps.zip vs)).2 (ps.zip vs)) S) (enter st vars' (ps.zip vs)).2 (enter st vars' (ps.zip vs)).1 l.loc o → ∃ a ∈ r, Is g ρ st a.loc o :=
  (tri_seenAs ht hb hc hn.handed hl).post fun _ _ h => ⟨h.1, fun o ho => h.2 o (enter_is ho)⟩
/-! ## What the one who is called may rely on -/
theorem onAny_mono (h : ∀ o, P o → OnAny st Q o) (ho : OnAny st P o) : OnAny st Q o := by
  induction ho with
  | here hp => exact h _ hp
  | on _ h1 h2 h3 h4 ih => exact .on ih h1 h2 h3 h4
theorem onBy_any : ∀ d o, OnBy st P (d + 2) o → OnAny st (OnBy st P 2) o
  | 0, _, h => .here h
  | d + 1, _, ⟨m, _, _, h1, h2, h3, h4, h5⟩ => .on (onBy_any d m h1) h2 h3 h4 h5
/-- Behind the references of the caller lies what `out` says of them: `Cov.outs` when the function begins. `hin`: no reference leads to where
nothing is yet. -/
theorem begins_outs {S : Sig} (hin : ∀ x d o, outsAt st first x d o → o < st.objs.length) (h : Lies (Call.of g st first S) ρ' (enter st vars vals).1 (.out x d) v) :
    ∀ r ∈ refs v, Tells (Call.of g st first S) ρ' (enter st vars vals).1 (loan (.out x (min (d + 1) 3)) true) r := by
  obtain ⟨o, b, hi, ho, hl, rfl⟩ := h
  intro r hr
  refine ⟨?_, fun h => h.elim⟩
  have hi : outsAt st first x d o := hi
  rw [enter_objs, List.getElem?_append_left (hin x d o hi)] at ho
  show outsAt st first x (min (d + 1) 3) r.o
  match d, hi with
  | 1, hi => exact ⟨o, b, r, hi, ho, hl, hr, rfl⟩
  | 2, hi => exact .here ⟨o, b, r, hi, ho, hl, hr, rfl⟩
  | d + 3, hi =>
    rw [show min (d + 3 + 1) 3 = 3 by omega]
    have hi : OnAny st (OnBy st (first x) (d + 2)) o := hi
    exact .on (onAny_mono (onBy_any d) hi) ho hl hr rfl
/-! ## Who is called meanwhile -/
theorem tri_both {m : J α} (h : Tri c P m Q) (h' : Tri c P' m Q') : Tri c (fun w => P w ∧ P' w) m fun a w => Q a w ∧ Q' a w :=
  ⟨h.mono, fun w hw he => ⟨h.spec w hw.1 he, h'.spec w hw.2 he⟩⟩
/-- `p` is among the closures that this function calls. It stays so, whatever is looked at. -/
def Says (p : Nat) (w : W) : Prop := p ∈ w.sum.calls
theorem says_stales : Tri c (Says p) (stales l) fun _ => Says p := by
  unfold stales
  refine by_read (by_get fun k => tri_ite (fun _ => ?_) fun _ => by_get fun k' => tri_ite (fun _ => by_read ?_) fun _ => tri_pure fun w hw => hw.2.2)
  · cases l <;> first | exact tri_err | exact tri_pure fun w h => h.2
  · cases l with
    | glob g => exact by_get fun k2 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun w hw => hw.2.2.2
    | out y d => exact by_get fun k2 => tri_ite (fun _ => tri_err) fun _ => tri_pure fun w hw => hw.2.2.2
    | _ => exact tri_pure fun w hw => hw.2.2
theorem says_looks : Tri c (Says p) (looks l) fun _ => Says p := by
  unfold looks
  refine tri_bind says_stales fun _ => ?_
  cases l with
  | glob g => exact by_get fun k => tri_ite (fun _ => tri_tell fun w h => h.2) fun _ => tri_pure fun w h => h.2
  | _ => exact tri_pure fun _ h => h
theorem says_touch : Tri c (Says p) (touch l) fun _ => Says p :=
  by_mine fun _ => by_ofClo fun _ => tri_ite (fun _ => tri_tell fun _ h => h) fun _ => tri_pure fun _ h => h
theorem says_inLoc : Tri c (Says p) (inLoc l) fun _ => Says p := by
  unfold inLoc
  refine tri_bind says_touch fun _ => tri_bind says_looks fun _ => ?_
  cases l with
  | var x => exact tri_bind (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun v => tri_pure fun w hw => hw.2
  | glob n => exact by_read (tri_pure fun w hw => hw)
  | out x d =>
    refine by_get fun k0 => tri_bind (((tri_forM (Z := fun _ => True) fun a _ => ?_).pre fun _ h => h.2).post fun _ _ h => h.1) fun _ => by_behind (tri_pure fun w hw => hw)
    split
    · exact tri_err
    · exact tri_pure fun _ h => ⟨h, trivial⟩
  | node => exact by_read (tri_pure fun w hw => hw)
  | text => exact tri_pure fun w hw => hw
  | raw => exact tri_pure fun w hw => hw
theorem says_ahead : Tri c (Says p) (ahead l) fun _ => Says p := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun _ _ => True) fun a _ => ?_) fun r => tri_pure fun w hw => hw.1
  exact tri_ite (fun _ => tri_pure fun w hw => ⟨hw, trivial⟩) fun _ => tri_bind says_inLoc fun _ => tri_pure fun w hw => ⟨hw, trivial⟩
theorem says_aheadBy : ∀ {n l}, Tri c (Says p) (aheadBy n l) fun _ => Says p
  | 0, _ => tri_pure fun _ h => h
  | _ + 1, _ => tri_bind says_ahead fun _ => says_aheadBy
theorem says_aheadAll : ∀ {n l}, Tri c (Says p) (aheadAll n l) fun _ => Says p
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | _ + 1, _ => tri_bind says_ahead fun _ => tri_ite (fun _ => tri_pure fun _ h => h) fun _ => says_aheadAll
theorem says_seenAs : Tri c (Says p) (seenAs as via l) fun _ => Says p := by
  unfold seenAs
  split
  · exact tri_pure fun _ h => h
  · refine tri_bind (Q := fun _ => Says p) (tri_bind says_aheadBy fun _ => tri_ite (fun _ => tri_bind tri_places fun _ => says_aheadAll) fun _ => tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h
  · exact tri_pure fun _ h => h
theorem tri_ahead_f : Tri c (fun w => w.f = f) (ahead l) fun _ w => w.f = f := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun _ _ => True) fun a _ => ?_) fun r => tri_pure fun w hw => hw.1
  exact tri_ite (fun _ => tri_pure fun w hw => ⟨hw, trivial⟩) fun _ => tri_bind tri_inLoc_f fun _ => tri_pure fun w hw => ⟨hw, trivial⟩
theorem tri_aheadBy_f : ∀ {n l}, Tri c (fun w => w.f = f) (aheadBy n l) fun _ w => w.f = f
  | 0, _ => tri_pure fun _ h => h
  | _ + 1, _ => tri_bind tri_ahead_f fun _ => tri_aheadBy_f
theorem tri_aheadAll_f : ∀ {n l}, Tri c (fun w => w.f = f) (aheadAll n l) fun _ w => w.f = f
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | _ + 1, _ => tri_bind tri_ahead_f fun _ => tri_ite (fun _ => tri_pure fun _ h => h) fun _ => tri_aheadAll_f
/-- Asking for the places changes nothing of what is known. -/
theorem tri_seenAs_f {F : Fact → Prop} : Tri c (fun w => F w.f) (seenAs as via l) fun _ w => F w.f := by
  have h : ∀ f, Tri c (fun w => w.f = f) (seenAs as via l) fun _ w => w.f = f := by
    intro f
    unfold seenAs
    split
    · exact tri_pure fun _ h => h
    · refine tri_bind (Q := fun _ w => w.f = f) (tri_bind tri_aheadBy_f fun _ => tri_ite (fun _ => tri_bind (tri_places (P := fun w => w.f = f)) fun _ => tri_aheadAll_f) fun _ => tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h
    · exact tri_pure fun _ h => h
  exact ⟨(h { vs := #[] }).mono, fun w hw he => by have := (h w.f).spec w rfl he; rw [this]; exact hw⟩
/-- What the closure has is told here, and what of it is in the hands of one who gave a closure to this function, is said of that one:
`calls` has it. -/
def Reported (c : Cx) (g : Call) (ρ : Env) (st : St) (e : Env) (w : W) : Prop :=
  ∀ q ∈ e, ∃ l, Is g ρ st l q.2 ∧ ∀ p, l = .out p 1 → (∃ a b, c.f.types.getD p .void = .clo a b) → Says p w
/-- The closure's variables are told by these loans, and one that has a name here is the one of that name. -/
def Held (g : Call) (ρ : Env) (st : St) (e : Env) (to : List Loan) : Prop :=
  ∀ q ∈ e, (∃ l ∈ to, Is g ρ st l.loc q.2) ∧ ((∃ l ∈ to, l.loc = .var q.1) → ρ.lookup q.1 = some q.2) ∧ Good st q.2
/-- Function `k` calls closure `j` with the variables `e`: one of its arguments, or one that lies in a variable outside of it. -/
def Next (c : Cx) (ρ : Env) (st : St) (own : Nat → Prop) (k : Nat) (vals : List (Nat × Val)) (env : Env) (j : Nat) (e : Env) : Prop :=
  ∃ q ∈ (c.t.sums.getD k {}).calls, vals.lookup q = some (.code j e) ∨ vals.lookup q = none ∧ own q ∧ ∃ o b, (q, o) ∈ env ∧ ρ.lookup q = some o ∧ st.objs[o]? = some b ∧ b.val = .code j e
/-- And so on; `s`: those that called it. -/
inductive Comes (c : Cx) (ρ : Env) (st : St) (own : Nat → Prop) : List Nat → Nat → List (Nat × Val) → Env → List Nat → Nat → Env → Prop
  | one : Next c ρ st own k vals env j e → Comes c ρ st own s k vals env s j e
  | on : Next c ρ st own k vals env m e' → m ∉ s → Comes c ρ st own (m :: s) m [] e' s' j e → Comes c ρ st own s k vals env s' j e
/-- What is said of the closures that are called stays said. -/
def Kept (c : Cx) (m : J α) : Prop := ∀ p, Tri c (Says p) m fun _ => Says p
theorem Kept.keeps {m : J α} (h : Kept c m) {Z : W → Prop} (hz : ∀ w w', (∀ p, Says p w → Says p w') → Z w → Z w') : Tri c Z m fun _ => Z :=
  ⟨(h 0).mono, fun w hw he => hz w _ (fun p hp => (h p).spec w hp he) hw⟩
theorem Reported.mono (hs : ∀ p, Says p w → Says p w') (h : Reported c g ρ st e w) : Reported c g ρ st e w' :=
  fun q hq => let ⟨l, h1, h2⟩ := h q hq; ⟨l, h1, fun p e1 e2 => hs p (h2 p e1 e2)⟩
/-- One after the other, where what is said of each one also speaks of what was told. -/
theorem tri_forM_told {l : List α} {f : α → J Unit} {I : W → Prop} {Z : α → W → Prop} (h : ∀ a ∈ l, Tri c I (f a) fun _ w => I w ∧ Z a w)
    (hk : ∀ a ∈ l, Kept c (f a)) (hz : ∀ a w w', (∀ p, Says p w → Says p w') → Z a w → Z a w') : Tri c I (l.forM f) fun _ w => I w ∧ ∀ a ∈ l, Z a w := by
  induction l with
  | nil => exact tri_pure fun _ h => ⟨h, by simp⟩
  | cons a l ih =>
    show Tri c I (f a >>= fun _ => l.forM f) _
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun a ha => hk a (List.mem_cons_of_mem _ ha))
    have kl : ∀ {l : List α}, (∀ a ∈ l, Kept c (f a)) → Kept c (l.forM f) := by
      intro l hk p
      exact ((tri_forM (P := Says p) (Z := fun _ => True) fun a ha => (hk a ha p).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1)
    have h3 := (kl fun a ha => hk a (List.mem_cons_of_mem _ ha)).keeps (hz a)
    refine tri_bind h1 fun _ => (tri_both h2 h3).post fun _ w hw => ⟨hw.1.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw.2
    · exact hw.1.2 x hx
theorem kept_forM {l : List α} {f : α → J Unit} (h : ∀ a ∈ l, Kept c (f a)) : Kept c (l.forM f) := fun p =>
  ((tri_forM (P := Says p) (Z := fun _ => True) fun a ha => (h a ha p).post fun _ _ h => ⟨h, trivial⟩).post fun _ _ h => h.1)
/-- Whatever comes out has this. -/
theorem tri_mapM_all {l : List α} {f : α → J β} {Z : β → Prop} (h : ∀ a ∈ l, Tri c P (f a) fun b w => P w ∧ Z b) : Tri c P (l.mapM f) fun r w => P w ∧ ∀ b ∈ r, Z b := by
  induction l with
  | nil => exact tri_pure fun _ h => ⟨h, by simp⟩
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine ⟨fun w he => (h a (List.mem_cons_self ..)).mono w ((ih fun a ha => h a (List.mem_cons_of_mem _ ha)).mono _ he), fun w hp he => ?_⟩
    have h3 := (h a (List.mem_cons_self ..)).spec w hp ((ih fun a ha => h a (List.mem_cons_of_mem _ ha)).mono _ he)
    have h4 := (ih fun a ha => h a (List.mem_cons_of_mem _ ha)).spec _ h3.1 he
    refine ⟨h4.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h3.2
    · exact h4.2 b hb
theorem tri_inLoc_var : Tri c (fun w => w.f = f) (inLoc (.var x)) fun r w => w.f = f ∧ r.1 = (f.vs.getD x {}).loans := by
  unfold inLoc
  exact tri_bind (tri_touch (· = f)) fun _ => tri_bind tri_looks fun _ => tri_bind tri_usable fun _ => by_vf fun v => tri_pure fun w hw => ⟨hw.2.1.1, by rw [hw.1, hw.2.1.1]⟩
/-- One reference on from variable `x` is where its loans lead, and nowhere else. -/
theorem tri_ahead_var (h : ∀ a ∈ l, a.loc = .var x) (h0 : l ≠ []) : Tri c (fun w => w.f = f) (ahead l) fun r w => w.f = f ∧ ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD x {}).loans, a.loc = k := by
  unfold ahead
  have one : ∀ a ∈ l, Tri c (fun w => w.f = f) (if (a.loc == .text) = true then return [] else do
      let (m, _) ← inLoc a.loc
      return match a.loc with | .var y => m.map fun l => { l with by_ := un l.by_ (y :: a.by_) } | _ => m) fun r w => w.f = f ∧ ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD x {}).loans, a.loc = k := by
    intro a ha
    rw [h a ha]
    refine tri_ite (fun e => by simp at e) fun _ => tri_bind tri_inLoc_var fun r => tri_pure fun w hw => ⟨hw.1, fun k => ?_⟩
    rw [hw.2]
    exact ⟨fun ⟨a, h1, h2⟩ => by obtain ⟨b, h3, rfl⟩ := List.mem_map.mp h1; exact ⟨b, h3, h2⟩, fun ⟨a, h1, h2⟩ => ⟨_, List.mem_map_of_mem h1, h2⟩⟩
  refine tri_bind (tri_both (tri_mapM (P := fun w => w.f = f) (Z := fun _ (r : List Loan) => ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD x {}).loans, a.loc = k) one)
    (tri_mapM_all (P := fun w => w.f = f) (Z := fun (r : List Loan) => ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD x {}).loans, a.loc = k) one) |>.pre fun _ h => ⟨h, h⟩) fun r => tri_pure fun w hw => ⟨hw.1.1, fun k => ?_⟩
  constructor
  · rintro ⟨a, ha, e⟩
    rcases mem_uns.mp ha with ha | ⟨m, hm, ha⟩
    · simp at ha
    · exact (hw.2.2 m hm k).mp ⟨a, ha, e⟩
  · intro hk
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h0
    obtain ⟨m, hm, hz⟩ := hw.1.2 a ha
    obtain ⟨b, hb, e⟩ := (hz k).mpr hk
    exact ⟨b, mem_uns.mpr (.inr ⟨m, hm, hb⟩), e⟩
/-- What the judge knows of what the machine has where function `k` runs. -/
structure Knows (g : Call) (ρ : Env) (st : St) (named : List (Nat × Judge.Got)) (via : List Loan) (vals : List (Nat × Val)) (env : Env) : Prop where
  args : ∀ q j e, vals.lookup q = some (.code j e) → ∃ a, named.lookup q = some a ∧ j ∈ a.v.codes ∧ Held g ρ st e a.v.loans
  none : ∀ q, vals.lookup q = none → named.lookup q = none
  env : Held g ρ st env via
/-- What has to be so of all closures. `own`: the variables of the caller that have a name of their own. -/
structure Closures (c : Cx) (g : Call) (ρ : Env) (st : St) (own : Nat → Prop) (I : Fact → Prop) : Prop where
  apart : ∀ x o l, own x → ρ.lookup x = some o → Is g ρ st l o → l = .var x
  /-- the table of who gets which function is right -/
  gets : ∀ k q o b j e, own q → ρ.lookup q = some o → st.objs[o]? = some b → b.val = .code j e → q ∈ (c.t.sums.getD k {}).calls → j ∈ ((c.t.gets.getD k []).lookup q).getD []
  held : ∀ f, I f → ∀ q o b j e, own q → ρ.lookup q = some o → st.objs[o]? = some b → b.val = .code j e → Held g ρ st e (f.vs.getD q {}).loans
theorem tri_closureOf (hC : Closures c g ρ st own I) (hq : q ∈ (c.t.sums.getD k {}).calls) :
    Tri c (fun w => I w.f) (closureOf k named via q) fun r w => I w.f ∧ ∀ vals env, Knows g ρ st named via vals env → ∀ j e,
      (vals.lookup q = some (.code j e) ∨ vals.lookup q = none ∧ own q ∧ ∃ o b, (q, o) ∈ env ∧ ρ.lookup q = some o ∧ st.objs[o]? = some b ∧ b.val = .code j e) → j ∈ r.1 ∧ Held g ρ st e r.2 := by
  unfold closureOf
  split
  · rename_i a ha
    refine tri_pure fun w hw => ⟨hw, fun vals env hk j e hn => ?_⟩
    rcases hn with hn | ⟨hn, _⟩
    · obtain ⟨a', h1, h2, h3⟩ := hk.args q j e hn; rw [ha] at h1; cases h1; exact ⟨h2, h3⟩
    · rw [hk.none q hn] at ha; cases ha
  · rename_i ha
    have hw' : whence named via q 1 = (outerOf via q, 1) := by unfold whence; rw [ha]
    refine by_read ?_
    by_cases hv : ∃ l ∈ via, l.loc = .var q
    · -- The loans of variable `q`, that is.
      have ho : ∀ a ∈ outerOf via q, a.loc = .var q := by
        obtain ⟨l, hl, e⟩ := hv
        intro a h1
        unfold outerOf at h1; dsimp only at h1
        split at h1
        · rename_i he; exact absurd (List.mem_filter.mpr ⟨hl, by simp [e]⟩) (by rw [List.isEmpty_iff.mp he]; simp)
        · simpa using (List.mem_filter.mp h1).2
      have h0 : outerOf via q ≠ [] := by
        obtain ⟨l, hl, e⟩ := hv
        unfold outerOf; dsimp only
        split
        · intro e1; rw [e1] at hl; simp at hl
        · rename_i he; intro e1; rw [e1] at he; simp at he
      have one : ∀ f, I f → Tri c (fun w => w.f = f) (seenAs named via { loc := .out q 1, w := true, way := [] }) fun r w => I w.f ∧ ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (w.f.vs.getD q {}).loans, a.loc = k := by
        intro f hf
        unfold seenAs
        show Tri c _ (aheadFrom (whence named via q 1).2 1 (whence named via q 1).1 >>= _) _
        rw [hw']
        refine tri_bind (Q := fun r w => w.f = f ∧ ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD q {}).loans, a.loc = k) ?_ fun r => tri_pure fun w hw => ⟨by rw [hw.1]; exact hf, fun k => ?_⟩
        · unfold aheadFrom
          refine tri_bind (Q := fun r w => w.f = f ∧ ∀ k, (∃ a ∈ r, a.loc = k) ↔ ∃ a ∈ (f.vs.getD q {}).loans, a.loc = k) ?_ fun r => tri_ite (fun e => absurd e (by decide)) fun _ => tri_pure fun _ h => h
          exact tri_bind (tri_ahead_var ho h0) fun r => tri_pure fun _ h => h
        · rw [hw.1, ← hw.2 k]
          exact ⟨fun ⟨a, h1, h2⟩ => by obtain ⟨b, h3, rfl⟩ := List.mem_map.mp h1; exact ⟨b, h3, h2⟩, fun ⟨a, h1, h2⟩ => ⟨_, List.mem_map_of_mem h1, h2⟩⟩
      by_cases hI : ∃ f, I f
      · obtain ⟨f0, hf0⟩ := hI
        refine tri_bind (tri_fix (F := I) (one f0 hf0) one) fun r => tri_pure fun w hw => ⟨hw.1, fun vals env hk j e hn => ?_⟩
        rcases hn with hn | ⟨_, h2, o, b, h3, h4, h5, h6⟩
        · obtain ⟨a', h1, _⟩ := hk.args q j e hn; rw [ha] at h1; cases h1
        · refine ⟨hC.gets k q o b j e h2 h4 h5 h6 hq, fun x hx => ?_⟩
          have h7 := hC.held _ hw.1 q o b j e h2 h4 h5 h6 x hx
          refine ⟨?_, fun ⟨l, hl, e1⟩ => h7.2.1 ((hw.2 _).mp ⟨l, hl, e1⟩), h7.2.2⟩
          obtain ⟨l, hl, hi⟩ := h7.1
          obtain ⟨a, h8, h9⟩ := (hw.2 l.loc).mpr ⟨l, hl, rfl⟩
          exact ⟨a, h8, h9 ▸ hi⟩
      · exact (tri_bind says_seenAs fun _ => tri_pure fun _ h => h).no (Z := _) |>.weak (fun w hw => hI ⟨_, hw⟩) fun _ _ h => h
    · -- It is not one of ours: nothing is said.
      refine tri_bind (Q := fun _ w => I w.f) ?_ fun r => tri_pure fun w hw => ⟨hw, fun vals env hk j e hn => ?_⟩
      · exact tri_seenAs_f
      · rcases hn with hn | ⟨_, h2, o, b, h3, h4, h5, h6⟩
        · obtain ⟨a', h1, _⟩ := hk.args q j e hn; rw [ha] at h1; cases h1
        · obtain ⟨l, hl, hi⟩ := (hk.env _ h3).1
          exact absurd ⟨l, hl, hC.apart q o _ h2 h4 hi⟩ hv
