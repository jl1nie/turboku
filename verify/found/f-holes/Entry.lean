import Ku.EventTypCore
/-! # Two more things that could not be known where a function begins

Both are of `Cov` as it was before "G: what is known where a function begins". Nothing goes wrong on the machine, and the judge takes both programs
(`entry-examples.txt`). This file is of the definitions as they were: it builds on the commit before that one, not on later ones. -/
namespace Ku.Event.Revised.HoleEntry
open Ku Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit false

/-- Object 0; something that leads to object 2; a node whose arena began again. -/
def st : St := { objs := [{ val := .int 0 }, { val := .ref 2 [] true none 0 true }, { val := .int 7, live := false, arena := some 0 }], orc := [] }
theorem gone : ¬ There st ⟨2, [], true, none, 0, true⟩ := fun h => by
  obtain ⟨v, h, _⟩ := h _ .here
  simp [st, St.read, St.obj, bind, Got.bind] at h

/-! ## `Cov.stale`: a global variable that is set first and then looked at

    var p: Option<Shared<N>>
    fn again() { p = Some(new N(4, "cd"))
     if let Some(q) = p { print("{q.v} ") } }

`again` is called when the arena began again and `p` still leads to a node from before. `p` is in `Sum.touch` of `again`, so `TypCore.hot` says that it is
looked at; but not in `Sum.needs`. -/
theorem again_cannot_begin {g : Call} {ρ : Env} {f : Fact} (globs : g.globs = 2) (hot : g.hot (.glob 1)) (stale : f.stale = []) (old : f.old = false) : ¬ Cov g ρ st f := fun h =>
  gone (h.stale (.glob 1) _ 1 (.inl rfl) ⟨1, _, ⟨rfl, by rw [globs]; decide⟩, rfl, rfl, rfl⟩ hot (by rw [stale]; simp) ⟨2, [], true, none, 0, true⟩ (List.mem_singleton.mpr rfl) (by rw [old]; simp))

/-! ## `Cov.outs`: one of the things that may lie behind a parameter went bad

    fn two(p: &mut H, m: &mut [..3][3]u8, c: bool) {
     if c { p.r = g[..] } else { p.r = p.l[0][..] }
     p.l.clear()
     look(p)
     p.* = H(g[..], 4, m) }

`look` copies `p.r` and does not go where it leads. Of what lies there the caller knew nothing any more once one of it went bad, not even that a
global variable, a text or a node is there. So what the caller knows is so in a memory in which `look` cannot begin. -/
def types : Objs := { n := 3, of := fun o => match o with
  | 1 => ⟨.ref .i32, false, false⟩ | 2 => { ty := .i32, node := true, text := false } | _ => ⟨.i32, false, false⟩ }
def world : World := { D := { structs := #[], enums := #[], globals := #[], sigs := #[] }, ty := fun _ _ => .void, params := fun _ => [], ret := fun _ => .void, globs := 1, glob := fun _ => .i32 }
def place : Ref := ⟨1, [], true, none, 0, false⟩
/-- `first` is where the parameter leads, here as in the one who calls. -/
def call (start : Nat) : Call where
  start := start
  globs := 1
  outs := fun x d k => x = 0 ∧ d = 1 ∧ k = place
  firm := fun _ => False
  mine := fun _ => true
  hot := fun l => l = .out 0 1
  inner := []
  S := world
  T := types
def known : Fact := { vs := #[], outs := [(.out 0 1, { has := .bad "R14 what it looks at changes", loans := [loan .node true] })], marks := [⟨START, [], [], [], []⟩] }
theorem firm_node : Firm (call 3) ⟨2, [], true, none, 0, true⟩ := ⟨.inr (.inr rfl), plain_nil rfl rfl⟩

theorem look_cannot_begin {ρ : Env} {f : Fact} (outs : f.outs = []) (stale : f.stale = []) (old : f.old = false) : ¬ Cov (call 3) ρ st f := fun h => by
  obtain ⟨a, _, _, h1⟩ := h.outs 0 1 (.ref 2 [] true none 0 true) rfl ⟨place, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ ⟨2, [], true, none, 0, true⟩ (List.mem_singleton.mpr rfl)
  exact gone (h1 (by rw [stale]; simp) (by rw [old]; simp) (by rw [outs]; simp) (.inr firm_node))

theorem caller_knows : Cov (call 3) [] st known := by
  have lies : ∀ {l v r}, Lies (call 3) [] st l v → r ∈ refs v → l = .out 0 1 ∧ r = ⟨2, [], true, none, 0, true⟩ := by
    intro l v r h hr
    have obj : ∀ {o : Nat} {b : Obj}, st.objs[o]? = some b → b.live = true → r ∈ refs b.val → o = 1 := by
      intro o b h1 h2 h3
      match o with
      | 0 => cases h1; cases h3
      | 1 => rfl
      | 2 => cases h1; cases h2
      | _ + 3 => simp [st] at h1
    cases l with
    | out x d =>
      obtain ⟨k, b, ⟨rfl, rfl, rfl⟩, h2, h3, h4⟩ := h
      cases h2; cases h4; exact ⟨rfl, List.mem_singleton.mp hr⟩
    | var x => obtain ⟨o, b, h1, _⟩ := h; cases h1
    | glob n => obtain ⟨o, b, ⟨rfl, h1⟩, h2, h3, rfl⟩ := h; have := obj h2 h3 hr; subst this; exact absurd h1 (by decide)
    | node =>
      obtain ⟨o, b, ⟨b', h1, h5⟩, h2, h3, rfl⟩ := h; have := obj h2 h3 hr; subst this; cases h1; cases h5
    | text =>
      obtain ⟨o, b, h1, h2, h3, rfl⟩ := h; have := obj h2 h3 hr; subst this; cases h1
    | raw => obtain ⟨o, b, h1, _⟩ := h; exact h1.elim
  have owned : ∀ {l v}, Lies (call 3) [] st l v → v.owned = [] := by
    intro l v h
    have obj : ∀ {o : Nat} {b : Obj}, st.objs[o]? = some b → b.val.owned = [] := by
      intro o b h1
      match o with
      | 0 => cases h1; rfl
      | 1 => cases h1; rfl
      | 2 => cases h1; rfl
      | _ + 3 => simp [st] at h1
    cases l with
    | out x d => obtain ⟨k, b, ⟨rfl, rfl, rfl⟩, h2, h3, h4⟩ := h; cases h2; cases h4; rfl
    | _ => obtain ⟨o, b, _, h2, _, rfl⟩ := h; exact obj h2
  refine ⟨fun x o h => (by cases h), fun x h => (by simp [known] at h), fun x o b h => (by cases h), ?_, ?_, ⟨_, List.mem_singleton.mpr rfl, rfl, ?_, ?_⟩, ?_, fun x l h => (by cases h), ?_, ?_, .inl rfl, trivial⟩
  · intro x d v _ h r hr
    obtain ⟨e, rfl⟩ := lies h hr
    cases e
    refine ⟨loan .node true, .inr ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩, ?_, fun _ _ bad => absurd rfl (bad _ "R14 what it looks at changes" (List.mem_singleton.mpr rfl))⟩
    exact ⟨⟨_, _, [], ⟨rfl, plain_nil rfl rfl⟩, rfl, rfl, fun h _ => h, ⟨_, rfl, rfl⟩, rfl⟩, fun _ => rfl, fun _ m hm => by cases hm⟩
  · intro l n v k a s _ h ho; rw [owned h] at ho; cases ho
  · intro l v _ _ h r hr _ hs
    obtain ⟨rfl, rfl⟩ := lies h hr
    exact absurd hs (by decide)
  · intro l x v e h _ r hr _
    obtain ⟨rfl, rfl⟩ := lies h hr
    cases e
  · intro l v a _ _ h r hr ho
    obtain ⟨rfl, rfl⟩ := lies h hr
    exact absurd ho.1 (by decide)
  · intro l v n e h _ _ r hr _
    obtain ⟨e', _⟩ := lies h hr
    cases e'
  · exact ⟨fun _ => 0, ⟨fun x n h => by simp [St.var, Env.obj, bind, Got.bind] at h, fun x o w wr i n b s h => by simp [St.var, Env.obj, bind, Got.bind] at h⟩, fun p h => (by cases h), fun p h => (by cases h)⟩
#print axioms again_cannot_begin
#print axioms look_cannot_begin
#print axioms caller_knows
end Ku.Event.Revised.HoleEntry
