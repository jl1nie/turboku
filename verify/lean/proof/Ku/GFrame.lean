import Ku.Runs
import Ku.Steps
import Ku.After
/-! # G 1: a call leaves the variables of its caller there, and where closures come from

Nothing of the judge is needed for this: it is so for the machine, whatever the types say, if the program passes two checks. `endsOwn`: each list
of names that end holds only names that begin in the function itself, or that no closure of it is ever made with (the compiler lists hidden
variables that it does not use; they stand for nothing then). `plain`: what is written in the program as a value holds no closure with
variables. And the code that is not in ku has to keep it too (`OutsideStays`).

The reason: a closure cannot be called with a variable of another that has the name of one of its own (`step`), and each closure value that
there is was made by an event of the program, with the names that stand there, and leads to variables (`Made`). So the names that end lead to
objects that were made since the function began; and an arena lets go of nodes only. -/
namespace Ku.G
open Ku.Base Ku.Cover
set_option autoImplicit true
variable {st s s1 s2 s3 : St} {ρ : Env} {pr : Prog} {rest : Rest} {e : Ev} {B k : Nat}

/-- If it comes out well, `Q` holds. -/
def Ends (m : Got α) (Q : α → Prop) : Prop := ∀ a, m = .ok a → Q a
theorem Ends.pure {Q : α → Prop} (h : Q a) : Ends (.ok a) Q := fun _ e => by cases e; exact h
theorem Ends.bad {Q : α → Prop} : Ends (.bad w) Q := fun _ e => by cases e
theorem Ends.stop {Q : α → Prop} : Ends .stop Q := fun _ e => by cases e
theorem Ends.bind {m : Got α} {f : α → Got β} {Q : β → Prop} (P : α → Prop) (h : Ends m P) (k : ∀ a, P a → Ends (f a) Q) : Ends (m.bind f) Q :=
  fun b e => have ⟨a, h1, h2⟩ := Got.bind_ok e; k a (h a h1) b h2
theorem Ends.mono {Q R : α → Prop} (h : Ends m Q) (k : ∀ a, Q a → R a) : Ends m R := fun a e => k a (h a e)
theorem Ends.ite {m n : Got α} {Q : α → Prop} {c : Prop} [Decidable c] (h : c → Ends m Q) (k : ¬ c → Ends n Q) : Ends (if c then m else n) Q := by
  split
  · exact h ‹_›
  · exact k ‹_›
theorem Ends.any {m : Got α} : Ends m fun _ => True := fun _ _ => trivial
theorem Ends.eq {m : Got α} : Ends m fun a => m = .ok a := fun _ e => e

/-! ## Where closures come from -/
/-- The names of variables that closures of function `j` are made with, in the whole program. -/
def taken (pr : Prog) (j : Nat) : List Nat := pr.funs.flatMap fun f => f.evs.flatMap fun e => match e.what with | .def_ _ (.clo i xs) _ => if i = j then xs else [] | _ => []
/-- The names that begin in function `k`. -/
def mineIn (pr : Prog) (k : Nat) : List Nat := (pr.funs[k]?).elim [] (·.mine)
/-- A variable lies there: no global, and no node. -/
def Slot (pr : Prog) (st : St) (o : Nat) : Prop := pr.globs.length ≤ o ∧ ∃ b : Obj, st.objs[o]? = some b ∧ b.arena = none
/-- **A closure of `j` with these variables may come out of the program**: each has a name that closures of `j` are made with, each leads to a variable,
and no two to the same one. -/
structure Made (pr : Prog) (st : St) (j : Nat) (vars : Env) : Prop where
  names : ∀ p ∈ vars, p.1 ∈ taken pr j ∧ Slot pr st p.2
  apart : ∀ p ∈ vars, ∀ q ∈ vars, p.2 = q.2 → p.1 = q.1
/-- All closures in it come from there. -/
def Good (pr : Prog) (st : St) (v : Val) : Prop := ∀ c ∈ codesOf v, Made pr st c.1 c.2
/-- Each object of `st` is there in `s`, and is a node there if it was one. -/
def Arenas (st s : St) : Prop := ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, s.objs[o]? = some b' ∧ b'.arena = b.arena
/-- All closures in memory do. -/
structure Known (pr : Prog) (st : St) : Prop where
  globs : pr.globs.length ≤ st.objs.length
  good : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → Good pr st b.val

/-- All that was there before number `B` and is no node is there still; nothing is taken out of the list, and a node stays one; and it is known where
closures come from. -/
structure Stays (pr : Prog) (B : Nat) (st s : St) : Prop where
  more : st.objs.length ≤ s.objs.length
  live : ∀ (o : Nat) (b : Obj), o < B → st.objs[o]? = some b → b.live = true → b.arena = none → ∃ b' : Obj, s.objs[o]? = some b' ∧ b'.live = true ∧ b'.arena = none
  arena : Arenas st s
  known : Known pr s

theorem Slot.mono (h : Slot pr st o) (k : Arenas st s) : Slot pr s o :=
  have ⟨h1, b, h2, h3⟩ := h; have ⟨b', k1, k2⟩ := k o b h2; ⟨h1, b', k1, k2.trans h3⟩
theorem Made.mono (h : Made pr st j vars) (k : Arenas st s) : Made pr s j vars :=
  ⟨fun p hp => ⟨(h.names p hp).1, (h.names p hp).2.mono k⟩, h.apart⟩
theorem Good.mono {v : Val} (h : Good pr st v) (k : Arenas st s) : Good pr s v :=
  fun c hc => (h c hc).mono k
theorem Good.stays {v : Val} (h : Good pr st v) (k : Stays pr B st s) : Good pr s v := h.mono k.arena
theorem good_none {v : Val} (h : codesOf v = []) : Good pr st v := fun c hc => by rw [h] at hc; cases hc
theorem made_none : Made pr st j [] := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
/-- What is written in the program holds functions at most, and no closure with variables. -/
def noVars (v : Val) : Bool := (codesOf v).all (·.2.isEmpty)
theorem good_noVars {v : Val} (h : noVars v = true) : Good pr st v := fun c hc => by
  have := List.all_eq_true.mp h c hc
  rw [List.isEmpty_iff.mp this]; exact made_none
theorem Good.get {v u : Val} (h : Good pr st v) (hs : v.get w = .ok u) : Good pr st u := fun c hc => h c (coll_codes.get hs hc)
theorem Good.set {v x u : Val} (h : Good pr st v) (hx : Good pr st x) (hs : v.set w x = .ok u) : Good pr st u :=
  fun c hc => (coll_codes.set hs hc).elim (h c) (hx c)
theorem good_list {l : List Val} {v : Val} (h : codesOf v = codesL l) (hl : ∀ u ∈ l, Good pr st u) : Good pr st v := fun c hc => by
  rw [h] at hc; obtain ⟨u, hu, k⟩ := codesL_mem.mp hc; exact hl u hu c k
theorem good_of {l : List Val} {v : Val} (h : codesOf v = codesL l) (hv : Good pr st v) : ∀ u ∈ l, Good pr st u := fun u hu c hc => hv c (by
  rw [h]; exact codesL_mem.mpr ⟨u, hu, hc⟩)
mutual
theorem codes_owned (v u : Val) (hu : u ∈ v.owned) : ∀ c ∈ codesOf u, c ∈ codesOf v := by
  intro c hc
  cases v with
  | own k l => simp only [Val.owned, List.mem_singleton] at hu; subst hu; exact hc
  | mark k a s => simp only [Val.owned, List.mem_singleton] at hu; subst hu; exact hc
  | tup l => simp only [Val.owned] at hu; simp only [codesOf]; exact codesL_owned l u hu c hc
  | alt t l => simp only [Val.owned] at hu; simp only [codesOf]; exact codesL_owned l u hu c hc
  | list l n => simp only [Val.owned] at hu; simp only [codesOf]; exact codesL_owned l u hu c hc
  | _ => simp [Val.owned] at hu
theorem codesL_owned (l : List Val) (u : Val) (hu : u ∈ ownedL l) : ∀ c ∈ codesOf u, c ∈ codesL l := by
  intro c hc
  cases l with
  | nil => simp [ownedL] at hu
  | cons v r =>
    simp only [ownedL, List.mem_append] at hu
    simp only [codesL, List.mem_append]
    exact hu.imp (fun h => codes_owned v u h c hc) fun h => codesL_owned r u h c hc
end
theorem Good.owned {v : Val} (h : Good pr st v) : ∀ u ∈ v.owned, Good pr st u := fun u hu c hc => h c (codes_owned v u hu c hc)
theorem Known.read (h : Known pr st) : Ends (st.read a) (Good pr st) := fun v hr => have ⟨b, h1, _, h2⟩ := read_get hr; (h.good _ b h1).get h2
theorem Known.var (h : Known pr st) : Ends (st.var ρ x) (Good pr st) := by
  unfold St.var; exact Ends.bind (fun _ => True) .any fun _ _ => h.read

theorem Stays.refl (h : Known pr st) : Stays pr B st st := ⟨Nat.le_refl _, fun _ b _ h1 h2 h3 => ⟨b, h1, h2, h3⟩, fun _ b h => ⟨b, h, rfl⟩, h⟩
theorem Stays.trans (h : Stays pr B s1 s2) (k : Stays pr B s2 s3) : Stays pr B s1 s3 :=
  ⟨Nat.le_trans h.more k.more, fun o b h0 h1 h2 h3 => have ⟨b', i1, i2, i3⟩ := h.live o b h0 h1 h2 h3; k.live o b' h0 i1 i2 i3,
    fun o b h1 => have ⟨b', i1, i2⟩ := h.arena o b h1; have ⟨b'', j1, j2⟩ := k.arena o b' i1; ⟨b'', j1, j2.trans i2⟩, k.known⟩
theorem Stays.of_objs (hk : Known pr st) (h : s.objs = st.objs) : Stays pr B st s := by
  have ar : Arenas st s := fun o b e => ⟨b, by rw [h]; exact e, rfl⟩
  exact ⟨by rw [h]; exact Nat.le_refl _, fun _ b _ h1 h2 h3 => ⟨b, by rw [h]; exact h1, h2, h3⟩, ar,
    ⟨by rw [h]; exact hk.globs, fun o b e => (hk.good o b (by rw [← h]; exact e)).mono ar⟩⟩
theorem Stays.same (hk : Known pr st) (h : Same st s) : Stays pr B st s := .of_objs hk h.objs
/-- One more object. -/
theorem Stays.add {b : Obj} (hk : Known pr st) (h : s.objs = st.objs ++ [b]) (hb : Good pr st b.val) : Stays pr B st s := by
  have old : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → s.objs[o]? = some b := fun o b e => by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  have ar : Arenas st s := fun o b e => ⟨b, old o b e, rfl⟩
  refine ⟨by rw [h]; simp, fun o b _ h1 h2 h3 => ⟨b, old o b h1, h2, h3⟩, ar, ⟨by rw [h]; simp; exact Nat.le_succ_of_le hk.globs, fun o c e => ?_⟩⟩
  rw [h] at e
  rcases Nat.lt_or_ge o st.objs.length with lt | ge
  · rw [List.getElem?_append_left lt] at e; exact (hk.good o c e).mono ar
  · rw [List.getElem?_append_right ge] at e
    have : c = b := by
      cases hn : o - st.objs.length with
      | zero => rw [hn] at e; simpa using e.symm
      | succ n => rw [hn] at e; simp at e
    subst this; exact hb.mono ar
/-- What is let go of: nodes, or what came later. -/
theorem Stays.kill {p : Nat → Obj → Bool} (hk : Known pr st) (h : ∀ i b, p i b = true → b.arena ≠ none ∨ B ≤ i) : Stays pr B st (st.kill p) := by
  have ar : Arenas st (st.kill p) := fun o b e =>
    ⟨if p o b then { b with live := false } else b, by simp [St.kill, List.getElem?_mapIdx, e], by split <;> rfl⟩
  refine ⟨by simp [St.kill], fun o b h0 h1 h2 h3 => ⟨b, ?_, h2, h3⟩, ar, ⟨by simp [St.kill]; exact hk.globs, fun o c e => ?_⟩⟩
  · have : p o b = false := by
      cases e : p o b with
      | false => rfl
      | true => rcases h o b e with h | h; exact absurd h3 h; omega
    simp [St.kill, List.getElem?_mapIdx, h1, this]
  · simp only [St.kill, List.getElem?_mapIdx, Option.map_eq_some_iff] at e
    obtain ⟨b, e1, e2⟩ := e
    have : c.val = b.val := by rw [← e2]; split <;> rfl
    rw [this]; exact (hk.good o b e1).mono ar
theorem stays_back (hk : Known pr st) : Stays pr B st (st.back a since) := Stays.kill hk fun i b h => .inl fun e => by simp [e] at h
theorem stays_write (hk : Known pr st) (hv : Good pr st v) : Ends (st.write a v) (Stays pr B st) := by
  intro s ok
  unfold St.write at ok
  obtain ⟨b0, hb, ok⟩ := Got.bind_ok ok
  obtain ⟨w, hw, ok⟩ := Got.bind_ok ok
  cases ok
  have hb : st.objs[a.o]? = some b0 := by
    unfold St.obj at hb; split at hb
    · rename_i h; split at hb <;> simp_all
    · simp at hb
  have len : a.o < st.objs.length := (List.getElem?_eq_some_iff.mp hb).1
  let l : List Obj := st.objs.set a.o { b0 with val := w, log := (a.way, st.now + 1) :: b0.log }
  -- Each of them, before the nodes go.
  have set_ : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, l[o]? = some b' ∧ b'.live = b.live ∧ b'.arena = b.arena ∧ Good pr st b'.val := by
    intro o b h1
    by_cases e : a.o = o
    · subst e; rw [hb] at h1; cases h1
      exact ⟨_, List.getElem?_set_self len, rfl, rfl, (hk.good _ _ hb).set hv hw⟩
    · exact ⟨b, by rw [show l[o]? = st.objs[o]? from List.getElem?_set_ne e]; exact h1, rfl, rfl, hk.good _ _ h1⟩
  have each : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, (if a.way.isEmpty then l.map fun b => if b.arena.any (· / 256 == a.o) then { b with live := false } else b else l)[o]? = some b' ∧
      b'.arena = b.arena ∧ (b.live = true → b.arena = none → b'.live = true) ∧ Good pr st b'.val := by
    intro o b h1
    obtain ⟨b', i1, i2, i3, i4⟩ := set_ o b h1
    split
    · refine ⟨if b'.arena.any (· / 256 == a.o) then { b' with live := false } else b', by rw [List.getElem?_map, i1]; rfl, by split <;> exact i3, fun h2 h3 => ?_, by split <;> exact i4⟩
      rw [i3, h3]; simp [i2, h2]
    · exact ⟨b', i1, i3, fun h2 _ => i2.trans h2, i4⟩
  have len' : (if a.way.isEmpty then l.map fun b => if b.arena.any (· / 256 == a.o) then { b with live := false } else b else l).length = st.objs.length := by
    split <;> simp [l]
  have ar : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, (if a.way.isEmpty then l.map fun b => if b.arena.any (· / 256 == a.o) then { b with live := false } else b else l)[o]? = some b' ∧ b'.arena = b.arena :=
    fun o b h => have ⟨b', i1, i2, _⟩ := each o b h; ⟨b', i1, i2⟩
  refine ⟨Nat.le_of_eq len'.symm, fun o b _ h1 h2 h3 => ?_, ar, ⟨Nat.le_trans hk.globs (Nat.le_of_eq len'.symm), fun o c e => ?_⟩⟩
  · obtain ⟨b', i1, i2, i3, _⟩ := each o b h1; exact ⟨b', i1, i3 h2 h3, i2.trans h3⟩
  · have lt : o < st.objs.length := by rw [← len']; exact (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨b', i1, _, _, i4⟩ := each o _ (List.getElem?_eq_getElem lt)
    have : b' = c := Option.some.inj (i1.symm.trans e)
    subst this; exact i4.mono ar
theorem stays_writeAnew (hk : Known pr st) (hv : Good pr st v) : Ends (st.writeAnew b a v) (Stays pr B st) :=
  Ends.bind _ (stays_write hk hv) fun s h => by
    refine Ends.pure ?_
    split
    · refine h.trans (Stays.kill h.known fun _ b h => .inl fun none => ?_)
      replace h : b.arena.any (· / 256 == a.o) = true := h
      rw [none] at h; cases h
    · exact h

/-! ## The variables of a function -/
/-- The variables that function `k` has, when what was there before number `B` belongs to others: its own ones are younger, each name leads to a variable, no
two to the same one, and the others are those of a closure. -/
structure Vars (pr : Prog) (B : Nat) (st : St) (k : Nat) (ρ : Env) : Prop where
  young : ∀ x ∈ mineIn pr k, ∀ o, ρ.lookup x = some o → B ≤ o
  slot : ∀ x o, ρ.lookup x = some o → Slot pr st o
  apart : ∀ x y o, ρ.lookup x = some o → ρ.lookup y = some o → x = y
  names : ∀ x o, ρ.lookup x = some o → x ∈ mineIn pr k ∨ x ∈ taken pr k
theorem Vars.stays (h : Vars pr B st k ρ) (g : Stays pr B st s) : Vars pr B s k ρ := ⟨h.young, fun x o e => (h.slot x o e).mono g.arena, h.apart, h.names⟩
/-- **The check**: what ends in a function began there, or stands for nothing. -/
def endsOwn (pr : Prog) : Bool := pr.funs.zipIdx.all fun (f, k) => f.evs.all fun e => match e.what with
  | .end_ l | .turn l | .fail l => l.all fun x => f.mine.contains x || !(taken pr k).contains x
  | _ => true
/-- **The other check**: no closure with variables is written in the program itself. -/
def plain (pr : Prog) : Bool := pr.globs.all noVars && pr.funs.all fun f => noVars f.zero && f.evs.all fun e => match e.what with | .begin_ _ v => noVars v | _ => true
/-- The assumption on code that is not in ku: it lets go of no variable of others, and gives back no closure but those that there were. -/
def OutsideStays (pr : Prog) : Prop := ∀ (k : Nat) (f : Fun) (g : List Val → St → Got (Val × St)), pr.funs[k]? = some f → f.does = some g →
  ∀ args st B, Known pr st → (∀ v ∈ args, Good pr st v) → Ends (g args st) fun (v, s) => Stays pr B st s ∧ Good pr s v

theorem stays_new (hk : Known pr st) (hv : Good pr st v) : Stays pr B st (new st ρ x v).1 := .add hk rfl hv
theorem vars_new (hk : Known pr st) (hv : Good pr st v) (h : Vars pr B st k ρ) (hB : B ≤ st.objs.length) (hx : x ∈ mineIn pr k) : Vars pr B (new st ρ x v).1 k (new st ρ x v).2 := by
  have g : Stays pr B st (new st ρ x v).1 := stays_new (ρ := ρ) (x := x) hk hv
  have look : ∀ y o, (new st ρ x v).2.lookup y = some o → y = x ∧ o = st.objs.length ∨ ρ.lookup y = some o := by
    intro y o ho
    have ho : List.lookup y ((x, st.objs.length) :: ρ) = some o := ho
    rw [List.lookup_cons] at ho
    split at ho
    · rename_i e; cases ho; exact .inl ⟨by simpa using e, rfl⟩
    · exact .inr ho
  have lt : ∀ y o, ρ.lookup y = some o → o < st.objs.length := fun y o e => have ⟨_, b, h1, _⟩ := h.slot y o e; (List.getElem?_eq_some_iff.mp h1).1
  refine ⟨fun y hy o ho => ?_, fun y o ho => ?_, fun y z o h1 h2 => ?_, fun y o ho => ?_⟩
  · rcases look y o ho with ⟨_, rfl⟩ | h1
    · exact hB
    · exact h.young y hy o h1
  · rcases look y o ho with ⟨_, rfl⟩ | h1
    · exact ⟨hk.globs, { val := v }, by simp [new], rfl⟩
    · exact (h.slot y o h1).mono g.arena
  · rcases look y o h1 with ⟨e1, e2⟩ | h1 <;> rcases look z o h2 with ⟨e3, e4⟩ | h2
    · exact e1.trans e3.symm
    · have := lt z o h2; omega
    · have := lt y o h1; omega
    · exact h.apart y z o h1 h2
  · rcases look y o ho with ⟨rfl, _⟩ | h1
    · exact .inl hx
    · exact h.names y o h1
theorem ends_set (hk : Known pr st) (hv : Good pr st v) (h : Vars pr B st k ρ) (hB : B ≤ st.objs.length) (hx : x ∈ mineIn pr k) :
    Ends (Base.set st ρ x v) fun (s, ρ') => Stays pr B st s ∧ Vars pr B s k ρ' := by
  unfold Base.set
  split
  · refine Ends.bind (fun _ => True) .any fun u _ => ?_
    have g1 : Stays pr B st (st.loses u) := .same hk same_loses
    exact Ends.bind _ (stays_write g1.known (hv.stays g1)) fun s hs => .pure ⟨g1.trans hs, h.stays (g1.trans hs)⟩
  · exact .pure ⟨stays_new (ρ := ρ) (x := x) hk hv, vars_new hk hv h hB hx⟩
theorem ends_hand (hk : Known pr st) : Ends (st.hand ρ x own) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold St.hand
  refine Ends.bind _ hk.var fun v hv => .ite (fun _ => .bad) fun _ => .ite (fun _ => .pure ⟨.refl hk, hv⟩) fun _ => ?_
  exact Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ (stays_write hk (good_none rfl)) fun s hs => .pure ⟨hs, hv.stays hs⟩
theorem ends_loses {l : List Val} : Same st (l.foldl St.loses st) := by
  induction l generalizing st with
  | nil => exact .rfl_
  | cons v l ih => exact same_loses.trans ih
theorem ends_spend (hk : Known pr st) : Ends (st.spend a) (Stays pr B st) := by
  unfold St.spend
  refine Ends.bind (fun _ => True) .any fun _ _ => ?_
  have g : ∀ l, Stays pr B st (List.foldl St.loses st l) := fun l => .same hk ends_loses
  exact (stays_write (g _).known (good_none rfl)).mono fun s h => (g _).trans h
theorem ends_place (hk : Known pr st) : Ends (st.place ρ p more) fun (_, s) => Stays pr B st s := fun (_, _) e => .same hk (place_same e)
theorem ends_find (hk : Known pr st) : Ends (st.find ρ known p) fun (_, s) => Stays pr B st s := fun (_, _) e => .same hk (find_same e)
theorem ends_eval {e : NumE} (hk : Known pr st) : Ends (e.eval st ρ) fun (_, s) => Stays pr B st s := fun (_, _) h => .same hk (eval_same h)
theorem ends_num (hk : Known pr st) : Ends (st.num v) fun (_, s) => Stays pr B st s := fun (_, _) h => .same hk (num_same h)
theorem ends_make {p : Part} (hk : Known pr st) : Ends (p.make st ρ known) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold Part.make
  split
  · refine Ends.bind _ (ends_find (B := B) hk) fun (a, s) h => Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ (ends_num (B := B) h.known) fun (n, s') h' => .pure ⟨(h.trans h').trans (.same h'.known same_saw), good_none rfl⟩
  · exact Ends.bind _ (ends_eval hk) fun (n, s) h => .pure ⟨h, good_none rfl⟩
  · refine Ends.bind _ (ends_find (B := B) hk) fun (a, s) h => Ends.bind _ h.known.read fun v hv => ?_
    dsimp only
    split
    · exact .bad
    · refine .ite (fun _ => Ends.bind _ (stays_write h.known (good_none rfl)) fun s' h' => .pure ⟨h.trans h', hv.stays h'⟩) fun _ => .ite (fun _ => ?_) fun _ => .bad
      have g : Stays pr B s (s.saw a) := .same h.known same_saw
      exact .pure ⟨h.trans g, hv.stays g⟩
  · refine Ends.bind _ (ends_find (B := B) hk) fun (a, s) h => Ends.bind (fun _ => True) .any fun v _ => ?_
    have c1 : Stays pr B st s.coin.2 := h.trans (.same h.known same_coin)
    have c2 : Stays pr B st s.coin.2.coin.2 := c1.trans (.same c1.known same_coin)
    dsimp only
    split
    · exact Ends.bind (fun _ => True) .any fun _ _ => .ite (fun _ => .stop) fun _ => .pure ⟨c1, good_none rfl⟩
    · refine Ends.bind (fun _ => True) .any fun r _ => ?_
      split
      · exact .ite (fun _ => .pure ⟨c1, good_none rfl⟩) fun _ => .pure ⟨c1, good_none rfl⟩
      · exact .pure ⟨c1, good_none rfl⟩
    · refine Ends.bind (fun _ => True) .any fun r _ => .pure ⟨c2, ?_⟩
      split <;> exact good_none rfl
    · exact .pure ⟨h, good_none rfl⟩
    · exact Ends.bind (fun _ => True) .any fun r _ => .pure ⟨h, good_none rfl⟩
    · exact Ends.bind (fun _ => True) .any fun r _ => .pure ⟨c2, good_none rfl⟩
  · refine .pure ⟨.add hk rfl (good_none ?_), good_none rfl⟩
    simp only [codesOf]
    exact List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
      obtain ⟨u, hu, k⟩ := codesL_mem.mp hc; rw [(List.mem_replicate.mp hu).2] at k; cases k
  · exact .pure ⟨.add hk rfl (good_none rfl), good_none rfl⟩
  · exact .pure ⟨.refl hk, good_noVars rfl⟩
theorem ends_makes : ∀ {l : List Part} {st}, Known pr st → Ends (makes st ρ l) fun (vs, s) => Stays pr B st s ∧ ∀ v ∈ vs, Good pr s v
  | [], _, hk => .pure ⟨.refl hk, fun _ h => by cases h⟩
  | _ :: _, _, hk => by
    unfold makes
    exact Ends.bind _ (ends_make hk) fun (v, s) h => Ends.bind _ (ends_makes h.1.known) fun (l, s') h' => .pure ⟨h.1.trans h'.1, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h.2.stays h'.1
      · exact h'.2 u hu⟩
theorem ends_args : ∀ {args : List Nat} {st : St} {l : List Val} {own : Nat → Bool}, Known pr st → (∀ v ∈ l, Good pr st v) →
    Ends (args.foldlM (fun (l, st) x => do let (v, st) ← st.hand ρ x (own x); Got.ok (l ++ [v], st)) (l, st)) fun (vs, s) => Stays pr B st s ∧ ∀ v ∈ vs, Good pr s v
  | [], _, _, _, hk, hl => .pure ⟨.refl hk, hl⟩
  | x :: r, st, l, own, hk, hl => by
    rw [List.foldlM_cons]
    refine Ends.bind (fun (vs, s) => Stays pr B st s ∧ ∀ v ∈ vs, Good pr s v) (Ends.bind _ (ends_hand (B := B) hk) fun (v, s) h => .pure ⟨h.1, fun u hu => ?_⟩) fun (l', s) h => ?_
    · rcases List.mem_append.mp hu with hu | hu
      · exact (hl u hu).stays h.1
      · rw [List.mem_singleton.mp hu]; exact h.2
    · exact (ends_args (own := own) h.1.known h.2).mono fun (_, s') h' => ⟨h.1.trans h'.1, h'.2⟩
theorem ends_names : ∀ {names : List (Nat × Part)} {st : St} {ρ : Env}, Known pr st → Vars pr B st k ρ → B ≤ st.objs.length → (∀ q ∈ names, q.1 ∈ mineIn pr k) →
    Ends (names.foldlM (fun (st, ρ) (x, q) => do let (v, st) ← q.make st ρ known; Base.set st ρ x v) (st, ρ)) fun (s, ρ') => Stays pr B st s ∧ Vars pr B s k ρ'
  | [], _, _, hk, h, _, _ => .pure ⟨.refl hk, h⟩
  | (x, q) :: r, st, ρ, hk, h, hB, hm => by
    rw [List.foldlM_cons]
    refine Ends.bind (fun (s, ρ') => Stays pr B st s ∧ Vars pr B s k ρ') (Ends.bind _ (ends_make (B := B) hk) fun (v, s) h1 => ?_) fun (s, ρ') h1 => ?_
    · exact (ends_set h1.1.known h1.2 (h.stays h1.1) (Nat.le_trans hB h1.1.more) (hm _ List.mem_cons_self)).mono fun (s', ρ') h2 => ⟨h1.1.trans h2.1, h2.2⟩
    · exact (ends_names h1.1.known h1.2 (Nat.le_trans hB h1.1.more) fun q hq => hm q (List.mem_cons_of_mem _ hq)).mono fun (s', ρ'') h2 => ⟨h1.1.trans h2.1, h2.2⟩
/-- Names end: only what is young. -/
theorem ends_ends {l : List Nat} (hk : Known pr st) (h : ∀ x ∈ l, ∀ o, ρ.lookup x = some o → B ≤ o) : Stays pr B st (ρ.ends st l) := by
  unfold Env.ends
  dsimp only
  have h0 : ∀ (os : List Nat) (st : St), Same st (os.foldl (fun st o => match st.objs[o]? with | some b => if b.live then st.loses b.val else st | none => st) st) := by
    intro os
    induction os with
    | nil => exact fun _ => .rfl_
    | cons o os ih =>
      intro st
      refine Same.trans ?_ (ih _)
      dsimp only
      split
      · split
        · exact same_loses
        · exact .rfl_
      · exact .rfl_
  have g := Stays.same (B := B) hk (h0 (l.filterMap fun x => ρ.lookup x) st)
  refine g.trans (.kill g.known fun i b e => .inr ?_)
  obtain ⟨x, hx, ho⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp e)
  exact h x hx i ho
/-- What an event makes of its parts. -/
theorem good_built {how : Make} {l : List Val} (hl : ∀ v ∈ l, Good pr st v) (h : Vars pr B st k ρ) (ht : ∀ j xs, how = .clo j xs → ∀ x ∈ xs, x ∈ taken pr j) :
    Ends (built st ρ how l) (Good pr st) := by
  unfold built
  split
  · exact .pure (hl _ (by simp))
  · exact .bad
  · exact .pure (good_list rfl hl)
  · refine .pure (good_list rfl fun u hu => ?_)
    rw [(List.mem_replicate.mp hu).2]
    split
    · exact good_none (codes_junk _)
    · exact good_none rfl
  · exact .pure (good_list rfl hl)
  · split
    · rename_i v
      refine .ite (fun _ => .pure ?_) fun _ => .bad
      exact good_of (l := [v]) rfl (hl _ (List.mem_singleton_self _)) v (by simp)
    · exact .pure (good_none rfl)
  · split
    · exact .pure (good_none rfl)
    · exact .pure (good_list rfl hl)
  · exact .bad
  · exact .bad
  · exact .pure (good_list rfl hl)
  · exact .pure (good_none rfl)
  · exact .pure (good_none rfl)
  · exact .pure (good_none rfl)
  · rename_i j xs
    refine .pure fun c hc => ?_
    simp only [codesOf, List.mem_singleton] at hc; subst hc
    have each : ∀ p ∈ xs.filterMap fun x => (ρ.lookup x).map (x, ·), p.1 ∈ xs ∧ ρ.lookup p.1 = some p.2 := by
      intro p hp
      obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hp
      obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨hx, h1⟩
    exact ⟨fun p hp => ⟨ht j xs rfl p.1 (each p hp).1, h.slot _ _ (each p hp).2⟩, fun p hp q hq e => h.apart _ _ _ (each p hp).2 (by rw [e]; exact (each q hq).2)⟩

/-! ## The whole machine -/
/-- What has to be so where `t` begins. -/
def Pre (pr : Prog) (B : Nat) (st : St) : Todo → Prop
  | .ev k _ ρ => Vars pr B st k ρ
  | .call j args vars => (∀ v ∈ args, Good pr st v) ∧ Made pr st j vars
  | .clean l => ∀ v ∈ l, Good pr st v
  | .vars _ _ => True
/-- It keeps what was there. -/
def StaysAll (pr : Prog) (rest : Rest) : Prop := ∀ B t st, Known pr st → B ≤ st.objs.length → Pre pr B st t → Ends (rest t st) fun (v, s) => Stays pr B st s ∧ Good pr s v

theorem params_vars {ps : List (Nat × Val)} : ∀ {st : St} {ρ : Env}, Known pr st → Vars pr B st k ρ → B ≤ st.objs.length → (∀ p ∈ ps, p.1 ∈ mineIn pr k ∧ Good pr st p.2) →
    Stays pr B st (ps.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1 ∧ Vars pr B (ps.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1 k (ps.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).2 := by
  induction ps with
  | nil => exact fun hk h _ _ => ⟨.refl hk, h⟩
  | cons p ps ih =>
    intro st ρ hk h hB hp
    have hp1 := hp p List.mem_cons_self
    have h1 : Stays pr B st (new st ρ p.1 p.2).1 := stays_new hk hp1.2
    have h2 := ih h1.known (vars_new (x := p.1) (v := p.2) hk hp1.2 h hB hp1.1) (Nat.le_trans hB h1.more) fun q hq => ⟨(hp q (List.mem_cons_of_mem _ hq)).1, (hp q (List.mem_cons_of_mem _ hq)).2.stays h1⟩
    exact ⟨h1.trans h2.1, h2.2⟩
theorem mem_of_lookup : ∀ {vars : Env}, vars.lookup x = some o → (x, o) ∈ vars
  | [], h => by cases h
  | q :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; have e : x = q.1 := by simpa using e
      subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)
theorem step_call {as_ : List Val} {vars : Env} (pl : plain pr = true) (ho : OutsideStays pr) (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length)
    (hp : Pre pr B st (.call k as_ vars)) : Ends (step pr rest n (.call k as_ vars) st) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold step
  split
  · exact .bad
  · rename_i f hf
    have hz : noVars f.zero = true := by
      have := (Bool.and_eq_true_iff.mp pl).2
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp this f (List.mem_of_getElem? hf))).1
    split
    · split
      · rename_i g hg; exact ho k f g hf hg _ st B hk hp.1
      · exact .pure ⟨.refl hk, good_noVars hz⟩
    · exact .pure ⟨.of_objs hk rfl, good_none rfl⟩
    · exact .pure ⟨stays_back hk, good_none rfl⟩
    · exact .pure ⟨.of_objs hk rfl, good_none rfl⟩
    · exact .bad
    · rename_i as_ _ _ _
      refine .ite (fun _ => .bad) fun hn => ?_
      have hm : mineIn pr k = f.mine := by simp [mineIn, hf]
      have hy : Vars pr B st k vars := by
        refine ⟨fun x hx o h => ?_, fun x o h => (hp.2.names _ (mem_of_lookup h)).2, fun x y o h1 h2 => hp.2.apart _ (mem_of_lookup h1) _ (mem_of_lookup h2) rfl,
          fun x o h => .inr (hp.2.names _ (mem_of_lookup h)).1⟩
        rw [hm] at hx
        exact absurd (List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨_, mem_of_lookup h, by simp⟩⟩) hn
      have hp := params_vars (ps := f.params.zip as_) hk hy hB fun p h => ⟨by rw [hm]; exact List.mem_append_left _ (List.of_mem_zip h).1, hp.1 _ (List.of_mem_zip h).2⟩
      dsimp only
      have h1 : ∀ s0 : St, s0.objs = ((f.params.zip as_).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)).1.objs →
          Ends (rest (.ev k 0 ((f.params.zip as_).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)).2) s0) fun p => Stays pr B st p.2 ∧ Good pr p.2 p.1 := fun s0 h0 =>
        have h1 : Stays pr B _ s0 := .of_objs hp.1.known h0
        have h2 : Stays pr B st s0 := hp.1.trans h1
        (hr B (.ev k 0 _) _ h2.known (Nat.le_trans hB h2.more) (hp.2.stays h1)).mono fun p h => ⟨h2.trans h.1, h.2⟩
      refine Ends.bind (fun p => Stays pr B st p.2 ∧ Good pr p.2 p.1) (h1 _ rfl) fun (v, s) h => .pure ?_
      have h3 : ∀ a, Stays pr B s { s with asked := a } := fun _ => .of_objs h.1.known rfl
      exact ⟨h.1.trans (h3 _), h.2.stays (h3 _)⟩
theorem step_clean {l : List Val} (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) (hl : ∀ v ∈ l, Good pr st v) :
    Ends (step pr rest n (.clean l) st) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  cases l with
  | nil => exact .pure ⟨.refl hk, good_none rfl⟩
  | cons v r =>
    have next : ∀ s, Stays pr B st s → Ends (rest (.clean r) s) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
      fun s h => (hr B (.clean r) s h.known (Nat.le_trans hB h.more) fun u hu => (hl u (List.mem_cons_of_mem _ hu)).stays h).mono fun (_, s') h' => ⟨h.trans h'.1, h'.2⟩
    unfold step
    dsimp only
    split
    · exact next _ (stays_back hk)
    · exact Ends.bind (fun p => Stays pr B st p.2) ((hr B (.call _ [_] []) st hk hB ⟨fun u hu => hl u (by rw [List.mem_singleton.mp hu]; exact List.mem_cons_self), made_none⟩).mono fun _ h => h.1) fun (_, s) h => next _ h
    · exact next _ (.refl hk)
theorem step_vars {l : List (Nat × Bool)} (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) :
    Ends (step pr rest n (.vars l ρ) st) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  match l with
  | [] => exact .pure ⟨.refl hk, good_none rfl⟩
  | (x, maybe) :: r =>
    have next : ∀ s, Stays pr B st s → Ends (rest (.vars r ρ) s) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
      fun s h => (hr B (.vars r ρ) s h.known (Nat.le_trans hB h.more) trivial).mono fun (_, s') h' => ⟨h.trans h'.1, h'.2⟩
    unfold step
    refine Ends.bind _ hk.var fun v hv => ?_
    dsimp only
    split
    · exact next _ (.refl hk)
    · exact .bad
    · refine Ends.bind (fun _ => True) .any fun _ _ => Ends.bind (Stays pr B st) (stays_write hk (good_none rfl)) fun s h => ?_
      exact Ends.bind (fun p => Stays pr B st p.2) ((hr B (.clean _) s h.known (Nat.le_trans hB h.more) fun u hu => (hv.owned u hu).stays h).mono fun (_, s') h' => h.trans h'.1) fun (_, s') h' => next _ h'
theorem go_ends (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) (hy : Vars pr B st k ρ) : Ends (goE rest k ρ e st i) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold goE; split
  · exact hr B _ st hk hB hy
  · exact .stop
theorem on_ends (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) (hy : Vars pr B st k ρ) : Ends (onE rest k e st ρ) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  have go : ∀ {s i}, Stays pr B st s → Ends (goE rest k ρ e s i) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
    fun h => (go_ends hr h.known (Nat.le_trans hB h.more) (hy.stays h)).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
  unfold onE; dsimp only
  split
  · refine .ite (fun _ => .ite (fun _ => go (.refl hk)) fun _ => ?_) fun _ => go (.refl hk)
    split
    · exact go (.same hk same_coin)
    · exact Ends.bind _ (ends_eval hk) fun (n, s) h => go h
  · refine Ends.bind _ (ends_find (B := B) hk) fun (a, s) h => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · exact go h
    · exact .bad
    · exact .bad
  · exact .ite (fun _ => .stop) fun _ => .ite (fun _ => go (.refl hk)) fun _ => go (.same hk same_coin)
theorem vars_ends (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) : Ends (rest (.vars l ρ) st) fun (_, s) => Stays pr B st s :=
  (hr B (.vars l ρ) st hk hB trivial).mono fun _ h => h.1
theorem done_ends (hr : StaysAll pr rest) (hk : Known pr st) (hB : B ≤ st.objs.length) (hy : Vars pr B st k ρ) : Ends (doneE rest k e st ρ) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold doneE
  exact Ends.bind _ (vars_ends hr hk hB) fun (_, s) h => (on_ends hr h.known (Nat.le_trans hB h.more) (hy.stays h)).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
theorem taken_of (hf : pr.funs[k]? = some f) (he : e ∈ f.evs) (hw : e.what = .def_ x (.clo j xs) ps) : ∀ y ∈ xs, y ∈ taken pr j := fun y hy =>
  List.mem_flatMap.mpr ⟨f, List.mem_of_getElem? hf, List.mem_flatMap.mpr ⟨e, he, by rw [hw]; simpa using hy⟩⟩
theorem mine_of (hf : pr.funs[k]? = some f) (he : e ∈ f.evs) (hx : x ∈ match e.what with | .begin_ x _ | .def_ x .. | .swap x .. | .call x .. => [x] | .open_ _ l _ => l.map (fun q : Nat × Part => q.1) | _ => []) :
    x ∈ mineIn pr k := by
  simp only [mineIn, hf, Option.elim, Fun.mine]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hx⟩)

/-- Each of the 23 events. -/
theorem ev_stays (hr : StaysAll pr rest) (hf : pr.funs[k]? = some f) (he : e ∈ f.evs) (own : endsOwn pr = true) (pl : plain pr = true) (hk : Known pr st) (hB : B ≤ st.objs.length)
    (hy : Vars pr B st k ρ) : Ends (evE pr rest n k e ρ st) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  have done : ∀ {s ρ}, Stays pr B st s → Vars pr B s k ρ → Ends (doneE rest k e s ρ) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
    fun h y => (done_ends hr h.known (Nat.le_trans hB h.more) y).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
  have same : ∀ {s}, Stays pr B st s → Ends (doneE rest k e s ρ) fun (v, s') => Stays pr B st s' ∧ Good pr s' v := fun h => done h (hy.stays h)
  have on : ∀ {s ρ}, Stays pr B st s → Vars pr B s k ρ → Ends (onE rest k e s ρ) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
    fun h y => (on_ends hr h.known (Nat.le_trans hB h.more) y).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
  have put : ∀ {s ρ x v}, Stays pr B st s → Good pr s v → Vars pr B s k ρ → x ∈ mineIn pr k → Ends (Base.set s ρ x v) fun (s', ρ') => Stays pr B st s' ∧ Vars pr B s' k ρ' :=
    fun h g y hx => (ends_set h.known g y (Nat.le_trans hB h.more) hx).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
  have wr : ∀ {s a v}, Stays pr B st s → Good pr s v → Ends (s.write a v) (Stays pr B st) := fun h g => (stays_write h.known g).mono fun _ h' => h.trans h'
  have wra : ∀ {s a v}, Stays pr B st s → Good pr s v → Ends (s.writeAnew e.anew a v) (Stays pr B st) := fun h g => (stays_writeAnew h.known g).mono fun _ h' => h.trans h'
  have out : ∀ l, (e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) → ∀ x ∈ l, ∀ o, ρ.lookup x = some o → B ≤ o := by
    intro l hl x hx o ho
    have h0 := List.all_eq_true.mp own (f, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hf))
    have h1 := List.all_eq_true.mp h0 e he
    have h2 : (l.all fun x => f.mine.contains x || !(taken pr k).contains x) = true := by rcases hl with h | h | h <;> simpa only [h] using h1
    have h3 := List.all_eq_true.mp h2 x hx
    rcases hy.names x o ho with h | h
    · exact hy.young x h o ho
    · refine hy.young x ?_ o ho
      have : (taken pr k).contains x = true := by simpa using h
      rw [this] at h3
      simpa [mineIn, hf] using h3
  have ends : ∀ l, (e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) → Ends ((rest (.vars e.gone ρ) st).bind fun (_, s) => onE rest k e (ρ.ends s l) ρ) fun (v, s') => Stays pr B st s' ∧ Good pr s' v :=
    fun l hl => Ends.bind _ (vars_ends hr hk hB) fun (_, s) h => have h' := h.trans (ends_ends h.known (out l hl)); on h' (hy.stays h')
  have r0 : Stays pr B st st := .refl hk
  unfold evE; dsimp only
  cases hw : e.what with
  | join => exact same r0
  | either => exact same r0
  | head => exact same r0
  | out => exact same r0
  | point => exact same r0
  | begin_ x v =>
    have hv : Good pr st v := good_noVars (by
      have h1 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pl).2 f (List.mem_of_getElem? hf))).2
      simpa only [hw] using List.all_eq_true.mp h1 e he)
    exact done (stays_new hk hv) (vars_new hk hv hy hB (mine_of hf he (by rw [hw]; simp)))
  | def_ x how l =>
    refine Ends.bind _ (ends_makes hk) fun (vs, s1) h1 => Ends.bind _ (good_built h1.2 (hy.stays h1.1) fun j xs e1 => taken_of hf he (by rw [hw, e1])) fun v hv =>
      Ends.bind _ (put h1.1 hv (hy.stays h1.1) (mine_of hf he (by rw [hw]; simp))) fun (s2, ρ2) h2 => done h2.1 h2.2
  | put p x =>
    refine Ends.bind _ (ends_hand (B := B) hk) fun (v, s1) h1 => Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ (vars_ends hr h1.1.known (Nat.le_trans hB h1.1.more)) fun (_, s2) h2 =>
      Ends.bind _ (ends_place (B := B) h2.known) fun (a, s3) h3 => ?_
    have h4 := h2.trans h3
    exact Ends.bind _ (wra ((h1.1.trans h4).trans (.same h4.known same_loses)) (h1.2.stays (h4.trans (.same h4.known same_loses)))) fun s4 h4 => on h4 (hy.stays h4)
  | fill p x =>
    exact Ends.bind _ (ends_hand hk) fun (v, s1) h1 => Ends.bind _ (ends_place h1.1.known) fun (a, s3) h3 => Ends.bind _ (wr (h1.1.trans h3) (h1.2.stays h3)) fun s4 h4 => same h4
  | swap old p x =>
    refine Ends.bind _ (ends_hand (B := B) hk) fun (v, s1) h1 => Ends.bind _ (ends_place (B := B) h1.1.known) fun (a, s3) h3 => Ends.bind _ h3.known.read fun was h0 => .ite (fun _ => .bad) fun _ =>
      Ends.bind (Stays pr B s3) (stays_writeAnew h3.known (h1.2.stays h3)) fun s5 h5 => ?_
    have h6 := (h1.1.trans h3).trans h5
    exact Ends.bind _ (put h6 (h0.stays h5) (hy.stays h6) (mine_of hf he (by rw [hw]; simp))) fun (s6, ρ6) h6 => done h6.1 h6.2
  | look p deep =>
    refine Ends.bind (fun p => Stays pr B st p.2) (ends_place hk) fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · exact Ends.bind (fun _ => True) .any fun _ _ => same (h1.trans (.same h1.known same_sees))
    · exact same (h1.trans (.same h1.known same_saw))
  | aim p => exact Ends.bind _ (ends_place hk) fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => same h1
  | tag p => exact Ends.bind _ (ends_place hk) fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => same (h1.trans (.of_objs h1.known rfl))
  | check a n le sure =>
    refine Ends.bind (fun p => Stays pr B st p.2) (ends_eval hk) fun (a, s1) h1 => Ends.bind (fun p => Stays pr B s1 p.2) (ends_eval h1.known) fun (n, s2) h2 => ?_
    exact .ite (fun _ => same (h1.trans h2)) fun _ => .ite (fun _ => .bad) fun _ => .stop
  | size x n =>
    refine Ends.bind (fun p => Stays pr B st p.2) (ends_eval hk) fun (n, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · refine .ite (fun _ => Ends.bind (fun _ => True) .any fun o _ => Ends.bind _ (wr h1 (good_none rfl)) fun s2 h2 => same h2) fun _ => .ite (fun _ => same h1) fun _ => .stop
    · exact .bad
    · exact .bad
  | change p n =>
    refine Ends.bind (fun p => Stays pr B st p.2) (ends_eval hk) fun (n, s1) h1 => Ends.bind (fun p => Stays pr B s1 p.2) (ends_place h1.known) fun (a, s2) h2 => Ends.bind _ h2.known.read fun v hv => ?_
    dsimp only; split
    · exact .ite (fun _ => Ends.bind _ (wr (h1.trans h2) (good_list rfl (good_of rfl hv))) fun s3 h3 => same h3) fun _ => .stop
    · exact .bad
    · exact .bad
  | open_ p names apart =>
    refine Ends.bind (fun p => Stays pr B st p.2) (ends_find hk) fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun _ _ => ?_
    refine Ends.bind _ (ends_names h1.known (hy.stays h1) (Nat.le_trans hB h1.more) fun q hq => mine_of hf he (by rw [hw]; exact List.mem_map_of_mem hq)) fun (s2, ρ2) h2 => ?_
    have h3 := h1.trans h2.1
    have go : ∀ s, Stays pr B s2 s → Ends (doneE rest k e s ρ2) fun (v, s') => Stays pr B st s' ∧ Good pr s' v := fun s g => done (h3.trans g) (h2.2.stays g)
    refine .ite (fun _ => Ends.bind _ (ends_spend h3.known) go) fun _ => .ite (fun _ => ?_) fun _ => go _ (.refl h3.known)
    refine Ends.bind (Stays pr B s2) ?_ go
    unfold apartE
    refine Ends.bind (fun _ => True) .any fun v _ => ?_
    split
    · rename_i l
      have g : Stays pr B s2 (List.foldl St.loses s2 l) := .same h3.known ends_loses
      exact (stays_write g.known (good_none rfl)).mono fun _ h => g.trans h
    · exact stays_write h3.known (good_none rfl)
    · exact .pure (.refl h3.known)
  | call r f args =>
    refine Ends.bind _ (ends_args hk fun _ h => by cases h) fun (l, s1) h1 => Ends.bind (fun p => Made pr s1 p.1 p.2) ?_ fun (j, vars) h0 =>
      Ends.bind _ (hr B (.call j l vars) s1 h1.1.known (Nat.le_trans hB h1.1.more) ⟨h1.2, h0⟩) fun (v, s2) h2 =>
        have h3 := h1.1.trans h2.1
        Ends.bind _ (put h3 h2.2 (hy.stays h3) (mine_of hf he (by rw [hw]; simp))) fun (s3, ρ3) h3 => done h3.1 h3.2
    unfold whoE
    split
    · exact .pure made_none
    · refine Ends.bind _ h1.1.known.var fun v hv => ?_
      split
      · exact .pure (hv _ (by simp [codesOf]))
      · exact .bad
      · exact .bad
  | drop x => exact Ends.bind _ (vars_ends hr hk hB) fun (_, s) h => same h
  | end_ l => exact ends l (.inl hw)
  | turn l => exact ends l (.inr (.inl hw))
  | fail l => exact ends l (.inr (.inr hw))
  | ret x =>
    have last : ∀ (v : Val) s1, Stays pr B st s1 → Good pr s1 v → Ends ((rest (.vars e.gone ρ) s1).bind fun p => Got.ok (v, ρ.ends p.2 (mineIn pr k))) fun (v, s) => Stays pr B st s ∧ Good pr s v := fun v s1 h1 g =>
      Ends.bind (fun p : Val × St => Stays pr B s1 p.2) (vars_ends hr h1.known (Nat.le_trans hB h1.more)) fun p h2 =>
        have h3 := h2.trans (ends_ends h2.known fun x h => hy.young x h); .pure ⟨h1.trans h3, g.stays h3⟩
    cases x with
    | none => exact last _ st r0 (good_none rfl)
    | some x => exact Ends.bind (fun p : Val × St => Stays pr B st p.2 ∧ Good pr p.2 p.1) (ends_hand hk) fun p h1 => last p.1 p.2 h1.1 h1.2

theorem step_stays (own : endsOwn pr = true) (pl : plain pr = true) (ho : OutsideStays pr) (hr : StaysAll pr rest) : StaysAll pr (step pr rest n) := by
  intro B t st hk hB hp
  cases t with
  | call k args vars => exact step_call (n := n) pl ho hr hk hB hp
  | clean l => exact step_clean hr hk hB hp
  | vars l ρ => exact step_vars hr hk hB
  | ev k i ρ =>
    cases hf : pr.funs[k]? with
    | none => unfold step; simp only [hf]; exact .bad
    | some f =>
      cases he : f.evs[i]? with
      | none => unfold step; simp only [hf, Option.bind_some, he]; exact .bad
      | some e => rw [step_ev hf he]; exact ev_stays hr hf (List.mem_of_getElem? he) own pl hk hB hp
/-- **A run lets go of no variable that was there before, unless it is one of its own; and each closure in memory comes from the program.** -/
theorem run_stays (own : endsOwn pr = true) (pl : plain pr = true) (ho : OutsideStays pr) : ∀ n, StaysAll pr (run pr n)
  | 0 => fun _ _ _ _ _ _ => .stop
  | n + 1 => step_stays own pl ho (run_stays own pl ho n)
/-- So it is when the program begins. -/
theorem known_first (pl : plain pr = true) (h : st.objs = pr.globs.map fun v => { val := v }) : Known pr st := by
  refine ⟨by rw [h]; simp, fun o b e => ?_⟩
  rw [h, List.getElem?_map] at e
  obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.mp e
  exact good_noVars (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pl).1 v (List.mem_of_getElem? e1))
#print axioms run_stays
#print axioms known_first
end Ku.G
