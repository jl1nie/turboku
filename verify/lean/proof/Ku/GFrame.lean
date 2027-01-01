import Ku.Runs
import Ku.Steps
/-! # G 1: a call leaves the variables of its caller there

Nothing of the judge is needed for this: it is so for the machine, whatever memory is like, if each list of names that end holds only
names that begin in the function itself (`endsOwn`, a check of the program), and if the code that is not in ku keeps it too
(`OutsideStays`). The reason: a closure cannot be called with a variable of another that has the name of one of its own (`step`), so the
own names of one that runs lead to objects that were made since it began; and an arena lets go of nodes only. -/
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

/-- All that was there before number `B` and is no node is there still; no object goes out of the list. -/
structure Stays (B : Nat) (st s : St) : Prop where
  more : st.objs.length ≤ s.objs.length
  live : ∀ o b, o < B → st.objs[o]? = some b → b.live = true → b.arena = none → ∃ b', s.objs[o]? = some b' ∧ b'.live = true ∧ b'.arena = none

theorem Stays.refl : Stays B st st := ⟨Nat.le_refl _, fun _ b _ h1 h2 h3 => ⟨b, h1, h2, h3⟩⟩
theorem Stays.trans (h : Stays B s1 s2) (k : Stays B s2 s3) : Stays B s1 s3 :=
  ⟨Nat.le_trans h.more k.more, fun o b h0 h1 h2 h3 => have ⟨b', i1, i2, i3⟩ := h.live o b h0 h1 h2 h3; k.live o b' h0 i1 i2 i3⟩
theorem Stays.of_objs (h : s.objs = st.objs) : Stays B st s := ⟨by rw [h]; exact Nat.le_refl _, fun _ b _ h1 h2 h3 => ⟨b, by rw [h]; exact h1, h2, h3⟩⟩
theorem Stays.same (h : Same st s) : Stays B st s := .of_objs h.objs
theorem Stays.add {l : List Obj} (h : s.objs = st.objs ++ l) : Stays B st s :=
  ⟨by rw [h]; simp, fun o b _ h1 h2 h3 => ⟨b, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2, h3⟩⟩
/-- What is let go of: nodes, or what came later. -/
theorem Stays.kill {p : Nat → Obj → Bool} (h : ∀ i b, p i b = true → b.arena ≠ none ∨ B ≤ i) : Stays B st (st.kill p) := by
  refine ⟨by simp [St.kill], fun o b h0 h1 h2 h3 => ⟨b, ?_, h2, h3⟩⟩
  have : p o b = false := by
    cases e : p o b with
    | false => rfl
    | true => rcases h o b e with h | h; exact absurd h3 h; omega
  simp [St.kill, List.getElem?_mapIdx, h1, this]
theorem stays_back : Stays B st (st.back a since) := Stays.kill fun i b h => .inl fun e => by simp [e] at h
theorem stays_write : Ends (st.write a v) (Stays B st) := by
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
  have set_ : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → b.live = true → b.arena = none →
      ∃ b' : Obj, (st.objs.set a.o { b0 with val := w, log := (a.way, st.now + 1) :: b0.log })[o]? = some b' ∧ b'.live = true ∧ b'.arena = none := by
    intro o b h1 h2 h3
    by_cases e : a.o = o
    · subst e; rw [hb] at h1; cases h1
      exact ⟨_, List.getElem?_set_self len, h2, h3⟩
    · exact ⟨b, by rw [List.getElem?_set_ne e]; exact h1, h2, h3⟩
  refine ⟨?_, fun o b _ h1 h2 h3 => ?_⟩
  · dsimp only; split <;> simp
  · obtain ⟨b', i1, i2, i3⟩ := set_ o b h1 h2 h3
    dsimp only
    split
    · refine ⟨b', ?_, i2, i3⟩
      rw [List.getElem?_map, i1]; simp [i3]
    · exact ⟨b', i1, i2, i3⟩

/-! ## The own names of a function -/
/-- The names that begin in function `k`. -/
def mineIn (pr : Prog) (k : Nat) : List Nat := (pr.funs[k]?).elim [] (·.mine)
/-- Each of them leads to what was made since number `B`. -/
def Young (pr : Prog) (B k : Nat) (ρ : Env) : Prop := ∀ x ∈ mineIn pr k, ∀ o, ρ.lookup x = some o → B ≤ o
/-- **The check**: what ends in a function began there. -/
def endsOwn (pr : Prog) : Bool := pr.funs.all fun f => f.evs.all fun e => match e.what with | .end_ l | .turn l | .fail l => l.all f.mine.contains | _ => true
/-- The assumption on code that is not in ku: it lets go of no variable of others. -/
def OutsideStays (pr : Prog) : Prop := ∀ (k : Nat) (f : Fun) (g : List Val → St → Got (Val × St)), pr.funs[k]? = some f → f.does = some g → ∀ args st B, Ends (g args st) fun (_, s) => Stays B st s

theorem stays_new : Stays B st (new st ρ x v).1 := .add rfl
theorem young_new (h : Young pr B k ρ) (hB : B ≤ st.objs.length) : Young pr B k (new st ρ x v).2 := by
  intro y hy o ho
  have ho : List.lookup y ((x, st.objs.length) :: ρ) = some o := ho
  rw [List.lookup_cons] at ho
  split at ho
  · cases ho; exact hB
  · exact h y hy o ho
theorem ends_set (h : Young pr B k ρ) (hB : B ≤ st.objs.length) : Ends (Base.set st ρ x v) fun (s, ρ') => Stays B st s ∧ Young pr B k ρ' := by
  unfold Base.set
  split
  · refine Ends.bind (fun _ => True) .any fun _ _ => Ends.bind (Stays B _) stays_write fun s hs => .pure ⟨(Stays.same same_loses).trans hs, h⟩
  · exact .pure ⟨stays_new (ρ := ρ) (x := x) (v := v), young_new (x := x) (v := v) h hB⟩
theorem ends_hand : Ends (st.hand ρ x own) fun (_, s) => Stays B st s := by
  unfold St.hand
  refine Ends.bind (fun _ => True) .any fun v _ => .ite (fun _ => .bad) fun _ => .ite (fun _ => .pure .refl) fun _ => ?_
  exact Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ stays_write fun s hs => .pure hs
theorem ends_loses {l : List Val} : Same st (l.foldl St.loses st) := by
  induction l generalizing st with
  | nil => exact .rfl_
  | cons v l ih => exact same_loses.trans ih
theorem ends_spend : Ends (st.spend a) (Stays B st) := by
  unfold St.spend
  exact Ends.bind (fun _ => True) .any fun _ _ => stays_write.mono fun s h => (Stays.same ends_loses).trans h
theorem ends_place : Ends (st.place ρ p more) fun (_, s) => Stays B st s := fun (_, _) e => .same (place_same e)
theorem ends_find : Ends (st.find ρ known p) fun (_, s) => Stays B st s := fun (_, _) e => .same (find_same e)
theorem ends_eval {e : NumE} : Ends (e.eval st ρ) fun (_, s) => Stays B st s := fun (_, _) h => .same (eval_same h)
theorem ends_num : Ends (st.num v) fun (_, s) => Stays B st s := fun (_, _) h => .same (num_same h)
theorem ends_make {p : Part} : Ends (p.make st ρ known) fun (_, s) => Stays B st s := by
  unfold Part.make
  split
  · refine Ends.bind _ (ends_find (B := B)) fun (a, s) h => Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ (ends_num (B := B)) fun (n, s') h' => .pure ((h.trans h').trans (.same same_saw))
  · exact Ends.bind _ ends_eval fun (n, s) h => .pure h
  · refine Ends.bind _ (ends_find (B := B)) fun (a, s) h => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only
    split
    · exact .bad
    · refine .ite (fun _ => Ends.bind _ stays_write fun s' h' => .pure (h.trans h')) fun _ => .ite (fun _ => .pure (h.trans (.same same_saw))) fun _ => .bad
  · refine Ends.bind _ (ends_find (B := B)) fun (a, s) h => Ends.bind (fun _ => True) .any fun v _ => ?_
    have c1 : Stays B _ s.coin.2 := h.trans (.same same_coin)
    have c2 : Stays B _ s.coin.2.coin.2 := c1.trans (.same same_coin)
    dsimp only
    split
    · exact Ends.bind (fun _ => True) .any fun _ _ => .ite (fun _ => .stop) fun _ => .pure c1
    · refine Ends.bind (fun _ => True) .any fun r _ => ?_
      split
      · exact .ite (fun _ => .pure c1) fun _ => .pure c1
      · exact .pure c1
    · exact Ends.bind (fun _ => True) .any fun r _ => .pure c2
    · exact .pure h
    · exact Ends.bind (fun _ => True) .any fun r _ => .pure h
    · exact Ends.bind (fun _ => True) .any fun r _ => .pure c2
  · exact .pure (.add rfl)
  · exact .pure (.add rfl)
  · exact .pure .refl
theorem ends_makes : ∀ {l : List Part} {st}, Ends (makes st ρ l) fun (_, s) => Stays B st s
  | [], _ => .pure .refl
  | _ :: _, _ => by
    unfold makes
    exact Ends.bind _ ends_make fun (v, s) h => Ends.bind _ ends_makes fun (l, s') h' => .pure (h.trans h')
theorem ends_args : ∀ {args : List Nat} {st : St} {l : List Val} {own : Nat → Bool}, Ends (args.foldlM (fun (l, st) x => do let (v, st) ← st.hand ρ x (own x); Got.ok (l ++ [v], st)) (l, st)) fun (_, s) => Stays B st s
  | [], _, _, _ => .pure .refl
  | x :: r, st, l, own => by
    rw [List.foldlM_cons]
    refine Ends.bind (fun (_, s) => Stays B st s) (Ends.bind _ ends_hand fun (v, s) h => .pure h) fun (l', s) h => (ends_args (own := own)).mono fun (_, s') h' => h.trans h'
theorem ends_names : ∀ {names : List (Nat × Part)} {st : St} {ρ : Env}, Young pr B k ρ → B ≤ st.objs.length →
    Ends (names.foldlM (fun (st, ρ) (x, q) => do let (v, st) ← q.make st ρ known; Base.set st ρ x v) (st, ρ)) fun (s, ρ') => Stays B st s ∧ Young pr B k ρ'
  | [], _, _, h, _ => .pure ⟨.refl, h⟩
  | (x, q) :: r, st, ρ, h, hB => by
    rw [List.foldlM_cons]
    refine Ends.bind (fun (s, ρ') => Stays B st s ∧ Young pr B k ρ') (Ends.bind _ (ends_make (B := B)) fun (v, s) h1 => ?_) fun (s, ρ') h1 => ?_
    · exact (ends_set h (Nat.le_trans hB h1.more)).mono fun (s', ρ') h2 => ⟨h1.trans h2.1, h2.2⟩
    · exact (ends_names h1.2 (Nat.le_trans hB h1.1.more)).mono fun (s', ρ'') h2 => ⟨h1.1.trans h2.1, h2.2⟩
/-- Names end: only what is young. -/
theorem ends_ends {l : List Nat} (h : Young pr B k ρ) (hl : ∀ x ∈ l, x ∈ mineIn pr k) : Stays B st (ρ.ends st l) := by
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
  refine (Stays.same (h0 _ st)).trans (.kill fun i b e => .inr ?_)
  obtain ⟨x, hx, ho⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp e)
  exact h x (hl x hx) i ho

/-! ## The whole machine -/
/-- What has to be so where `t` begins. -/
def Pre (pr : Prog) (B : Nat) : Todo → Prop | .ev k _ ρ => Young pr B k ρ | _ => True
/-- It keeps what was there. -/
def StaysAll (pr : Prog) (rest : Rest) : Prop := ∀ B t st, B ≤ st.objs.length → Pre pr B t → Ends (rest t st) fun (_, s) => Stays B st s

theorem params_young {ps : List (Nat × Val)} : ∀ {st : St} {ρ : Env}, Young pr B k ρ → B ≤ st.objs.length →
    Stays B st (ps.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1 ∧ Young pr B k (ps.foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).2 := by
  induction ps with
  | nil => exact fun h _ => ⟨.refl, h⟩
  | cons p ps ih =>
    intro st ρ h hB
    have h1 : Stays B st (new st ρ p.1 p.2).1 := stays_new
    have h2 := ih (young_new (x := p.1) (v := p.2) h hB) (Nat.le_trans hB h1.more)
    exact ⟨h1.trans h2.1, h2.2⟩

theorem step_call {as_ : List Val} {vars : Env} (ho : OutsideStays pr) (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) : Ends (step pr rest n (.call k as_ vars) st) fun (_, s) => Stays B st s := by
  unfold step
  split
  · exact .bad
  · rename_i f hf
    split
    · split
      · rename_i g hg; exact ho k f g hf hg _ st B
      · exact .pure .refl
    · exact .pure (.of_objs rfl)
    · exact .pure stays_back
    · exact .pure (.of_objs rfl)
    · exact .bad
    · rename_i as_ _ _ _
      refine .ite (fun _ => .bad) fun hn => ?_
      have hy : Young pr B k vars := by
        intro x hx o h
        have hx : x ∈ f.mine := by simpa [mineIn, hf] using hx
        exfalso
        apply hn
        rw [List.any_eq_true]
        refine ⟨x, hx, ?_⟩
        rw [List.any_eq_true]
        have : (x, o) ∈ vars := by
          clear hn hx
          induction vars with
          | nil => simp at h
          | cons q l ih =>
            rw [List.lookup_cons] at h
            split at h
            · rename_i e; cases h; have e : x = q.1 := by simpa using e
              subst e; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h)
        exact ⟨_, this, by simp⟩
      have hp := params_young (ps := f.params.zip as_) hy hB
      dsimp only
      have h1 : ∀ s0 : St, s0.objs = ((f.params.zip as_).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)).1.objs →
          Ends (rest (.ev k 0 ((f.params.zip as_).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, vars)).2) s0) fun p => Stays B st p.2 := fun s0 h0 =>
        have h2 : Stays B st s0 := hp.1.trans (.of_objs h0)
        (hr B (.ev k 0 _) _ (Nat.le_trans hB h2.more) hp.2).mono fun p (h : Stays B _ p.2) => h2.trans h
      exact Ends.bind (fun p => Stays B st p.2) (h1 _ rfl) fun (v, s) h => .pure (Stays.trans h (.of_objs rfl))
theorem step_clean {l : List Val} (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) : Ends (step pr rest n (.clean l) st) fun (_, s) => Stays B st s := by
  cases l with
  | nil => exact .pure .refl
  | cons v r =>
    have next : ∀ s, Stays B st s → Ends (rest (.clean r) s) fun (_, s') => Stays B st s' :=
      fun s h => (hr B (.clean r) s (Nat.le_trans hB h.more) trivial).mono fun (_, s') h' => h.trans h'
    unfold step
    dsimp only
    split
    · exact next _ stays_back
    · exact Ends.bind (fun p => Stays B st p.2) (hr B _ st hB trivial) fun (_, s) h => next _ h
    · exact next _ .refl
theorem step_vars {l : List (Nat × Bool)} (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) : Ends (step pr rest n (.vars l ρ) st) fun (_, s) => Stays B st s := by
  match l with
  | [] => exact .pure .refl
  | (x, maybe) :: r =>
    have next : ∀ s, Stays B st s → Ends (rest (.vars r ρ) s) fun (_, s') => Stays B st s' :=
      fun s h => (hr B (.vars r ρ) s (Nat.le_trans hB h.more) trivial).mono fun (_, s') h' => h.trans h'
    unfold step
    refine Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only
    split
    · exact next _ .refl
    · exact .bad
    · refine Ends.bind (fun _ => True) .any fun _ _ => Ends.bind (Stays B st) stays_write fun s h => ?_
      exact Ends.bind (fun p => Stays B st p.2) ((hr B (.clean v.owned) s (Nat.le_trans hB h.more) trivial).mono fun (_, s') h' => h.trans h') fun (_, s') h' => next _ h'
/-- Both kept so far. -/
theorem go_ends (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) (hy : Young pr B k ρ) : Ends (goE rest k ρ e st i) fun (_, s) => Stays B st s := by
  unfold goE; split
  · exact hr B _ st hB hy
  · exact .stop
theorem on_ends (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) (hy : Young pr B k ρ) : Ends (onE rest k e st ρ) fun (_, s) => Stays B st s := by
  have go : ∀ {s i}, Stays B st s → Ends (goE rest k ρ e s i) fun (_, s') => Stays B st s' := fun h => (go_ends hr (Nat.le_trans hB h.more) hy).mono fun _ h' => h.trans h'
  unfold onE; dsimp only
  split
  · refine .ite (fun _ => .ite (fun _ => go .refl) fun _ => ?_) fun _ => go .refl
    split
    · exact go (.same same_coin)
    · exact Ends.bind _ ends_eval fun (n, s) h => go h
  · refine Ends.bind _ (ends_find (B := B)) fun (a, s) h => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · exact go h
    · exact .bad
    · exact .bad
  · exact .ite (fun _ => .stop) fun _ => .ite (fun _ => go .refl) fun _ => go (.same same_coin)
theorem vars_ends (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) : Ends (rest (.vars l ρ) st) fun (_, s) => Stays B st s := hr B _ st hB trivial
theorem done_ends (hr : StaysAll pr rest) (hB : B ≤ st.objs.length) (hy : Young pr B k ρ) : Ends (doneE rest k e st ρ) fun (_, s) => Stays B st s := by
  unfold doneE
  exact Ends.bind _ (vars_ends hr hB) fun (_, s) h => (on_ends hr (Nat.le_trans hB h.more) hy).mono fun _ h' => h.trans h'

/-- Each of the 23 events. -/
theorem ev_stays (hr : StaysAll pr rest) (hf : pr.funs[k]? = some f) (he : e ∈ f.evs) (own : endsOwn pr = true) (hB : B ≤ st.objs.length) (hy : Young pr B k ρ) :
    Ends (evE pr rest n k e ρ st) fun (_, s) => Stays B st s := by
  have done : ∀ {s ρ}, Stays B st s → Young pr B k ρ → Ends (doneE rest k e s ρ) fun (_, s') => Stays B st s' :=
    fun h y => (done_ends hr (Nat.le_trans hB h.more) y).mono fun _ h' => h.trans h'
  have on : ∀ {s ρ}, Stays B st s → Young pr B k ρ → Ends (onE rest k e s ρ) fun (_, s') => Stays B st s' :=
    fun h y => (on_ends hr (Nat.le_trans hB h.more) y).mono fun _ h' => h.trans h'
  have put : ∀ {s ρ x v}, Stays B st s → Young pr B k ρ → Ends (Base.set s ρ x v) fun (s', ρ') => Stays B st s' ∧ Young pr B k ρ' :=
    fun h y => (ends_set y (Nat.le_trans hB h.more)).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
  have wr : ∀ {s a v}, Stays B st s → Ends (s.write a v) (Stays B st) := fun h => stays_write.mono fun _ h' => h.trans h'
  have wra : ∀ {s a v}, Stays B st s → Ends (s.writeAnew e.anew a v) (Stays B st) := fun {s a v} h => Ends.bind _ (wr h) fun s' h' => by
    refine Ends.pure ?_
    split
    · refine h'.trans (Stays.kill fun _ b h => .inl fun none => ?_)
      replace h : b.arena.any (· / 256 == a.o) = true := h
      rw [none] at h; cases h
    · exact h'
  have out : ∀ l, (e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) → ∀ x ∈ l, x ∈ mineIn pr k := by
    intro l hl x hx
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp own f (List.mem_of_getElem? hf)) e he
    have h2 : l.all f.mine.contains = true := by rcases hl with h | h | h <;> simpa only [h] using h1
    simpa [mineIn, hf] using List.all_eq_true.mp h2 x hx
  have ends : ∀ l, (e.what = .end_ l ∨ e.what = .turn l ∨ e.what = .fail l) → Ends ((rest (.vars e.gone ρ) st).bind fun (_, s) => onE rest k e (ρ.ends s l) ρ) fun (_, s') => Stays B st s' :=
    fun l hl => Ends.bind _ (vars_ends hr hB) fun (_, s) h => on (h.trans (ends_ends hy (out l hl))) hy
  unfold evE; dsimp only
  cases hw : e.what with
  | join => exact done .refl hy
  | either => exact done .refl hy
  | head => exact done .refl hy
  | out => exact done .refl hy
  | point => exact done .refl hy
  | begin_ x v => exact done stays_new (young_new hy hB)
  | def_ x how l =>
    refine Ends.bind _ ends_makes fun (vs, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => Ends.bind _ (put h1 hy) fun (s2, ρ2) h2 => done h2.1 h2.2
  | put p x =>
    refine Ends.bind _ ends_hand fun (v, s1) h1 => Ends.bind (fun _ => True) .any fun _ _ => Ends.bind _ (vars_ends hr (Nat.le_trans hB h1.more)) fun (_, s2) h2 =>
      Ends.bind _ ends_place fun (a, s3) h3 => Ends.bind _ (wra (((h1.trans h2).trans h3).trans (.same same_loses))) fun s4 h4 => on h4 hy
  | fill p x =>
    exact Ends.bind _ ends_hand fun (v, s1) h1 => Ends.bind _ ends_place fun (a, s3) h3 => Ends.bind _ (wr (h1.trans h3)) fun s4 h4 => done h4 hy
  | swap old p x =>
    refine Ends.bind _ ends_hand fun (v, s1) h1 => Ends.bind _ ends_place fun (a, s3) h3 => Ends.bind (fun _ => True) .any fun was _ => .ite (fun _ => .bad) fun _ =>
      Ends.bind _ (wra (h1.trans h3)) fun s5 h5 => Ends.bind _ (put h5 hy) fun (s6, ρ6) h6 => done h6.1 h6.2
  | look p deep =>
    refine Ends.bind (fun p => Stays B st p.2) ends_place fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · exact Ends.bind (fun _ => True) .any fun _ _ => done (h1.trans (.same same_sees)) hy
    · exact done (h1.trans (.same same_saw)) hy
  | aim p => exact Ends.bind _ ends_place fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => done h1 hy
  | tag p => exact Ends.bind _ ends_place fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => done (h1.trans (.of_objs rfl)) hy
  | check a n le sure =>
    refine Ends.bind (fun p => Stays B st p.2) ends_eval fun (a, s1) h1 => Ends.bind (fun p => Stays B s1 p.2) ends_eval fun (n, s2) h2 => ?_
    exact .ite (fun _ => done (h1.trans h2) hy) fun _ => .ite (fun _ => .bad) fun _ => .stop
  | size x n =>
    refine Ends.bind (fun p => Stays B st p.2) ends_eval fun (n, s1) h1 => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · refine .ite (fun _ => Ends.bind (fun _ => True) .any fun o _ => Ends.bind _ (wr h1) fun s2 h2 => done h2 hy) fun _ => .ite (fun _ => done h1 hy) fun _ => .stop
    · exact .bad
    · exact .bad
  | change p n =>
    refine Ends.bind (fun p => Stays B st p.2) ends_eval fun (n, s1) h1 => Ends.bind (fun p => Stays B s1 p.2) ends_place fun (a, s2) h2 => Ends.bind (fun _ => True) .any fun v _ => ?_
    dsimp only; split
    · exact .ite (fun _ => Ends.bind _ (wr (h1.trans h2)) fun s3 h3 => done h3 hy) fun _ => .stop
    · exact .bad
    · exact .bad
  | open_ p names apart =>
    refine Ends.bind (fun p => Stays B st p.2) ends_find fun (a, s1) h1 => Ends.bind (fun _ => True) .any fun _ _ => ?_
    refine Ends.bind _ (ends_names hy (Nat.le_trans hB h1.more)) fun (s2, ρ2) h2 => ?_
    have h3 := h1.trans h2.1
    refine .ite (fun _ => Ends.bind _ ends_spend fun s3 h4 => done (h3.trans h4) h2.2) fun _ => .ite (fun _ => ?_) fun _ => done h3 h2.2
    refine Ends.bind (Stays B st) ?_ fun s3 h4 => done h4 h2.2
    unfold apartE
    refine Ends.bind (fun _ => True) .any fun v _ => ?_
    split
    · exact wr (h3.trans (.same ends_loses))
    · exact wr h3
    · exact .pure h3
  | call r f args =>
    refine Ends.bind _ ends_args fun (l, s1) h1 => Ends.bind (fun _ => True) .any fun (j, vars) _ => Ends.bind _ (hr B (.call j l vars) s1 (Nat.le_trans hB h1.more) trivial) fun (v, s2) h2 =>
      Ends.bind _ (put (h1.trans h2) hy) fun (s3, ρ3) h3 => done h3.1 h3.2
  | drop x => exact Ends.bind _ (vars_ends hr hB) fun (_, s) h => done h hy
  | end_ l => exact ends l (.inl hw)
  | turn l => exact ends l (.inr (.inl hw))
  | fail l => exact ends l (.inr (.inr hw))
  | ret x =>
    have last : ∀ (v : Val) s1, Stays B st s1 → Ends ((rest (.vars e.gone ρ) s1).bind fun p => Got.ok (v, ρ.ends p.2 (mineIn pr k))) fun (_, s) => Stays B st s := fun v s1 h1 =>
      Ends.bind (fun p : Val × St => Stays B s1 p.2) (vars_ends hr (Nat.le_trans hB h1.more)) fun p h2 => .pure ((h1.trans h2).trans (ends_ends hy fun _ h => h))
    cases x with
    | none => exact last _ st .refl
    | some x => exact Ends.bind (fun p : Val × St => Stays B st p.2) ends_hand fun p h1 => last p.1 p.2 h1

theorem step_stays (own : endsOwn pr = true) (ho : OutsideStays pr) (hr : StaysAll pr rest) : StaysAll pr (step pr rest n) := by
  intro B t st hB hp
  cases t with
  | call k args vars => exact step_call (n := n) ho hr hB
  | clean l => exact step_clean hr hB
  | vars l ρ => exact step_vars hr hB
  | ev k i ρ =>
    cases hf : pr.funs[k]? with
    | none => unfold step; simp only [hf]; exact .bad
    | some f =>
      cases he : f.evs[i]? with
      | none => unfold step; simp only [hf, Option.bind_some, he]; exact .bad
      | some e => rw [step_ev hf he]; exact ev_stays hr hf (List.mem_of_getElem? he) own hB hp
/-- **A run lets go of no variable that was there before, unless it is one of its own.** -/
theorem run_stays (own : endsOwn pr = true) (ho : OutsideStays pr) : ∀ n, StaysAll pr (run pr n)
  | 0 => fun _ _ _ _ _ => .stop
  | n + 1 => step_stays own ho (run_stays own ho n)
#print axioms run_stays
#print axioms step_call
#print axioms step_vars
end Ku.G
