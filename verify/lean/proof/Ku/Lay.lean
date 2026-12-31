/-!
# The place of a part behind an integer that is still open

`(0, a[..])`: where the slice lies depends on how many bytes the 0 has, and that may be said only further
on. A function is read from its start. What is asked on the way for the place of a part has to be right
when all is known.

- `old`: an open integer counts as two bytes. That is wrong when it becomes a `u8` or a `u32` later.
- `read`: it counts as two bytes as well, but remembers that it was asked. When it gets another size after
  that, the function is read once more, and this integer has that size from where it begins. Which one it
  is says its number among those of the function.
-/
namespace Ku.Lay
set_option autoImplicit false

inductive Size | one | two | four
  deriving DecidableEq, Repr
/-- What happens to integers while a function is read. -/
inductive Ev
  /-- a number without a type begins; it is the next one -/
  | int
  /-- these two are of one type -/
  | same (i j : Nat)
  /-- it is of a type of this size -/
  | is (i : Nat) (w : Size)
  /-- the place of a part behind these is asked for -/
  | lay (l : List Nat)

structure State where
  n : Nat
  /-- of those of one type, the one that is asked -/
  root : Nat → Nat
  wid : Nat → Option Size
  laid : Nat → Bool
  /-- what was asked, and the sizes it was answered with -/
  out : List (List Nat × List Size)
def State.size (s : State) (i : Nat) : Size := (s.wid (s.root i)).getD .two
def start : State := { n := 0, root := id, wid := fun _ => none, laid := fun _ => false, out := [] }

inductive Got
  | on (s : State)
  /-- once more, with this known from the start -/
  | again (i : Nat) (w : Size)
  /-- two types that are not the same -/
  | no

/-- All of the types of `b` are those of `a` from now on. -/
def State.merge (s : State) (a b : Nat) (w : Option Size) : State :=
  { s with
    root := fun k => if s.root k = b then a else s.root k
    wid := fun k => if k = a then w else s.wid k
    laid := fun k => if k = a then s.laid a || s.laid b else s.laid k }
def State.set (s : State) (r : Nat) (w : Size) : State := { s with wid := fun k => if k = r then some w else s.wid k }

/-- `H`: what is known from the readings before. -/
def step (H : Nat → Option Size) (s : State) : Ev → Got
  | .int => .on { s with n := s.n + 1, root := fun k => if k = s.n then s.n else s.root k, wid := fun k => if k = s.n then H k else s.wid k, laid := fun k => if k = s.n then false else s.laid k }
  | .lay l => if l.all (· < s.n) then .on { s with laid := fun k => s.laid k || l.any (s.root · = k), out := (l, l.map s.size) :: s.out } else .no
  | .is i w => if i < s.n then
      match s.wid (s.root i) with
      | some w' => if w' = w then .on s else .no
      | none => if w ≠ .two ∧ s.laid (s.root i) = true then .again (s.root i) w else .on (s.set (s.root i) w)
    else .no
  | .same i j => if i < s.n ∧ j < s.n then
      let a := s.root i; let b := s.root j
      if a = b then .on s else
      match s.wid a, s.wid b with
      | some x, some y => if x = y then .on (s.merge a b (some x)) else .no
      | some x, none => if x ≠ .two ∧ s.laid b = true then .again b x else .on (s.merge a b (some x))
      | none, some y => if y ≠ .two ∧ s.laid a = true then .again a y else .on (s.merge a b (some y))
      | none, none => .on (s.merge a b none)
    else .no
def read (H : Nat → Option Size) : State → List Ev → Got
  | s, [] => .on s
  | s, e :: l => match step H s e with
    | .on s' => read H s' l
    | g => g
/-- `more`: how often it may be read once more. The ku version has room for 8. -/
def go (p : List Ev) : Nat → (Nat → Option Size) → Got
  | more, H => match read H start p, more with
    | .again i w, m + 1 => go p m (fun k => if k = i then some w else H k)
    | .again _ _, 0 => .no
    | g, _ => g

/-- Every place was answered with the sizes that its integers have in the end. -/
def Right (s : State) : Prop := ∀ q ∈ s.out, q.2 = q.1.map s.size

/-! ## It is right -/
structure Inv (s : State) : Prop where
  right : Right s
  laid : ∀ q ∈ s.out, ∀ i ∈ q.1, i < s.n ∧ s.laid (s.root i) = true
  root : ∀ i, i < s.n → s.root i < s.n ∧ s.root (s.root i) = s.root i

theorem inv_start : Inv start := ⟨by simp [Right, start], by simp [start], by simp [start]⟩

/-- When no size changes of what was asked, all stays right. -/
theorem right_of {s s' : State} (h : Inv s) (o : s'.out = s.out)
    (e : ∀ i, i < s.n → s.laid (s.root i) = true → s'.size i = s.size i) : Right s' := by
  intro q m; rw [o] at m
  rw [h.right q m]; apply List.map_congr_left
  intro i mi; exact (e i (h.laid q m i mi).1 (h.laid q m i mi).2).symm

theorem merge_inv {s : State} {a b : Nat} {w : Option Size} (h : Inv s) (la : a < s.n) (ra : s.root a = a) (n : a ≠ b)
    (ha : s.laid a = true → w.getD .two = (s.wid a).getD .two) (hb : s.laid b = true → w.getD .two = (s.wid b).getD .two) :
    Inv (s.merge a b w) := by
  refine ⟨right_of h rfl ?_, ?_, ?_⟩
  · intro i _ l
    simp only [State.size, State.merge]
    by_cases x : s.root i = b
    · simp only [x, ite_true]; rw [x] at l; exact hb l
    · simp only [x, ite_false]
      by_cases y : s.root i = a
      · simp only [y, ite_true]; rw [y] at l; exact ha l
      · simp [y]
  · intro q m i mi
    obtain ⟨x, y⟩ := h.laid q m i mi
    refine ⟨x, ?_⟩
    simp only [State.merge]
    by_cases z : s.root i = b
    · simp only [z, ite_true]; rw [z] at y; simp [y]
    · simp only [z, ite_false]
      by_cases z' : s.root i = a
      · simp only [z', ite_true]; rw [z'] at y; simp [y]
      · simp [z', y]
  · intro i li
    obtain ⟨x, y⟩ := h.root i li
    simp only [State.merge]
    by_cases z : s.root i = b
    · simp [z, la, ra, n]
    · simp [z, x, y]

theorem step_inv {H s e s'} (h : Inv s) (g : step H s e = .on s') : Inv s' := by
  cases e with
  | int =>
    simp only [step, Got.on.injEq] at g; subst g
    refine ⟨right_of h rfl ?_, ?_, ?_⟩
    · intro i li _
      have := (h.root i li).1
      simp [State.size, Nat.ne_of_lt li, Nat.ne_of_lt this]
    · intro q m i mi
      obtain ⟨x, y⟩ := h.laid q m i mi
      have := (h.root i x).1
      exact ⟨Nat.lt_succ_of_lt x, by simp [Nat.ne_of_lt x, Nat.ne_of_lt this, y]⟩
    · intro i li
      by_cases x : i = s.n
      · simp [x]
      · have li : i < s.n := by have : i < s.n + 1 := li; omega
        obtain ⟨y, z⟩ := h.root i li
        simp only [x, ite_false, Nat.ne_of_lt y, z]; exact ⟨Nat.lt_succ_of_lt y, trivial⟩
  | lay l =>
    simp only [step] at g; split at g
    · rename_i a
      simp only [Got.on.injEq] at g; subst g
      have a : ∀ i ∈ l, i < s.n := by simpa using a
      refine ⟨?_, ?_, h.root⟩
      · intro q m
        simp only [List.mem_cons] at m
        rcases m with rfl | m
        · rfl
        · exact h.right q m
      · intro q m i mi
        simp only [List.mem_cons] at m
        rcases m with rfl | m
        · refine ⟨a i mi, ?_⟩
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact .inr ⟨i, mi, rfl⟩
        · obtain ⟨x, y⟩ := h.laid q m i mi; exact ⟨x, by simp [y]⟩
    · cases g
  | is i w =>
    simp only [step] at g; split at g
    · split at g
      · split at g
        · cases g; exact h
        · cases g
      · rename_i e
        split at g
        · cases g
        · rename_i n
          simp only [Got.on.injEq] at g; subst g
          refine ⟨right_of h rfl ?_, h.laid, h.root⟩
          intro k _ lk
          simp only [State.size, State.set]
          by_cases x : s.root k = s.root i
          · rw [x] at lk
            have : w = .two := by
              by_cases y : w = .two
              · exact y
              · exact absurd ⟨y, lk⟩ n
            simp [x, e, this]
          · simp [x]
    · cases g
  | same i j =>
    simp only [step] at g; split at g
    · rename_i l
      have ri := h.root i l.1
      split at g
      · cases g; exact h
      · rename_i n
        split at g
        · rename_i x y ex ey
          split at g
          · rename_i xy
            cases g; exact merge_inv h ri.1 ri.2 n (by simp [ex]) (by simp [ey, xy])
          · cases g
        · rename_i x ex ey
          split at g
          · cases g
          · rename_i m
            cases g; refine merge_inv h ri.1 ri.2 n (by simp [ex]) fun lb => ?_
            have : x = .two := by
              by_cases y : x = .two
              · exact y
              · exact absurd ⟨y, lb⟩ m
            simp [ey, this]
        · rename_i y ex ey
          split at g
          · cases g
          · rename_i m
            cases g; refine merge_inv h ri.1 ri.2 n (fun la => ?_) (by simp [ey])
            have : y = .two := by
              by_cases z : y = .two
              · exact z
              · exact absurd ⟨z, la⟩ m
            simp [ex, this]
        · rename_i ex ey
          cases g; exact merge_inv h ri.1 ri.2 n (by simp [ex]) (by simp [ey])
    · cases g

theorem read_inv {H} : ∀ {l s s'}, Inv s → read H s l = .on s' → Inv s'
  | [], _, _, h, g => by simp only [read, Got.on.injEq] at g; exact g ▸ h
  | e :: l, s, s', h, g => by
    simp only [read] at g; split at g
    · rename_i t et; exact read_inv (step_inv h et) g
    · rename_i x; exact absurd g (by intro q; exact x _ q)

/-- What comes out has every part at the place where it is in the end. -/
theorem lay_right {p} : ∀ {more H s}, go p more H = .on s → Right s
  | more, H, s, g => by
    unfold go at g; split at g
    · exact lay_right g
    · cases g
    · exact (read_inv inv_start g).right

/-! ## It takes what is right, and comes to an end -/
/-- Sizes of all integers with which everything in the text is as it says. -/
def Fits (W : Nat → Size) (p : List Ev) : Prop :=
  ∀ e ∈ p, match e with
    | .same i j => W i = W j
    | .is i w => W i = w
    | _ => True
/-- Only integers that have begun are named. -/
def Named : Nat → List Ev → Prop
  | _, [] => True
  | n, .int :: l => Named (n + 1) l
  | n, .lay q :: l => (∀ i ∈ q, i < n) ∧ Named n l
  | n, .is i _ :: l => i < n ∧ Named n l
  | n, .same i j :: l => i < n ∧ j < n ∧ Named n l
def count : List Ev → Nat
  | [] => 0
  | .int :: l => count l + 1
  | _ :: l => count l

structure True_ (H : Nat → Option Size) (W : Nat → Size) (s : State) : Prop where
  root : ∀ i, i < s.n → W (s.root i) = W i ∧ s.root i < s.n ∧ s.root (s.root i) = s.root i
  wid : ∀ i w, i < s.n → s.wid i = some w → W i = w
  known : ∀ i, i < s.n → s.root i = i → s.wid i = none → H i = none

theorem merge_true {H W s a b} {w : Option Size} (t : True_ H W s) (la : a < s.n) (ra : s.root a = a) (n : a ≠ b) (e : W a = W b)
    (hw : ∀ x, w = some x → W a = x) (hk : w = none → H a = none) : True_ H W (s.merge a b w) := by
  refine ⟨fun i li => ?_, fun i x li h => ?_, fun i li r h => ?_⟩
  · obtain ⟨x, y, z⟩ := t.root i li
    simp only [State.merge]
    by_cases q : s.root i = b
    · simp only [q, ite_true, ra, n, ite_false]; exact ⟨by rw [e, ← q, x], la, trivial⟩
    · simp only [q, ite_false, z]; exact ⟨x, y, trivial⟩
  · simp only [State.merge] at h
    by_cases q : i = a
    · simp only [q, ite_true] at h; rw [q]; exact hw x h
    · simp only [q, ite_false] at h; exact t.wid i x li h
  · simp only [State.merge] at r h
    by_cases q : i = a
    · simp only [q, ite_true] at h; rw [q]; exact hk h
    · simp only [q, ite_false] at h
      by_cases z : s.root i = b
      · simp only [z, ite_true] at r; exact absurd r.symm q
      · simp only [z, ite_false] at r; exact t.known i li r h

/-- One reading: it gets to the end, or finds out one more size, which is the right one. -/
theorem read_takes {H W} (hH : ∀ i w, H i = some w → W i = w) : ∀ {l s}, True_ H W s → Fits W l → Named s.n l →
    (∃ s', read H s l = .on s' ∧ True_ H W s') ∨ ∃ i w, read H s l = .again i w ∧ W i = w ∧ H i = none ∧ i < s.n + count l
  | [], s, t, _, _ => .inl ⟨s, rfl, t⟩
  | e :: l, s, t, f, nm => by
    have fl : Fits W l := fun x m => f x (by simp [m])
    have fe := f e (by simp)
    have next : ∀ s', step H s e = .on s' → True_ H W s' → Named s'.n l → s'.n + count l = s.n + count (e :: l) →
        (∃ s', read H s (e :: l) = .on s' ∧ True_ H W s') ∨ ∃ i w, read H s (e :: l) = .again i w ∧ W i = w ∧ H i = none ∧ i < s.n + count (e :: l) := by
      intro s' g t' nm' c
      simp only [read, g]; rw [← c]; exact read_takes hH t' fl nm'
    have stop : ∀ i w, step H s e = .again i w → W i = w → H i = none → i < s.n →
        (∃ s', read H s (e :: l) = .on s' ∧ True_ H W s') ∨ ∃ i w, read H s (e :: l) = .again i w ∧ W i = w ∧ H i = none ∧ i < s.n + count (e :: l) := by
      intro i w g a b c
      exact .inr ⟨i, w, by simp [read, g], a, b, by omega⟩
    cases e with
    | int =>
      refine next _ rfl ⟨fun i li => ?_, fun i w li h => ?_, fun i li r h => ?_⟩ nm (by simp [count]; omega)
      · by_cases x : i = s.n
        · simp [x]
        · have li : i < s.n := by have : i < s.n + 1 := li; omega
          obtain ⟨a, b, c⟩ := t.root i li
          simp only [x, ite_false, Nat.ne_of_lt b, c]; exact ⟨a, Nat.lt_succ_of_lt b, trivial⟩
      · by_cases x : i = s.n
        · simp only [x, ite_true] at h; rw [x]; exact hH _ _ h
        · have li : i < s.n := by have : i < s.n + 1 := li; omega
          simp only [x, ite_false] at h; exact t.wid i w li h
      · by_cases x : i = s.n
        · simp only [x, ite_true] at h; rw [x]; exact h
        · have li : i < s.n := by have : i < s.n + 1 := li; omega
          simp only [x, ite_false] at h r; exact t.known i li r h
    | lay q =>
      have a : q.all (· < s.n) = true := by simpa using nm.1
      exact next { s with laid := fun k => s.laid k || q.any (s.root · = k), out := (q, q.map s.size) :: s.out } (by simp only [step, a, ite_true]) ⟨t.root, t.wid, t.known⟩ nm.2 (by simp [count])
    | is i w =>
      have li := nm.1
      obtain ⟨a, b, c⟩ := t.root i li
      have fe : W i = w := fe
      cases e : s.wid (s.root i) with
      | some w' =>
        have : w' = w := by rw [← t.wid _ _ b e, a, fe]
        exact next s (by simp [step, li, e, this]) t nm.2 (by simp [count])
      | none =>
        by_cases d : w ≠ .two ∧ s.laid (s.root i) = true
        · exact stop (s.root i) w (by simp only [step, li, ite_true, e]; rw [ite_eq_left d]) (by rw [a, fe]) (t.known _ b c e) b
        · refine next (s.set (s.root i) w) (by simp only [step, li, ite_true, e]; rw [ite_eq_right d]) ⟨t.root, fun k x lk h => ?_, fun k lk r h => ?_⟩ nm.2 (by simp [count, State.set])
          · simp only [State.set] at h
            by_cases y : k = s.root i
            · simp only [y, ite_true, Option.some.injEq] at h; rw [y, a, fe, h]
            · simp only [y, ite_false] at h; exact t.wid k x lk h
          · simp only [State.set] at h
            by_cases y : k = s.root i
            · simp [y] at h
            · simp only [y, ite_false] at h; exact t.known k lk r h
    | same i j =>
      have li := nm.1; have lj := nm.2.1
      obtain ⟨a, b, c⟩ := t.root i li
      obtain ⟨a', b', c'⟩ := t.root j lj
      have fe : W i = W j := fe
      have w : W (s.root i) = W (s.root j) := by rw [a, a', fe]
      by_cases n : s.root i = s.root j
      · exact next s (by simp [step, li, lj, n]) t nm.2.2 (by simp [count])
      · cases ei : s.wid (s.root i) with
        | some x =>
          have wx := t.wid _ _ b ei
          cases ej : s.wid (s.root j) with
          | some y =>
            have xy : x = y := by rw [← wx, w]; exact t.wid _ _ b' ej
            exact next _ (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej]; rw [ite_eq_left xy])
              (merge_true t b c n w (by rintro _ ⟨⟩; exact wx) (by simp)) nm.2.2 (by simp [count, State.merge])
          | none =>
            by_cases d : x ≠ .two ∧ s.laid (s.root j) = true
            · exact stop (s.root j) x (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej]; rw [ite_eq_left d]) (by rw [← w, wx]) (t.known _ b' c' ej) b'
            · exact next _ (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej]; rw [ite_eq_right d])
                (merge_true t b c n w (by rintro _ ⟨⟩; exact wx) (by simp)) nm.2.2 (by simp [count, State.merge])
        | none =>
          cases ej : s.wid (s.root j) with
          | some y =>
            have wy := t.wid _ _ b' ej
            by_cases d : y ≠ .two ∧ s.laid (s.root i) = true
            · exact stop (s.root i) y (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej]; rw [ite_eq_left d]) (by rw [w, wy]) (t.known _ b c ei) b
            · exact next _ (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej]; rw [ite_eq_right d])
                (merge_true t b c n w (by rintro _ ⟨⟩; rw [w, wy]) (by simp)) nm.2.2 (by simp [count, State.merge])
          | none =>
            exact next (s.merge (s.root i) (s.root j) none) (by simp only [step, li, lj, and_self, ite_true, n, ite_false, ei, ej])
              (merge_true t b c n w (by simp) (fun _ => t.known _ b c ei)) nm.2.2 (by simp [count, State.merge])

/-- How many of the first `n` are not known. -/
def open_ (H : Nat → Option Size) : Nat → Nat
  | 0 => 0
  | n + 1 => open_ H n + if H n = none then 1 else 0
theorem open_set {H : Nat → Option Size} {i w} (h : H i = none) : ∀ {n}, i < n → open_ (fun k => if k = i then some w else H k) n + 1 = open_ H n := by
  have low : ∀ n, n ≤ i → open_ (fun k => if k = i then some w else H k) n = open_ H n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih => intro l; simp only [open_, ih (by omega), Nat.ne_of_lt (show m < i by omega), ite_false]
  intro n; induction n with
  | zero => intro l; omega
  | succ m ih =>
    intro l
    by_cases x : m = i
    · subst x; simp [open_, low m (Nat.le_refl _), h]
    · have := ih (by omega); simp only [open_, x, ite_false]; omega
theorem open_le (H : Nat → Option Size) : ∀ n, open_ H n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := open_le H n; simp only [open_]; split <;> omega

/-- A text in which all sizes can be right is taken, when it may be read once more for each integer whose
size is found late, of which there are no more than integers. -/
theorem lay_takes {p W} (f : Fits W p) (nm : Named 0 p) : ∀ {more H}, (∀ i w, H i = some w → W i = w) → open_ H (count p) ≤ more →
    ∃ s, go p more H = .on s
  | more, H, hH, le => by
    have t : True_ H W start := ⟨fun i h => absurd h (Nat.not_lt_zero i), fun i _ h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero i)⟩
    rcases read_takes hH t f nm with ⟨s, e, _⟩ | ⟨i, w, e, wi, hi, lt⟩
    · exact ⟨s, by unfold go; simp [e]⟩
    · have lt : i < count p := by simpa [start] using lt
      have o := open_set (w := w) hi lt
      cases more with
      | zero => omega
      | succ m =>
        obtain ⟨s, g⟩ := lay_takes f nm (more := m) (H := fun k => if k = i then some w else H k) (by
          intro k x h
          by_cases y : k = i
          · simp only [y, ite_true, Option.some.injEq] at h; rw [y, wi, h]
          · simp only [y, ite_false] at h; exact hH k x h) (by omega)
        exact ⟨s, by unfold go; simp [e, g]⟩
theorem lay_takes_all {p W} (f : Fits W p) (nm : Named 0 p) : ∃ s, go p (count p) (fun _ => none) = .on s :=
  lay_takes f nm (by simp) (open_le _ _)

/-! ## The way it was -/
/-- An open integer counts as two bytes, and nobody looks back. -/
def old_step (s : State) : Ev → Got
  | .is i w => step (fun _ => none) { s with laid := fun _ => false } (.is i w)
  | .same i j => step (fun _ => none) { s with laid := fun _ => false } (.same i j)
  | e => step (fun _ => none) s e
def old : State → List Ev → Got
  | s, [] => .on s
  | s, e :: l => match old_step s e with
    | .on s' => old s' l
    | g => g
def ok (g : Got) : Bool := match g with
  | .on s => s.out.all fun q => q.2 = q.1.map s.size
  | _ => false
/-- `let w = (0, a[..])   w.1   let x: u8 = w.0` -/
def ex1 : List Ev := [.int, .lay [0], .is 0 .one]
/-- `(0, a[..])` and `(1, b[..])`; the second is of the type of the first, and that is found to be a u32. -/
def ex2 : List Ev := [.int, .int, .lay [0], .lay [1], .same 0 1, .is 1 .four]
example : ok (old start ex1) = false := by decide
example : ok (old start ex2) = false := by decide
example : ok (go ex1 8 fun _ => none) = true := by decide
example : ok (go ex2 8 fun _ => none) = true := by decide
-- it is read twice more for the second
example : ok (go ex2 1 fun _ => none) = false := by decide
-- two types that are not the same are refused, however often it is read
example : ok (go [.int, .lay [0], .is 0 .one, .is 0 .four] 8 fun _ => none) = false := by decide
#print axioms lay_right
#print axioms lay_takes_all
end Ku.Lay
