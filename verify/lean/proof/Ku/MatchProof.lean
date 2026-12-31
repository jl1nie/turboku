import Ku.Match
/-!
# What `check` lets through reads every part as what it is, and ends each once
-/
namespace Ku.Match
set_option autoImplicit false

theorem same_iff {α} [DecidableEq α] {a b : List α} (h : same a b = true) (x : α) : x ∈ a ↔ x ∈ b := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1 x, h.2 x⟩

/-- Every type takes some room. -/
def Real (v : Variant) : Prop := ∀ t ∈ v, 0 < t.size
theorem places_low : ∀ (v : Variant) (a : Nat) (q), q ∈ places a v → a ≤ q.1
  | [], _, _, h => nomatch h
  | t :: l, a, q, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _) (places_low l _ q h)
theorem places_nodup : ∀ (v : Variant) (a : Nat), Real v → (places a v).Nodup
  | [], _, _ => List.nodup_nil
  | t :: l, a, r => by
    refine List.nodup_cons.2 ⟨fun h => ?_, places_nodup l _ fun u hu => r u (List.mem_cons_of_mem _ hu)⟩
    have := places_low l _ _ h
    have := r t (List.mem_cons_self ..)
    simp at *; omega
theorem places_length : ∀ (v : Variant) (a : Nat), (places a v).length = v.length
  | [], _ => rfl
  | _ :: l, a => by simp [places, places_length l]

theorem zip_uniq {α β} : ∀ (a : List α) (b : List β), b.Nodup → ∀ x y q, (x, q) ∈ a.zip b → (y, q) ∈ a.zip b → x = y
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | u :: a, v :: b, nd, x, y, q, h, h' => by
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, e⟩ | h'
    · rfl
    · exact absurd (List.of_mem_zip h').2 n
    · subst e; exact absurd (List.of_mem_zip h).2 n
    · exact zip_uniq a b nd x y q h h'
theorem zip_all {α β} : ∀ (a : List α) (b : List β), a.length = b.length → ∀ q ∈ b, ∃ x, (x, q) ∈ a.zip b
  | [], [], _, _, h => nomatch h
  | [], _ :: _, e, _, _ => by simp at e
  | _ :: _, [], e, _, _ => by simp at e
  | u :: a, v :: b, e, q, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨u, by simp⟩
    · obtain ⟨x, hx⟩ := zip_all a b (by simpa using e) q h
      exact ⟨x, by simp [hx]⟩

theorem mem_named {e p n q} : (n, q) ∈ named e p ↔ (some n, q) ∈ pairs e p := by
  simp only [named, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨m, r⟩, h, k, rfl, h'⟩; cases h'; exact h
  · intro h; exact ⟨_, h, n, rfl, rfl⟩
theorem mem_left {e p q} : q ∈ left e p ↔ (none, q) ∈ pairs e p ∧ q.2.own = true := by
  simp only [left, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, r⟩, h, h'⟩
    split at h'
    · next c => cases h'; obtain ⟨rfl, c⟩ := c; exact ⟨h, c⟩
    · cases h'
  · rintro ⟨h, o⟩; exact ⟨_, h, by simp [o]⟩
theorem pairs_place {e p n q} (h : (n, q) ∈ pairs e p) : q ∈ places 0 (variant e p) := (List.of_mem_zip h).2

/-- Any two patterns of an arm that passed name the same and leave the same. -/
theorem alike_first {e p l q} (h : alike e (p :: l) = true) (hq : q ∈ p :: l) :
    fits e q = true ∧ (∀ x, x ∈ named e p ↔ x ∈ named e q) ∧ (takes e p = true → ∀ x, x ∈ left e p ↔ x ∈ left e q) := by
  simp only [alike, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨h.1, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨⟨f, s⟩, t⟩ := h.2 q hq
    refine ⟨f, same_iff s, fun k => ?_⟩
    rcases t with t | t
    · rw [k] at t; cases t
    · exact same_iff t

/-- No variant gets to two arms. -/
theorem goes_one (tag : Nat) : ∀ (arms : List Arm), (arms.flatten.map (·.tag)).Nodup →
    (arms.filter fun a => a.any (·.tag == tag)) = [] ∨ ∃ a, (arms.filter fun a => a.any (·.tag == tag)) = [a]
  | [], _ => .inl rfl
  | a :: arms, nd => by
    simp only [List.flatten_cons, List.map_append] at nd
    obtain ⟨_, nd', apart⟩ := List.nodup_append.1 nd
    by_cases h : a.any (·.tag == tag) = true
    · right; refine ⟨a, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using h)]
      have : (arms.filter fun a => a.any (·.tag == tag)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hb'
        obtain ⟨p, hp, e⟩ := List.any_eq_true.1 h
        obtain ⟨q, hq, e'⟩ := List.any_eq_true.1 hb'
        refine apart tag ?_ tag ?_ rfl
        · exact List.mem_map.2 ⟨p, hp, by simpa using e⟩
        · exact List.mem_map.2 ⟨q, List.mem_flatten.2 ⟨b, hb, hq⟩, by simpa using e'⟩
      rw [this]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      exact goes_one tag arms nd'

/-- With a match that passed, no value of the enum breaks anything. -/
theorem match_safe {e m} (real : ∀ v ∈ e, Real v) (h : check e m = true) (tag : Nat) (ht : tag < e.length) : Fine e m tag := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨al, nd⟩, fl⟩ := h
  have hv : Real (e.getD tag []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact real _ (List.getElem_mem ht)
  -- The arm, its first pattern, and the one for this variant.
  have pick : ∀ a ∈ goes m tag, ∃ p l q, a = p :: l ∧ variant e q = e.getD tag [] ∧ fits e q = true ∧ (∀ x, x ∈ named e p ↔ x ∈ named e q) ∧
      (takes e p = true → ∀ x, x ∈ left e p ↔ x ∈ left e q) := by
    intro a ha
    obtain ⟨ha, hb⟩ := List.mem_filter.1 ha
    obtain ⟨q, hq, e'⟩ := List.any_eq_true.1 hb
    have e' : q.tag = tag := by simpa using e'
    cases a with
    | nil => cases hq
    | cons p l => exact ⟨p, l, q, rfl, by simp [variant, e'], alike_first (al _ ha) hq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases goes_one tag m.arms nd with q | q
    · right; refine ⟨q, ?_⟩
      have nf : full e m = false := by
        cases c : full e m with
        | false => rfl
        | true =>
          have := List.all_eq_true.1 c tag (List.mem_range.2 ht)
          obtain ⟨p, hp, e'⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
          obtain ⟨a, ha, hp⟩ := List.mem_flatten.1 hp
          have := List.filter_eq_nil_iff.1 q a ha
          exact absurd (List.any_eq_true.2 ⟨p, hp, by simpa using e'⟩) this
      rw [nf] at fl; cases c : m.rest with
      | true => rfl
      | false => rw [c] at fl; cases fl
    · exact .inl q
  · intro a ha q hq
    obtain ⟨p, l, r, rfl, vr, _, na, _⟩ := pick a ha
    obtain ⟨⟨n, q'⟩, hn, rfl⟩ := List.mem_map.1 hq
    have := pairs_place (mem_named.1 ((na _).1 hn))
    rw [vr] at this; exact this
  · intro a ha q hq
    obtain ⟨p, l, r, rfl, vr, _, na, le⟩ := pick a ha
    simp only [code] at hq
    split at hq
    · next t =>
      have lq := mem_left.1 ((le t q).1 hq)
      refine ⟨by rw [← vr]; exact pairs_place lq.1, fun c => ?_⟩
      obtain ⟨⟨n, q'⟩, hn, rfl⟩ := List.mem_map.1 c
      have hn := mem_named.1 ((na _).1 hn)
      have := zip_uniq _ _ (places_nodup _ 0 (by rw [vr]; exact hv)) _ _ _ hn lq.1
      cases this
    · cases hq
  · intro a ha ⟨q₀, h₀, o₀⟩ q hq o
    obtain ⟨p, l, r, rfl, vr, fi, na, le⟩ := pick a ha
    have t : takes e p = true := by
      obtain ⟨⟨n, q'⟩, hn, rfl⟩ := List.mem_map.1 h₀
      exact List.any_eq_true.2 ⟨_, hn, o₀⟩
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at fi
    rw [← vr] at hq
    obtain ⟨n, hn⟩ := zip_all r.names _ (by rw [places_length]; exact fi.2) q hq
    cases n with
    | some n => exact .inl (List.mem_map.2 ⟨(n, q), (na _).2 (mem_named.2 hn), rfl⟩)
    | none => exact .inr (by simp only [code, t, ite_true]; exact (le t q).2 (mem_left.2 ⟨hn, o⟩))
#print axioms match_safe
end Ku.Match
