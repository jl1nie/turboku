import Ku.EventCountShape
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {S : World} {T : Objs} {v v' : Val} {t u : Ty} {w : List Sel} {l : List Val} {old new : Nat}
theorem set_count_fit (h : Fits S false T v t) (hs : tyAt S.D t w = some u) (hx : Fits S false T (.list l new) u) (read : v.get w = .ok (.list l old)) (he : v.set w (.list l new) = .ok v') : Fits S false T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w (.list l new)).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fits S false T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w (.list l new) with
          | bad => rw [h4] at h3; simp at h3
          | stop => rw [h4] at h3; simp at h3
          | ok y' =>
            rw [h4] at h3
            simp only [Got.ok.injEq] at h3
            have yr : y.get w = .ok (.list l old) := by simpa only [Val.get,h2,Got.bind] using read
            have hn : y ≠ .none := by
              intro eq
              subst y
              cases w with
              | nil => cases yr
              | cons s r => cases s <;> simp [Val.get,Val.sel,Got.bind] at yr
            have hf := (sel_fits h h1 h2).resolve_left (fun h => hn h.1)
            exact ⟨y', ih hf hs yr h4, h3.symm⟩
      cases h with
      | none => simp [Val.set] at he
      | int => cases s <;> simp [Val.set] at he
      | junk => cases s <;> simp [Val.set] at he
      | mark => cases s <;> simp [Val.set] at he
      | lent => cases s <;> simp [Val.set] at he
      | shared => cases s <;> simp [Val.set] at he
      | slice => cases s <;> simp [Val.set] at he
      | zero => cases s <;> simp [Val.set] at he
      | code => cases s <;> simp [Val.set] at he
      | tup hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .tup (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | own hk hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .own hk (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | arr hn h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .arr (by rw [List.length_set]; exact hn) fun v hv => ?_
          rcases List.mem_or_eq_of_mem_set hv with h2 | rfl
          · exact h v h2
          · exact hy
        | in_ => simp [tySel] at h1
      | list hn hk h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .list (by rw [List.length_set]; exact hn) (by rw [List.length_set]; exact hk) fun m v h2 h3 => ?_
          rcases set_get h3 with ⟨rfl, rfl⟩ | h3
          · exact hy
          · exact h m v h2 h3
        | in_ => simp [tySel] at h1
      | alt ht hl h =>
        have put : ∀ n y, (∀ c, _ = some c → c = t1) → Fits S false T y t1 → Fits S false T (.alt _ (List.set _ n y)) (.enum _ _) := fun n y hn hy =>
          .alt ht (by rw [List.length_set]; exact hl) (fun m v t h2 h3 => by
            rcases set_get h2 with ⟨rfl, rfl⟩ | h2
            · rw [hn t h3]; exact hy
            · exact h m v t h2 h3)
        cases s with
        | idx n => simp [tySel] at h1
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          exact put n y (fun c h2 => by rw [part_all h1 (List.mem_of_getElem? ht)] at h2; cases h2; rfl) hy
        | in_ i n raw =>
          simp only [Val.set] at he
          split at he
          · rename_i e; subst e
            obtain ⟨y, hy, rfl⟩ := one rfl he
            simp only [tySel, ht, Option.bind] at h1
            refine put n y (fun c h2 => ?_) hy
            rw [h2] at h1; dsimp only at h1; split at h1
            · cases h1; rfl
            · simp at h1
          · rename_i hn
            cases raw with
            | none => simp at he
            | some raw =>
              have hr : raw.junk.get w = .ok (.list l old) := by
                simpa [Val.get,Val.sel,hn,Got.bind] using read
              have hh := (junk_no_list raw).get hr
              cases hh

#print axioms set_count_fit
end Ku.Event.Revised
