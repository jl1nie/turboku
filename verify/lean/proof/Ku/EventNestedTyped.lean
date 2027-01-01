import Ku.EventTypeKeep
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {S : World} {T : Objs} {st : St}

theorem spoilt_strict (h : Fits S false T v t) : Fits S false T v.spoilt t := by
  induction h with
  | int h => exact .junk h
  | tup hl h ih =>
    refine .tup (by rw [spoiltL_len]; exact hl) fun n v t h1 h2 => ?_
    obtain ⟨w, h3, rfl⟩ := spoiltL_get h1; exact ih n w t h3 h2
  | arr hn h ih =>
    refine .arr (by rw [spoiltL_len]; exact hn) fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    obtain ⟨w, h3, rfl⟩ := spoiltL_get hn; exact ih w (List.mem_of_getElem? h3)
  | none h => exact .none h
  | junk h => exact .junk h
  | own hk hl h ih => exact .own hk hl h
  | mark h nb => exact .mark h nb
  | list hn hk h ih => exact .list hn hk h
  | alt h1 h2 h3 ih => exact .alt h1 h2 h3
  | lent h0 h1 h2 h3 => exact .lent h0 h1 h2 h3
  | shared h0 h1 h2 nb => exact .shared h0 h1 h2 nb
  | slice h0 h1 h2 h3 => exact .slice h0 h1 h2 h3
  | zero => exact .zero
  | raw ho ht nb => exact .raw ho ht nb
  | code h1 h2 h3 h4 h5 nb => exact .code h1 h2 h3 h4 h5 nb

theorem set_strict (h : Fits S false T v t) (hs : tyAt S.D t w = some u) (hx : Fits S false T x u) (he : v.set w x = .ok v') : Fits S false T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w x).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fits S false T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w x with
          | bad => rw [h4] at h3; simp at h3
          | stop => rw [h4] at h3; simp at h3
          | ok y' =>
            rw [h4] at h3; simp only [Got.ok.injEq] at h3
            have fit : Fits S false T y' t1 := by
              rcases sel_fits h h1 h2 with ⟨rfl,_⟩ | hy
              · cases w with
                | nil => simp only [tyAt,Option.bind,Option.some.injEq] at hs; subst hs; cases h4; exact hx
                | cons s r => cases s <;> simp [Val.set] at h4
              · exact ih hy hs h4
            exact ⟨y',fit,h3.symm⟩
      cases h with
      | none => simp [Val.set] at he
      | int => cases s <;> simp [Val.set] at he
      | junk => cases s <;> simp [Val.set] at he
      | mark => cases s <;> simp [Val.set] at he
      | lent => cases s <;> simp [Val.set] at he
      | shared => cases s <;> simp [Val.set] at he
      | slice => cases s <;> simp [Val.set] at he
      | zero => cases s <;> simp [Val.set] at he
      | raw => cases s <;> simp [Val.set] at he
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
          · split at he
            · simp only [Got.ok.injEq] at he; subst he
              refine .alt ht (by rw [spoiltL_len]; exact hl) (fun m v t h2 h3 => ?_)
              obtain ⟨w', h4, rfl⟩ := spoiltL_get h2; exact spoilt_strict (h m w' t h4 h3)
            · simp at he

/-- Strict typing is preserved by any nonempty actual write, including a
raw inactive enum projection (the machine spoils only numerical leaves). -/
theorem nested_write_typed {S : World} {T : Objs} {st s : St} {a : Base.At}
    {v : Val} {t : Ty} (old : Typed S T st) (mem : Mem S T st)
    (nested : a.way ≠ []) (ty : tyAt S.D (T a.o).ty a.way = some t)
    (fit : Fits S false T v t) (hw : st.write a v = .ok s) : Typed S T s := by
  have mem' := mem_write mem (fun _ => ty) (fits_relax fit) hw
  refine ⟨?_,mem'.node,fun i b hb ht => (mem'.text i b hb ht).1⟩
  intro i b' hb'
  have hi : i < st.objs.length := by rw [← (write_objs hw).1]; exact (List.getElem?_eq_some_iff.mp hb').1
  have hb : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨obj',ho',_,he⟩ := (write_objs hw).2 i _ hb
  rw [hb'] at ho'; cases ho'
  rcases he with ⟨_,he⟩ | ⟨rfl,_,he⟩
  · rw [he]; exact old.fits i _ hb
  · rcases old.fits _ _ hb with en | hf
    · rw [en] at he
      cases eq : a.way with
      | nil => exact (nested eq).elim
      | cons hd tl => cases hd <;> simp [eq,Val.set] at he
    · exact .inr (set_strict hf ty fit he)

end Ku.Event.Revised
