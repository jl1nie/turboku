import Ku.EventThereReady
import Ku.NumLink
namespace Ku.Cover
open Ku.Base Ku.Judge Ku.Event.Revised
set_option autoImplicit true

/-- What is asked of every place that a number looks at. -/
def NumPlaces (P : Place → Prop) : NumE → Prop
  | .any | .lit _ => True
  | .at_ p | .len p => P p
  | .bin _ a b => NumPlaces P a ∧ NumPlaces P b
  | .cut _ _ a => NumPlaces P a

theorem NumPlaces.imp {P Q : Place → Prop} {e : NumE} (h : ∀ p, P p → Q p) (hp : NumPlaces P e) : NumPlaces Q e := by
  induction e with
  | any | lit => trivial
  | at_ p | len p => exact h _ hp
  | bin op a b iha ihb => exact ⟨iha hp.1, ihb hp.2⟩
  | cut lo hi a ih => exact ih hp

theorem tri_num_less {e : NumE} {f : Fact} : Tri c (fun w => Less f w.f) (num e) fun _ w => Less f w.f := by
  induction e with
  | any => exact tri_pure fun _ h => h
  | lit => exact tri_pure fun _ h => h
  | at_ p => exact by_seq tri_there_less fun _ => tri_pure fun _ h => h
  | len p => exact by_seq tri_there_less fun _ => tri_pure fun _ h => h
  | bin op a b iha ihb => exact by_seq iha fun _ => ihb
  | cut lo hi a ih => exact ih

theorem num_less {e : NumE} {w : W} (ok : Ok c (num e c w).2) : Less w.f (num e c w).2.f := tri_num_less.spec w less_refl ok

theorem tri_num_ready {f : Fact} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hj : Settled g ρ st) (hn : NumTy c g ρ e) (places : NumPlaces (FindReady c g ρ st f) e) :
    Tri c (fun w => Cov g ρ st w.f ∧ Less f w.f) (num e) fun _ w => (Cov g ρ st w.f ∧ Less f w.f) ∧ Out ρ st e := by
  induction e generalizing st with
  | any => exact tri_pure fun _ h => ⟨h, .inr ⟨_, _, same_any, rfl, fun _ _ _ => trivial⟩⟩
  | lit n => exact tri_pure fun _ h => ⟨h, .inr ⟨n, st, .rfl_, rfl, fun _ _ _ => rfl⟩⟩
  | at_ p =>
    obtain ⟨h1, h2, t, h3, h4⟩ := hn
    exact tri_bind (tri_there_at hb ht h1 h3 h2 places) fun r => tri_pure fun w hw => ⟨hw.1, at_out hj hw.2 h4⟩
  | len p =>
    obtain ⟨h1, h2, t, h3, h4⟩ := hn
    exact tri_bind (tri_there_at hb ht h1 h3 h2 places) fun r => tri_pure fun w hw => ⟨hw.1, len_out hw.2 h4⟩
  | cut lo hi a ih =>
    refine (ih hb ht hj hn places).post fun _ w hw => ⟨hw.1, ?_⟩
    rcases hw.2 with e | ⟨x, st', h1, h2, h3⟩
    · exact .inl (by simp only [NumE.eval, e, bind, Got.bind])
    · exact .inr ⟨_, st', h1, by simp only [NumE.eval, h2, bind, Got.bind], fun ν hν hk => ⟨x, h3 ν hν hk, rfl⟩⟩
  | bin op a b iha ihb =>
    refine tri_bind (iha hb ht hj hn.1 places.1) fun _ => tri_pull (Q0 := fun _ w => (Cov g ρ st w.f ∧ Less f w.f) ∧ Out ρ st b) (ihb hb ht hj hn.2 places.2) fun ha => ?_
    rcases ha with e | ⟨x, st1, h1, h2, h3⟩
    · refine (ihb hb ht hj hn.2 places.2).post fun _ w hw => ⟨hw.1, .inl ?_⟩
      unfold NumE.eval; split <;> simp_all [bind, Got.bind]
    · have hj1 : Settled g ρ st1 := by simp only [Settled, h1.var]; exact hj
      refine ((ihb (h1.tab hb) (ht.same h1) hj1 hn.2 (places.2.imp fun _ h => h.same h1)).pre fun w hw => ⟨h1.cov hw.1, hw.2⟩).post fun _ w hw => ⟨⟨h1.symm.cov hw.1.1, hw.1.2⟩, ?_⟩
      have hb2 := hw.2.back h1
      by_cases h8 : op = 8
      · subst h8
        by_cases hx : x = 0
        · refine .inr ⟨0, st1, h1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_true], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp [hx]
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, e])
          · refine .inr ⟨_, st', k1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, k2]; rfl, fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [ite_true]; exact .inr ⟨hx, y, k3 ν hν hk, rfl⟩
      by_cases h9 : op = 9
      · subst h9
        by_cases hx : x = 0
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp [NumE.eval, h2, bind, Got.bind, hx, e])
          · refine .inr ⟨if y = 0 then 0 else 1, st', k1, by simp [NumE.eval, h2, bind, Got.bind, hx, k2], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [h8, ite_false, ite_true]; exact .inr ⟨hx, y, k3 ν hν hk, rfl⟩
        · refine .inr ⟨1, st1, h1, by simp [NumE.eval, h2, bind, Got.bind, hx], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp only [h8, ite_false, ite_true]; exact .inl ⟨hx, trivial⟩
      by_cases h13 : op = 13
      · subst h13
        by_cases hx : x = 0
        · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_true])
        · rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
          · exact .inl (by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, e])
          · refine .inr ⟨y, st', k1, by simp only [NumE.eval, h2, bind, Got.bind, hx, ite_false, k2], fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
            simp only [h8, h9, ite_false, ite_true]; exact ⟨hx, k3 ν hν hk⟩
      · have he : (NumE.bin op a b).eval st ρ = ((a.eval st ρ).bind fun (x, st) => (b.eval st ρ).bind fun (y, st) => .ok (ops st op x y)) := by
          rw [NumE.eval]
          · rfl
          all_goals assumption
        rcases hb2 with e | ⟨y, st', k1, k2, k3⟩
        · exact .inl (by simp only [he, h2, Got.bind, e])
        · obtain ⟨o1, o2⟩ := ops_right (st := st') (a := x) (b := y) h8 h9
          refine .inr ⟨_, _, k1.trans o1, by simp only [he, h2, Got.bind, k2]; rfl, fun ν hν hk => ⟨x, h3 ν hν hk, ?_⟩⟩
          simp only [h8, h9, h13, ite_false]; exact ⟨y, k3 ν hν hk, o2⟩

theorem num_ready {e : NumE} {w : W} (hb : Tab c g ρ st) (ht : TypCore c g ρ st) (hj : Settled g ρ st) (hn : NumTy c g ρ e)
    (ready : NumPlaces (FindReady c g ρ st w.f) e) (hc : Cov g ρ st w.f) (ok : Ok c (num e c w).2) :
    Cov g ρ st (num e c w).2.f ∧ Out ρ st e :=
  have h := (tri_num_ready hb ht hj hn ready).spec w ⟨hc, less_refl⟩ ok
  ⟨h.1.1, h.2⟩

end Ku.Cover
