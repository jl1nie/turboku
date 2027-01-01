import Ku.OwnerEvents
/-! # Nothing that has to be cleaned up is lost, and nothing is cleaned up twice: the proof -/
namespace Ku.Owner
set_option autoImplicit true
open Ku.Base Ku.Judge Ku.Cover
variable {S : World} {T U : Objs} {st st' s1 : St} {ρ ρ' : Env} {pr : Prog} {k s0 : Nat} {A B : Tab} {rest : Rest} {seen : Nat → Nat → Bool} {t : Tables} {e : Ev}
theorem ev_own (hh : Here S pr seen t rest k e B) (hs : Shape.ev S k e.what = none) (hf : Fine S T k ρ st) (h : Fr pr k ρ s0 A st) (he : ev S pr k A e = some B) : Aim S s0 T st (evE pr rest n k e ρ st) := by
  have done : ∀ {U st ρ A'}, Fine S U k ρ st → Fr pr k ρ s0 A' st → clean pr k A' e.gone = some B → Aim S s0 U st (doneE rest k e st ρ) := fun h1 h2 h3 => done_own hh h1 h2 h3
  have on : ∀ {U st ρ}, Fine S U k ρ st → Fr pr k ρ s0 B st → Aim S s0 U st (onE rest k e st ρ) := fun h1 h2 => on_own hh h1 h2
  have hlt := lt_of h hf
  have ha := hh.agree
  have ending : ∀ {l}, ((clean pr k A e.gone).bind fun A => if over S pr k A l then some A else none) = some B → Aim S s0 T st ((rest (.vars e.gone ρ) st).bind fun (_, st) => onE rest k e (ρ.ends st l) ρ) := by
    intro l he
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, he⟩ := he; split at he
    · rename_i ho; cases he
      refine (vars_own hh hf h h1).bind fun (_, s1) _ ⟨U, k1, k2, k3, k4⟩ => ?_
      obtain ⟨k5, k6⟩ := ends_own k3 ha k2 ho
      exact Aim.on k1 hlt (k4.trans (k6.le k1 hlt)) (on (ends_keeps k2) k5)
    · simp at he
  unfold evE; dsimp only
  unfold ev at he
  generalize hw : e.what = w at hs he
  cases w with
  | join => exact done hf h he
  | either => exact done hf h he
  | head => exact done hf h he
  | out => exact done hf h he
  | point => exact done hf h he
  | begin_ x v =>
    have hs := none_of hs
    dsimp only at he; split at he
    · simp at he
    rename_i h0; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h0
    obtain ⟨U, h1, h2⟩ := new_keeps (x := x) (v := v) hf (value_fits hs (by simp)) rfl
    have old : ∀ {y o}, ρ.lookup y = some o → o < st.objs.length := h.lt hf
    refine Aim.on h1 hlt (Rel.push (st' := (Base.new st ρ x v).1) rfl) ?_
    split at he
    · split at he
      · refine done h2 (h.new old (owner_of h0.1) (fun _ => ?_) fun y hy => by rw [has_put, ite_eq_right hy]) he
        rw [has_put, ite_eq_left rfl]; cases hn : v.isNone
        · exact fun e => by rw [isNone_iff.mpr e] at hn; simp at hn
        · exact isNone_iff.mp hn
      · simp at he
    · rename_i hns; exact done h2 (h.new old (owner_of h0.1) (fun e => absurd e hns) fun _ _ => rfl) he
  | def_ x how l =>
    have hs := none_of hs
    dsimp only at he; split at he
    · simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, A2, h2, h3⟩ := he
      refine (makes_own h ha hf (make_typed hs) h1).bind fun (vs, s1) k1 ⟨k2, k3, k4⟩ => (calm_built hs k4).bind fun v k5 k6 => ?_
      obtain ⟨U, k7, k8, k9⟩ := hf.grows (make_keeps hf.mem hf.env hf.glob hs k1 k5)
      refine (set_own k2 ha k8 h2 k6).bind fun (s2, ρ2) k10 ⟨k11, k12⟩ => ?_
      obtain ⟨V, k13, k14⟩ := set_keeps k8 k9 k10
      exact Aim.on (k7.trans k13) hlt (k3.trans (k12.le k7 hlt)) (done k14 k11 h3)
    · simp at he
  | put p x =>
    simp only [Shape.ev] at hs; split at hs
    rotate_left; · simp at hs
    rename_i u hp; have hs := none_of hs
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, he⟩ := he
    refine (hand_own h hf h1).bind fun (v, s1) k1 ⟨k2, k3, k4, _⟩ => ?_
    obtain ⟨k5, k6⟩ := hand_keeps hf k1
    split at he
    · rename_i hfr
      obtain ⟨q, hq1, hq2⟩ := free_ty hfr; rw [hp] at hq1; cases hq1
      have ck : Calm (s1.kept pr ρ k p) Any := by
        unfold St.kept; split
        · split
          · exact calm_var.bind fun _ _ _ => .ite (fun _ => by bad) fun _ => trivial
          · trivial
        · trivial
      refine ck.bind fun _ _ _ => (vars_own hh k5 k2 he).bind fun (_, s2) _ ⟨U, k7, k8, k9, k10⟩ => calm_place.bind fun (a, s3) k11 k12 => ?_
      have k13 := k8.same (place_same k11)
      have had := place_adr k8.mem k8.env k8.glob hp k11
      dsimp only
      erw [loses_free (was_free k13 had hq2 rfl)]
      refine calm_writeAnew fun s4 k14 k15 => ?_
      have k16 := k9.same (place_same k11) k12
      have some_ := fun {P : Nat → Prop} => Rel.anew (S := S) (T := U) (P := P) (st := s4) (b := e.anew) (p := fun _ c => c.arena.any (· / 256 == a.o))
      refine Aim.on k7 hlt (k3.trans k10) (.same (place_same k11) (Aim.on .refl (lt_of k16 k13) ((free_write had hq2 k14).trans some_) ?_))
      exact on (k13.write had.at_ (gives_fits (fits_le k7 k6) hs) k14).anew (k16.rel ha k13 ((free_write had hq2 k14).trans some_) (by split <;> exact k15.trans k16.lost))
    · rename_i hfr
      split at he
      rotate_left; · simp at he
      rename_i y
      have hu : u = S.ty k y := by simp only [Shape.place, Shape.root, Shape.way, Option.bind, Option.some.injEq, Prod.mk.injEq] at hp; exact hp.1.symm
      have hown : own S (S.ty k y) = true := by rw [← hu]; simpa [free, hp] using hfr
      split at he
      · rename_i hm
        have hm := owner_of hm
        have hsol : pr.solo k y = true := by rw [ha y hm]; exact hown
        have ck : Calm (s1.kept pr ρ k ⟨.var y, []⟩) Any := by
          unfold St.kept; dsimp only; split
          · exact calm_var.bind fun _ _ _ => .ite (fun _ => by bad) fun _ => trivial
          · trivial
        simp only [Option.bind_eq_some_iff] at he; obtain ⟨A2, h2, h3⟩ := he
        refine ck.bind fun _ _ _ => (vars_own hh k5 k2 h2).bind fun (_, s2) _ ⟨U, k7, k8, k9, k10⟩ => calm_place.bind fun (a, s3) k11 _ => ?_
        simp only [St.place, bind, St.at_] at k11; obtain ⟨o, k12, k13⟩ := Got.bind_ok k11; cases k13
        have k12 := env_ok k12
        obtain ⟨g1, g2, g3, g4⟩ := gets_split h3
        have : (match s2.read { o := o } with | .ok w => w | _ => .none : Val).owned = [] := by
          split
          · rename_i w hw'; exact old_free k9 k8 g1 g2 g3 (by simp only [St.var, Env.obj, k12, bind, Got.bind]; exact hw')
          · rfl
        dsimp only
        erw [loses_free this]
        rw [writeAnew_whole rfl]
        refine calm_write.bind fun s4 k14 k15 => ?_
        obtain ⟨k16, k17⟩ := k9.write (S := S) (T := U) (b := .held) g1 k12 k14 k4
        refine Aim.on k7 hlt (s1 := s4) (k3.trans (k10.trans (k17.le k7 hlt))) ?_
        · rw [hsol, ite_eq_left rfl] at g4; rw [← g4] at k16
          exact on (k8.write (a := { o := o }) (k8.var_ty k12) (by rw [← hu]; exact gives_fits (fits_le k7 k6) hs) k14) k16
      · rename_i hm; split at he
        rotate_left; · simp at he
        rename_i hc; cases he
        simp only [Bool.and_eq_true] at hc; obtain ⟨⟨hsol, hag⟩, hg⟩ := hc
        have hm' : y ∉ mine pr k := fun h => hm (by simpa [owner] using h)
        refine Calm.bind (P := fun _ => ∃ v0, s1.var ρ y = .ok v0 ∧ v0 ≠ .none) ?_ fun _ _ ⟨v0, hv0, knot⟩ => ?_
        · unfold St.kept; dsimp only
          rw [ite_eq_left (by rw [hsol]; simpa [owner, mine] using hm)]
          refine Calm.bind (P := Any) calm_var fun v e _ => .ite (fun _ => by bad) fun hn => Calm.ok ⟨v, e, fun e3 => hn (isNone_iff.mpr e3)⟩
        unfold lone at hg; split at hg
        rotate_left; · simp at hg
        rename_i z b hgone; have hz : z = y := by simpa using hg
        subst hz; rw [hgone]
        have hown' : own S (S.ty k z) = true := hown
        obtain ⟨o, b0, hlo, e2, e3, e4⟩ := var_ok hv0
        have ho : o < s0 := by have := h.out z o hlo; have := mt this.mpr hm'; omega
        refine (hh.holds.out ha k5 k2 hlo hm' (fun b1 e5 => by rw [e2] at e5; cases e5; rw [e4]; exact knot) hown').bind fun (_, s2) k7 ⟨k8, k9, k10⟩ => ?_
        obtain ⟨U, k11, k12⟩ := hh.keeps.vars k5 k7
        refine calm_place.bind fun (a, s3) k13 _ => ?_
        simp only [St.place, bind, St.at_] at k13; obtain ⟨o', k14, k15⟩ := Got.bind_ok k13; cases k15
        have k14 := env_ok k14; rw [hlo] at k14; cases k14
        have : (match s2.read { o := o } with | .ok w => w | _ => .none : Val).owned = [] := by
          split
          · rename_i w hw'; obtain ⟨c, c1, c2, c3⟩ := read_get hw'; cases c3; rw [show c.val = .none from k10 c c1 c2]; rfl
          · rfl
        dsimp only
        erw [loses_free this]
        rw [writeAnew_whole rfl]
        refine calm_write.bind fun s4 k16 k17 => ?_
        obtain ⟨_, b2, v2, w1, w2, w3, w4⟩ := write_each k16
        cases w3
        refine Aim.on k11 hlt (k3.trans fun q b3 hq hb3 => ?_) (on (k12.write (a := { o := o }) (k12.var_ty hlo) (by rw [← hu]; exact gives_fits (fits_le k11 k6) hs) k16) (k8.other ho k16))
        by_cases hqo : q = o
        · subst hqo; rw [e2] at hb3; cases hb3
          obtain ⟨c, c1, _, c3⟩ := w4 q b2 w1
          refine ⟨c, c1, fun _ _ => ⟨e3, ?_⟩⟩
          rw [c3, ite_eq_left rfl, e4]; exact ⟨fun e => absurd e (knot), fun e => absurd e k4⟩
        · obtain ⟨c, c1, c2⟩ := k9 q b3 ⟨hq, hqo⟩ hb3
          obtain ⟨d, d1, d2, d3⟩ := w4 q c c1
          refine ⟨d, d1, fun h1 h2 => ?_⟩
          rw [d3, ite_eq_right (show ¬ q = o from hqo)]; exact c2 h1 (d2 h2)
  | fill p x =>
    simp only [Shape.ev] at hs; split at hs
    rotate_left; · simp at hs
    rename_i u hp; have hs := none_of hs
    dsimp only at he; split at he
    rotate_left; · simp at he
    rename_i hfr; simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, he⟩ := he
    obtain ⟨q, hq1, hq2⟩ := free_ty hfr; rw [hp] at hq1; cases hq1
    refine (hand_own h hf h1).bind fun (v, s1) k1 ⟨k2, k3, k4, _⟩ => calm_place.bind fun (a, s3) k11 k12 => calm_write.bind fun s4 k14 k15 => ?_
    obtain ⟨k5, k6⟩ := hand_keeps hf k1
    have k13 := k5.same (place_same k11)
    have had := place_adr k5.mem k5.env k5.glob hp k11
    have k16 := k2.same (place_same k11) k12
    exact Aim.on .refl hlt (k3.trans (.trans (.same (place_same k11)) (free_write had hq2 k14))) (done (k13.write had.at_ (gives_fits k6 hs) k14) (k16.rel ha k13 (free_write had hq2 k14) (k15.trans k16.lost)) he)
  | swap old p x =>
    simp only [Shape.ev] at hs; split at hs
    rotate_left; · simp at hs
    rename_i u hp; have hs := none_of hs; simp only [Bool.and_eq_true] at hs
    dsimp only at he; split at he
    rotate_left; · simp at he
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, A2, h2, he⟩ := he
    refine (hand_own h hf h1).bind fun (v, s1) k1 ⟨k2, k3, k4, _⟩ => calm_place.bind fun (a, s3) k11 k12 => calm_read.bind fun was k17 _ => .ite (fun _ => by bad) fun hn => calm_writeAnew fun s4 k14 k15 => ?_
    have hn : was ≠ .none := fun e => hn (isNone_iff.mpr e)
    obtain ⟨k5, k6⟩ := hand_keeps hf k1
    have k13 := k5.same (place_same k11)
    have had := place_adr k5.mem k5.env k5.glob hp k11
    have k16 := k2.same (place_same k11) k12
    have hr0 : ∀ {P : Nat → Prop}, Rel S T P s3 s4 := .write k14 fun hw _ b hb => by
      obtain ⟨b', e1, _, e2⟩ := read_get k17; rw [hb] at e1; cases e1; rw [hw] at e2; cases e2
      exact ⟨fun e => absurd e hn, fun e => absurd e k4⟩
    have hr := fun {P : Nat → Prop} => (hr0 (P := P)).trans (Rel.anew (b := e.anew) (p := fun _ c => c.arena.any (· / 256 == a.o)))
    have k18 := (k13.write had.at_ (gives_fits k6 hs.1) k14).anew (b := e.anew) (p := fun _ c => c.arena.any (· / 256 == a.o))
    refine (set_own (k16.rel ha k13 hr (by split <;> exact k15.trans k16.lost)) ha k18 h2 hn).bind fun (s5, ρ5) k19 ⟨k20, k21⟩ => ?_
    obtain ⟨V, k22, k23⟩ := set_keeps k18 (gives_fits (mem_read k13.mem k17 had.at_) hs.2) k19
    exact Aim.on k22 hlt (k3.trans (.trans (.same (place_same k11)) (hr.trans k21))) (done k23 k20 he)
  | look p deep =>
    refine calm_place.bind fun (a, s1) h1 h2 => calm_read.bind fun v _ _ => ?_
    have k1 := place_same h1
    dsimp only; split
    · exact calm_whole.bind fun _ _ _ => Aim.same (k1.trans same_sees) (done (hf.same (k1.trans same_sees)) (h.same (k1.trans same_sees) (lost_sees.trans h2)) he)
    · exact Aim.same (k1.trans same_saw) (done (hf.same (k1.trans same_saw)) (h.same (k1.trans same_saw) (lost_saw.trans h2)) he)
  | aim p => exact calm_place.bind fun (a, s1) h1 h2 => calm_read.bind fun v _ _ => Aim.same (place_same h1) (done (hf.same (place_same h1)) (h.same (place_same h1) h2) he)
  | tag p =>
    refine calm_place.bind fun (a, s1) h1 h2 => calm_read.bind fun v _ _ => ?_
    have k1 := hf.same (place_same h1)
    have k2 := h.same (place_same h1) h2
    refine Aim.on .refl hlt (.objs (st' := { s1 with asked := some (p, a) }) (place_same h1).objs) (done ⟨⟨k1.mem.size, k1.mem.first, k1.mem.plain, k1.mem.fits, k1.mem.node, k1.mem.text, k1.mem.bare⟩, k1.env, k1.glob, fun q b e r hr => by cases e; exact place_adr hf.mem hf.env hf.glob hr h1⟩ ⟨k2.lost, k2.out, k2.inj, k2.le, k2.sees⟩ he)
  | check a n le sure =>
    refine calm_eval.bind fun (a, s1) h1 h2 => calm_eval.bind fun (n, s2) h3 h4 => ?_
    have k1 := (eval_same h1).trans (eval_same h3)
    exact .ite (fun _ => Aim.same k1 (done (hf.same k1) (h.same k1 (h4.trans h2)) he)) fun _ => .ite (fun _ => by bad) fun _ => trivial
  | size x n =>
    refine calm_eval.bind fun (n, s1) h1 h2 => calm_var.bind fun v h3 _ => ?_
    have k1 := hf.same (eval_same h1)
    have k2 := h.same (eval_same h1) h2
    have hv := k1.var_fits h3
    simp only [Shape.ev] at hs; split at hs
    · rename_i u m ht
      rw [ht] at hv
      dsimp only; split
      · split
        · refine calm_env.bind fun o h4 _ => calm_write.bind fun s2 h5 h6 => ?_
          have hr : ∀ {P : Nat → Prop}, Rel S T P s1 s2 := .write h5 fun _ ho => by
            rw [show (T o).ty = S.ty k x from (k1.env x o (env_ok h4)).2.1, ht, own_slice] at ho; simp at ho
          exact Aim.same (eval_same h1) (Aim.on .refl hlt hr (done (k1.write (a := { o := o }) (k1.var_ty (env_ok h4)) (by rw [ht]; exact size_fits hv (by omega)) h5) (k2.rel ha k1 hr (h6.trans k2.lost)) he))
        · split; exact Aim.same (eval_same h1) (done k1 k2 he); trivial
      · bad
      · bad
    · simp at hs
  | change p n =>
    simp only [Shape.ev] at hs; split at hs
    · rename_i j u hp
      dsimp only at he; split at he
      rotate_left; · simp at he
      rename_i hfr; obtain ⟨q, hq1, hq2⟩ := free_ty hfr; rw [hp] at hq1; cases hq1
      refine calm_eval.bind fun (n, s1) h1 h2 => calm_place.bind fun (a, s2) h3 h4 => calm_read.bind fun v h5 _ => ?_
      have k1 := (eval_same h1).trans (place_same h3)
      have had := place_adr (hf.same (eval_same h1)).mem hf.env hf.glob hp h3
      have k2 := hf.same k1
      have k3 := h.same k1 (h4.trans h2)
      have hv := mem_read k2.mem h5 had.at_
      dsimp only; split
      · refine .ite (fun hc => calm_write.bind fun s3 h6 h7 => ?_) fun _ => trivial
        refine Aim.same k1 (Aim.on .refl hlt (free_write had hq2 h6) (done (k2.write had.at_ ?_ h6) (k3.rel ha k2 (free_write had hq2 h6) (h7.trans k3.lost)) he))
        cases hv with
        | list h8 h5 h6 =>
          refine .list h8 (by omega) fun i v _ h7 => ?_
          by_cases hv : v = .none
          · subst hv; exact .none rfl
          · exact h6 i v (.inl hv) h7
      · bad
      · bad
    · simp at hs
  | open_ p names apart =>
    have hs := none_of hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨q, hp⟩ := Option.isSome_iff_exists.mp hs.1
    refine calm_find.bind fun (a, s1) h1 h2 => ?_
    have hsm := find_same h1
    have had := find_adr hf.mem hf.env hf.glob (knownE_ask hf) hp h1
    have k1 := hf.same hsm
    have k2 := h.same hsm h2
    have hk : AskT S T k (some (p, a)) := fun p' a' e r hr => by cases e; rw [hp] at hr; cases hr; exact had
    refine Calm.bind (P := fun _ => ∀ y, p = ⟨.var y, []⟩ → pr.solo k y = true → ρ.lookup y = some a.o ∧ a.way = []) ?_ fun _ _ hr => ?_
    · unfold St.right; split
      · split
        · refine calm_env.bind fun o h3 _ => .ite (fun hc => Calm.ok fun y e _ => ?_) fun _ => by bad
          cases e; exact ⟨by rw [← hc.1]; exact env_ok h3, hc.2⟩
        · rename_i hn; exact fun y e h => by cases e; exact absurd h hn
      · rename_i hn; exact fun y e _ => absurd e (hn y)
    dsimp only at he; split at he
    · rename_i hsp
      split at he
      rotate_left; · simp at he
      rename_i y _ _; split at he
      · simp at he
      rename_i h0; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h0
      have hm := owner_of h0.1
      have hsol : pr.solo k y = true := by unfold Prog.spent at hsp; simp only [Bool.and_eq_true] at hsp; exact hsp.1
      split at he
      rotate_left; · simp at he
      rename_i n' ts hkind; split at he
      rotate_left; · simp at he
      rename_i hall; simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h3, he⟩ := he
      obtain ⟨g1, g2⟩ := hr y rfl hsol
      refine (namesOf_own k2 ha k1 g1 g2 (by rw [← ha y hm]; exact hsol) hk hs.2 h3).bind fun (s2, ρ2) h4 ⟨k3, k4, k5, _, k6⟩ => ?_
      obtain ⟨U, k7, k8⟩ := open_keeps k1 hk hs.2 h4
      dsimp only; rw [ite_eq_left hsp]
      have had' : AdrM S U a q := had.le k7
      refine (spend_own k3 k8 hm k5 g2 fun b hb => ?_).bind fun s3 h5 ⟨k9, k10⟩ => Aim.on k7 hlt (.trans (.same hsm) (k4.trans (k10.le k7 hlt))) (done (spend_keeps k8 had' h5) k9 he)
      have hv := k8.mem.fits _ _ hb; rw [(k8.env y _ k5).2.1] at hv
      have get : ∀ {x q m}, (x, q) ∈ names → isPart y n' m q = true → b.val.sel (selOf n' m) = .ok .none := fun h1 h2 => by
        obtain ⟨b', e1, e2⟩ := k6 _ _ _ h1 h2; rw [hb] at e1; cases e1; exact e2
      refine left_free hv hkind (fun m u hu ho => ?_) fun x q m => get
      have := List.all_eq_true.mp hall m (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hu).1)
      simp only [hu, Option.any, ho, Bool.not_true, Bool.false_or] at this
      obtain ⟨⟨x, q⟩, e1, e2⟩ := List.any_eq_true.mp this; exact get e1 e2
    · rename_i hsp
      split at he
      · simp at he
      rename_i hap; simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h3, he⟩ := he
      refine (names_own k2 ha k1 hk hs.2 h3).bind fun (s2, ρ2) h4 ⟨k3, k4⟩ => ?_
      obtain ⟨U, k7, k8⟩ := open_keeps k1 hk hs.2 h4
      dsimp only; rw [ite_eq_right hsp]
      refine Aim.on k7 hlt (.trans (.same hsm) k4) ?_
      refine .ite (fun hap' => ?_) fun _ => done k8 k3 he
      have hfr : free S k p = true ∧ single S k p = true := by rw [hap'] at hap; simpa using hap
      obtain ⟨hfr, hsi⟩ := hfr
      obtain ⟨q', hq1, hq2⟩ := free_ty hfr
      refine Calm.bind (P := fun s3 => s3 = s2) ?_ fun s3 _ e => by subst e; exact done k8 k3 he
      refine calm_read.bind fun v h5 _ => ?_
      rw [hp] at hq1; cases hq1
      have hz : v.owned = [] := by
        obtain ⟨u, b, m⟩ := q
        cases b with
        | false => exact free_owned (mem_read k8.mem h5 (had.le k7).at_) hq2
        | true => simp [single, hp] at hsi
      split
      · simp [Val.owned] at hz
      · simp [Val.owned] at hz
      · rfl
  | call r f args =>
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, A2, h2, he⟩ := he
    refine (hands_own h hf h1 (vs := []) (by simp)).bind fun (l, s1) h3 ⟨k1, k2, k3⟩ => ?_
    obtain ⟨k4, k5⟩ := args_keep hf .nil h3
    simp only [List.nil_append] at k5
    refine Calm.bind (P := Any) ?_ fun (j, vars) h4 _ => ?_
    · unfold whoE; split
      · trivial
      · refine calm_var.bind fun _ _ _ => ?_
        split; trivial; bad; bad
    have key : FitL S T l (S.params j) ∧ EnvT S T j vars ∧ Shape.gives (S.ret j) (S.ty k r) = true := by
      cases f with
      | fn j' =>
        cases h4; have hs := none_of hs; simp only [Bool.and_eq_true] at hs
        exact ⟨givesL_fits k5 hs.1, fun _ _ e => by simp at e, hs.2⟩
      | val x =>
        simp only [whoE, bind] at h4; obtain ⟨w, h5, h4⟩ := Got.bind_ok h4
        have hw := k4.var_fits h5
        split at h4
        · rename_i jj vs'; simp only [Got.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
          simp only [Shape.ev] at hs
          cases hw with
          | code h6 h7 h8 h9 =>
            have : FitL S T l (S.params jj) ∧ Shape.gives (S.ret jj) (S.ty k r) = true := by
              rcases h6 with h6 | h6 <;> rw [h6] at hs <;> (have hs := none_of hs; simp only [Bool.and_eq_true] at hs; rw [h7, h8]; exact ⟨givesL_fits k5 hs.1, hs.2⟩)
            exact ⟨this.1, fun x o e => h9 x o (lookup_mem e), this.2⟩
        · simp at h4
        · simp at h4
    refine (hh.holds.call k4.mem k4.glob key.1 key.2.1 k1.lost k3).bind fun (v, s2) h5 ⟨k6, k7, k8⟩ => ?_
    obtain ⟨U, k9, k10, k11, k12⟩ := hh.keeps (.call j l vars) _ T _ _ k4.mem k4.glob ⟨key.1, key.2.1⟩ h5
    have k13 : Fine S U k ρ s2 := ⟨k10, k4.env.le k9, k4.glob.le k9, by rw [k11 rfl]; exact k4.ask.le k9⟩
    refine (set_own (k1.rel ha k4 k7 k6) ha k13 h2 k8).bind fun (s3, ρ3) h6 ⟨k14, k15⟩ => ?_
    obtain ⟨V, k16, k17⟩ := set_keeps k13 (gives_fits k12 key.2.2) h6
    exact Aim.on (k9.trans k16) hlt (k2.trans (.trans (k7.imp fun o ho => Nat.lt_of_lt_of_le ho k1.le) (k15.le k9 hlt))) (done k17 k14 he)
  | drop x =>
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, he⟩ := he
    exact (vars_own hh hf h h1).bind fun (_, s1) _ ⟨_, k1, k2, k3, k4⟩ => Aim.on k1 hlt k4 (done k2 k3 he)
  | end_ l => exact ending he
  | turn l => exact ending he
  | fail l => exact ending he
  | ret x =>
    simp only [Option.bind_eq_some_iff] at he; obtain ⟨A1, h1, A2, h2, he⟩ := he
    split at he
    rotate_left; · simp at he
    rename_i ho; cases he
    have fin : ∀ {v s1}, Fine S T k ρ s1 → Fr pr k ρ s0 A1 s1 → v ≠ .none → Aim S s0 T s1 ((rest (.vars e.gone ρ) s1).bind fun (_, st) => .ok (v, ρ.ends st ((pr.funs[k]?).elim [] (·.mine)))) := by
      intro v s1 h3 h4 h5
      refine (vars_own hh h3 h4 h2).bind fun (_, s2) _ ⟨U, k1, k2, k3, k4⟩ => ?_
      obtain ⟨k5, k6⟩ := ends_own k3 ha k2 ho
      exact ⟨k5.lost, k4.trans (k6.le k1 hlt), h5⟩
    cases x with
    | none => cases h1; exact fin hf h (by simp)
    | some x => exact (hand_own h hf h1).bind fun (v, s1) h3 ⟨k1, k2, k3, _⟩ => Aim.on .refl hlt k2 (fin (hand_keeps hf h3).1 k1 k3)
end Ku.Owner
