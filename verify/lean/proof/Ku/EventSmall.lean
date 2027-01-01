import Ku.Runs
import Ku.Steps
import Ku.Library
namespace Ku.Event.Revised
open Ku.Base Ku.Cover
set_option autoImplicit true

/-- A successful machine computation preserves the small flag. -/
def SmallOut (st : St) (r : Got α) (state : α → St) : Prop :=
  ∀ a, r = .ok a → (state a).small = st.small

theorem SmallOut.ok {st : St} {a : α} {state : α → St}
    (h : (state a).small = st.small) : SmallOut st (.ok a) state := by
  intro b e; cases e; exact h

theorem SmallOut.bad {st : St} {w : Why} {state : α → St} :
    SmallOut st (.bad w) state := by intro a h; cases h

theorem SmallOut.stop {st : St} {state : α → St} :
    SmallOut st .stop state := by intro a h; cases h

theorem SmallOut.bind {st : St} {r : Got α} {f : α → Got β} {state : β → St}
    {mid : α → St} (h : SmallOut st r mid)
    (k : ∀ a, r = .ok a → SmallOut (mid a) (f a) state) :
    SmallOut st (r.bind f) state := by
  intro b hb
  obtain ⟨a,ha,hb⟩ := Got.bind_ok hb
  exact (k a ha b hb).trans (h a ha)

theorem SmallOut.read_bind {st : St} {r : Got α} {f : α → Got β} {state : β → St}
    (k : ∀ a, r = .ok a → SmallOut st (f a) state) :
    SmallOut st (r.bind f) state :=
  SmallOut.bind (mid := fun _ => st) (fun _ _ => rfl) k

theorem write_small {st s : St} (h : st.write a v = .ok s) : s.small = st.small := by
  simp only [St.write,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  cases h
  rfl

theorem writeAnew_small {st s : St} (h : st.writeAnew b a v = .ok s) : s.small = st.small := by
  obtain ⟨s',h1,rfl | rfl⟩ := writeAnew_ok h
  · exact write_small h1
  · exact (write_small h1 : s'.small = _)

theorem set_small {st s : St} (h : Base.set st ρ x v = .ok (s,r)) : s.small = st.small := by
  unfold Base.set at h
  split at h
  · simp only [bind] at h
    obtain ⟨w,_,h⟩ := Got.bind_ok h
    obtain ⟨s',hs,h⟩ := Got.bind_ok h
    cases h
    exact (write_small hs).trans same_loses.small
  · cases h; rfl

theorem hand_small {st s : St} (h : st.hand ρ x own = .ok (v,s)) : s.small = st.small := by
  simp only [St.hand,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · obtain ⟨_,_,h⟩ := Got.bind_ok h
      obtain ⟨s',hs,h⟩ := Got.bind_ok h
      cases h
      exact write_small hs

theorem ends_small (st : St) (ρ : Env) (l : List Nat) : (ρ.ends st l).small = st.small := by
  unfold Env.ends
  have go (l : List Nat) (s : St) :
      (l.foldl (fun st o => match st.objs[o]? with
        | some b => if b.live then st.loses b.val else st
        | none => st) s).small = s.small := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons,ih]
      split
      · split
        · exact same_loses.small
        · rfl
      · rfl
  exact go _ _

theorem spend_small {st s : St} (h : st.spend a = .ok s) : s.small = st.small := by
  simp only [St.spend,bind] at h
  obtain ⟨v,_,h⟩ := Got.bind_ok h
  have go (l : List Val) (s : St) : (l.foldl St.loses s).small = s.small := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons,ih]; exact same_loses.small
  exact (write_small h).trans (go _ _)

theorem eval_small {st s : St} {e : NumE} (h : e.eval st ρ = .ok (n,s)) : s.small = st.small :=
  (eval_same h).small

theorem find_small {st s : St} (h : st.find ρ known p = .ok (a,s)) : s.small = st.small :=
  (find_same h).small

theorem place_small {st s : St} (h : st.place ρ p more = .ok (a,s)) : s.small = st.small :=
  (place_same h).small

theorem coin_small (st : St) : st.coin.2.small = st.small := same_coin.small

theorem part_small {st s : St} {p : Part} (h : p.make st ρ known = .ok (v,s)) : s.small = st.small := by
  cases p with
  | num e =>
    cases e <;> try (simp only [Part.make,bind] at h; obtain ⟨⟨z,s1⟩,he,h⟩ := Got.bind_ok h; cases h; exact eval_small he)
    case cut lo hi a =>
      cases a <;> try (simp only [Part.make,bind] at h; obtain ⟨⟨z,s1⟩,he,h⟩ := Got.bind_ok h; cases h; exact eval_small he)
      case at_ p =>
        simp only [Part.make,bind] at h
        obtain ⟨⟨a,s1⟩,hf,h⟩ := Got.bind_ok h
        obtain ⟨z,_,h⟩ := Got.bind_ok h
        obtain ⟨⟨n,s2⟩,hn,h⟩ := Got.bind_ok h
        cases h
        exact same_saw.small.trans ((num_same hn).small.trans (find_small hf))
  | take p mv =>
    simp only [Part.make,bind] at h
    obtain ⟨⟨a,s1⟩,hf,h⟩ := Got.bind_ok h
    obtain ⟨w,_,h⟩ := Got.bind_ok h
    split at h
    · cases h
    · split at h
      · obtain ⟨s2,hw,h⟩ := Got.bind_ok h
        cases h
        exact (write_small hw).trans (find_small hf)
      · split at h
        · cases h
          exact same_saw.small.trans (find_small hf)
        · cases h
  | lend p w as =>
    simp only [Part.make,bind] at h
    obtain ⟨⟨a,s1⟩,hf,h⟩ := Got.bind_ok h
    obtain ⟨z,_,h⟩ := Got.bind_ok h
    have h1 := find_small hf
    cases as <;> dsimp only at h
    case one => cases h; exact h1
    case all => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; exact h1
    case cut => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; simpa [coin_small] using h1
    case some_ =>
      obtain ⟨⟨i,n⟩,_,h⟩ := Got.bind_ok h
      dsimp only at h
      split at h
      · cases h
      · cases h; simpa [coin_small] using h1
    case other =>
      obtain ⟨q,_,h⟩ := Got.bind_ok h
      cases q with
      | none => cases h; simpa [coin_small] using h1
      | some q =>
        obtain ⟨u,n⟩ := q
        dsimp only at h
        split at h
        · cases h; simpa [coin_small] using h1
        · cases h; simpa [coin_small] using h1
    case rest => obtain ⟨_,_,h⟩ := Got.bind_ok h; cases h; simpa [coin_small] using h1
  | text | new | fn => cases h; rfl

theorem makes_small {st s : St} {ps : List Part} (h : makes st ρ ps = .ok (vs,s)) :
    s.small = st.small := by
  induction ps generalizing st vs s with
  | nil => cases h; rfl
  | cons p ps ih =>
    simp only [makes,bind] at h
    obtain ⟨⟨v,s1⟩,hp,h⟩ := Got.bind_ok h
    obtain ⟨⟨vs,s2⟩,hh,h⟩ := Got.bind_ok h
    cases h
    exact (ih hh).trans (part_small hp)

/-- The induction hypothesis for a continuation of Base.step. -/
def RestSmall (rest : Rest) : Prop :=
  ∀ j st v s, rest j st = .ok (v,s) → s.small = st.small

theorem RestSmall.out (h : RestSmall rest) (j : Todo) (st : St) :
    SmallOut st (rest j st) Prod.snd := by
  intro a ha; exact h j st a.1 a.2 ha

theorem goE_small (h : RestSmall rest) :
    SmallOut st (goE rest k ρ e st i) Prod.snd := by
  unfold goE
  split
  · exact h.out _ _
  · exact SmallOut.stop

theorem onE_small (hr : RestSmall rest) :
    SmallOut st (onE rest k e st ρ) Prod.snd := by
  unfold onE
  split
  · dsimp only
    split
    · split
      · exact goE_small hr
      · split
        · intro a ha
          exact (goE_small hr a ha).trans (coin_small _)
        · apply SmallOut.bind (mid := Prod.snd) (fun a h => eval_small h)
          rintro ⟨z,s⟩ _
          exact goE_small hr
    · exact goE_small hr
  · apply SmallOut.bind (mid := Prod.snd) (fun a h => find_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.read_bind
    intro v _
    split
    · exact goE_small hr
    · exact SmallOut.bad
    · exact SmallOut.bad
  · dsimp only
    split
    · exact SmallOut.stop
    · split
      · exact goE_small hr
      · intro a ha
        exact (goE_small hr a ha).trans (coin_small _)

theorem doneE_small (hr : RestSmall rest) :
    SmallOut st (doneE rest k e st ρ) Prod.snd := by
  unfold doneE
  apply SmallOut.bind (hr.out _ _)
  intro _ _
  exact onE_small hr

theorem foldM_small {l : List α} {a : β} {state : β → St} {f : β → α → Got β}
    (h : ∀ b x, SmallOut (state b) (f b x) state) :
    SmallOut (state a) (l.foldlM f a) state := by
  induction l generalizing a with
  | nil => exact SmallOut.ok rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons]
    exact SmallOut.bind (h a x) (fun b _ => ih)

theorem openE_small (p : Place) (a : Base.At) (sr : St × Env) (xq : Nat × Part) :
    SmallOut sr.1 (openE p a sr xq) Prod.fst := by
  obtain ⟨st,ρ⟩ := sr
  obtain ⟨x,q⟩ := xq
  unfold openE
  apply SmallOut.bind (mid := Prod.snd) (fun a h => part_small h)
  intro a _
  exact fun r h => set_small h

theorem argE_small (own : Nat → Bool) (ρ : Env) (ls : List Val × St) (x : Nat) :
    SmallOut ls.2 (argE own ρ ls x) Prod.snd := by
  unfold argE
  apply SmallOut.bind (mid := Prod.snd) (fun a h => hand_small h)
  intro a _
  exact SmallOut.ok rfl

theorem apartE_small : SmallOut st (apartE st a) id := by
  unfold apartE
  apply SmallOut.read_bind
  intro v _
  split
  · intro s hs
    have hl := write_small hs
    have go (l : List Val) (s : St) : (l.foldl St.loses s).small = s.small := by
      induction l generalizing s with
      | nil => rfl
      | cons a l ih => simp only [List.foldl_cons,ih]; exact same_loses.small
    exact hl.trans (go _ _)
  · exact fun s hs => write_small hs
  · exact SmallOut.ok rfl

theorem evE_small (hr : RestSmall rest) :
    SmallOut st (evE pr rest n k e ρ st) Prod.snd := by
  cases hw : e.what <;> simp only [evE,hw]
  all_goals try exact doneE_small hr
  case def_ x how ps =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => makes_small h)
    rintro ⟨vs,s⟩ _
    apply SmallOut.read_bind
    intro v _
    apply SmallOut.bind (mid := Prod.fst) (fun a h => set_small h)
    rintro ⟨s,r⟩ _
    exact doneE_small hr
  case put p x =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => hand_small h)
    rintro ⟨v,s⟩ _
    apply SmallOut.read_bind
    intro _ _
    apply SmallOut.bind (hr.out _ _)
    rintro ⟨_,s⟩ _
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.bind (mid := id) (fun s' h => (writeAnew_small h).trans same_loses.small)
    intro s' _
    exact onE_small hr
  case fill p x =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => hand_small h)
    rintro ⟨v,s⟩ _
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.bind (mid := id) (fun s' h => write_small h)
    intro s' _
    exact doneE_small hr
  case swap x p y =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => hand_small h)
    rintro ⟨v,s⟩ _
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.read_bind
    intro was _
    split
    · exact SmallOut.bad
    · apply SmallOut.bind (mid := id) (fun s' h => writeAnew_small h)
      intro s' _
      apply SmallOut.bind (mid := Prod.fst) (fun a h => set_small h)
      rintro ⟨s',r⟩ _
      exact doneE_small hr
  case look p deep =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.read_bind
    intro v _
    cases deep <;> simp only [Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
    · intro z hz
      exact (doneE_small hr z hz).trans same_saw.small
    · apply SmallOut.read_bind
      intro _ _
      intro z hz
      exact (doneE_small hr z hz).trans same_sees.small
  case aim p =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    exact SmallOut.read_bind fun _ _ => doneE_small hr
  case tag p =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    exact SmallOut.read_bind fun _ _ => doneE_small hr
  case change p n =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => eval_small h)
    rintro ⟨z,s⟩ _
    apply SmallOut.bind (mid := Prod.snd) (fun a h => place_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.read_bind
    intro v _
    split
    · dsimp only
      split <;> split
      all_goals first
        | exact SmallOut.stop
        | (apply SmallOut.bind (mid := id) (fun s' h => write_small h)
           intro s' _
           exact doneE_small hr)
    · exact SmallOut.bad
    · exact SmallOut.bad
  case open_ p names apart =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => find_small h)
    rintro ⟨a,s⟩ _
    apply SmallOut.read_bind
    intro _ _
    apply SmallOut.bind (foldM_small (openE_small p a))
    rintro ⟨s,r⟩ _
    split
    · apply SmallOut.bind (mid := id) (fun s' h => spend_small h)
      intro s' _
      exact doneE_small hr
    · split
      · apply SmallOut.bind apartE_small
        intro s' _
        exact doneE_small hr
      · exact doneE_small hr
  case check a n le sure =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => eval_small h)
    rintro ⟨x,s⟩ _
    apply SmallOut.bind (mid := Prod.snd) (fun a h => eval_small h)
    rintro ⟨y,s⟩ _
    cases le <;> simp only [Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
    all_goals split
    all_goals first | exact doneE_small hr | (split; exact SmallOut.bad; exact SmallOut.stop)
  case size x n =>
    apply SmallOut.bind (mid := Prod.snd) (fun a h => eval_small h)
    rintro ⟨z,s⟩ _
    apply SmallOut.read_bind
    intro v _
    split
    · split
      · apply SmallOut.read_bind
        intro a _
        apply SmallOut.bind (mid := id) (fun s' h => write_small h)
        intro s' _
        exact doneE_small hr
      · split
        · exact doneE_small hr
        · exact SmallOut.stop
    · exact SmallOut.bad
    · exact SmallOut.bad
  case call r who args =>
    apply SmallOut.bind (foldM_small (argE_small (pr.solo k) ρ))
    rintro ⟨vs,s⟩ _
    apply SmallOut.read_bind
    rintro ⟨j,vars⟩ _
    apply SmallOut.bind (hr.out _ _)
    rintro ⟨v,s⟩ _
    apply SmallOut.bind (mid := Prod.fst) (fun a h => set_small h)
    rintro ⟨s,r⟩ _
    exact doneE_small hr
  case drop x =>
    apply SmallOut.bind (hr.out _ _)
    intro a _
    exact doneE_small hr
  all_goals try
    (apply SmallOut.bind (hr.out _ _); rintro ⟨_,s⟩ _; intro a ha
     exact (onE_small hr a ha).trans (ends_small _ _ _))
  case ret x =>
    cases x
    · apply SmallOut.bind (mid := Prod.snd) (SmallOut.ok rfl)
      rintro ⟨v,s⟩ _
      apply SmallOut.bind (hr.out _ _)
      rintro ⟨_,s⟩ _
      exact SmallOut.ok (ends_small _ _ _)
    · apply SmallOut.bind (mid := Prod.snd) (fun a h => hand_small h)
      rintro ⟨v,s⟩ _
      apply SmallOut.bind (hr.out _ _)
      rintro ⟨_,s⟩ _
      exact SmallOut.ok (ends_small _ _ _)

/-- An arbitrary callback in Fun.does could change any state field.
The library contract (G) must preserve this flag too. -/
def OutsideSmall (pr : Prog) : Prop :=
  ∀ (k : Nat) (f : Fun) (g : List Val → St → Got (Val × St)), pr.funs[k]? = some f → f.prim = .outside → f.does = some g →
    ∀ args st, SmallOut st (g args st) Prod.snd

theorem step_small (ho : OutsideSmall pr) (hr : RestSmall rest) :
    RestSmall (step pr rest n) := by
  intro j st v s hs
  cases j with
  | ev k i ρ =>
    cases hf : pr.funs[k]? with
    | none => simp [step,hf] at hs
    | some f =>
      cases he : f.evs[i]? with
      | none => simp [step,hf,he] at hs
      | some e =>
        rw [step_ev hf he] at hs
        exact evE_small hr (v,s) hs
  | clean l =>
    cases l with
    | nil => cases hs; rfl
    | cons a r =>
      have out : SmallOut st (step pr rest n (.clean (a::r)) st) Prod.snd := by
        simp only [step]
        cases a <;> try exact hr.out _ _
        case own k l =>
          apply SmallOut.bind (hr.out _ _)
          intro a _
          exact hr.out _ _
      exact out (v,s) hs
  | vars l ρ =>
    cases l with
    | nil => cases hs; rfl
    | cons a r =>
      obtain ⟨x,maybe⟩ := a
      have out : SmallOut st (step pr rest n (.vars ((x,maybe)::r) ρ) st) Prod.snd := by
        simp only [step]
        apply SmallOut.read_bind
        intro v _
        split
        · exact hr.out _ _
        · exact SmallOut.bad
        · apply SmallOut.read_bind
          intro o _
          apply SmallOut.bind (mid := id) (fun a h => write_small h)
          intro st' _
          apply SmallOut.bind (hr.out _ _)
          intro a _
          exact hr.out _ _
      exact out (v,s) hs
  | call k args vars =>
    have out : SmallOut st (step pr rest n (.call k args vars) st) Prod.snd := by
      simp only [step]
      split
      · exact SmallOut.bad
      · rename_i f hf
        split
        · rename_i hp
          split
          · rename_i g hg
            exact ho k f g hf hp hg _ _
          · exact SmallOut.ok rfl
        · exact SmallOut.ok rfl
        · exact SmallOut.ok rfl
        · exact SmallOut.ok rfl
        · exact SmallOut.bad
        · split
          · exact SmallOut.bad
          · have hnew (l : List (Nat × Val)) (a : St × Env) :
                ((l.foldl (fun (s,ρ) (x,v) => new s ρ x v) a).1).small = a.1.small := by
              induction l generalizing a with
              | nil => rfl
              | cons x l ih =>
                simp only [List.foldl_cons,ih]
                cases a; cases x; rfl
            intro a ha
            obtain ⟨⟨v,s⟩,he,ha⟩ := Got.bind_ok ha
            cases ha
            exact (hr _ _ _ _ he).trans (hnew _ _)
    exact out (v,s) hs

theorem run_small (ho : OutsideSmall pr) (n : Nat) : RestSmall (run pr n) := by
  induction n with
  | zero => intro j st v s h; cases h
  | succ n ih => exact step_small ho ih

theorem stir_small {st s : St} (h : st.stir a v = .ok s) : s.small = st.small := by
  simp only [St.stir,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  cases h
  rfl

theorem fill_small {st s : St} (h : st.fill v = .ok s) : s.small = st.small := by
  unfold St.fill at h
  split at h
  · simp only [bind] at h
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    exact stir_small h
  · cases h

theorem fills_small (args : List Val) (l : List Nat) (st : St) :
    SmallOut st (fills args l st) id := by
  induction l generalizing st with
  | nil => exact SmallOut.ok rfl
  | cons i l ih =>
    simp only [fills]
    split
    · apply SmallOut.bind (mid := id) (fun s h => fill_small h)
      intro s _
      exact ih s
    · exact SmallOut.bad

mutual
theorem out_make_small (o : Base.Out) (args : List Val) (st : St) :
    SmallOut st (o.make args st) Prod.snd := by
  cases o <;> simp only [Base.Out.make]
  all_goals try exact SmallOut.ok rfl
  all_goals try exact SmallOut.stop
  case num => exact SmallOut.ok (coin_small _)
  case tup l =>
    apply SmallOut.bind (out_makes_small l args st)
    intro a _
    exact SmallOut.ok rfl
  case own k l =>
    apply SmallOut.bind (out_makes_small l args st)
    intro a _
    exact SmallOut.ok rfl
  case alt l =>
    intro a h
    exact (out_pick_small l args _ st.coin.2 a h).trans (coin_small _)
  case part i =>
    split
    · exact SmallOut.ok ((coin_small st.coin.2).trans (coin_small st))
    · apply SmallOut.read_bind
      intro v _
      apply SmallOut.read_bind
      intro n _
      exact SmallOut.ok (coin_small _)
    · exact SmallOut.bad
  case text => exact SmallOut.ok (coin_small _)
  case fresh => exact SmallOut.ok (coin_small _)
  case mark => split; exact SmallOut.ok rfl; exact SmallOut.bad
termination_by sizeOf o

theorem out_makes_small (l : List Base.Out) (args : List Val) (st : St) :
    SmallOut st (Base.Out.makes args l st) Prod.snd := by
  cases l with
  | nil => exact SmallOut.ok rfl
  | cons o r =>
    simp only [Base.Out.makes]
    apply SmallOut.bind (out_make_small o args st)
    rintro ⟨v,s⟩ _
    apply SmallOut.bind (out_makes_small r args s)
    intro a _
    exact SmallOut.ok rfl
termination_by sizeOf l

theorem out_pick_small (l : List (Nat × Base.Out)) (args : List Val) (i : Nat) (st : St) :
    SmallOut st (Base.Out.pick args l i st) Prod.snd := by
  cases l with
  | nil => exact SmallOut.stop
  | cons a l =>
    obtain ⟨t,o⟩ := a
    cases i with
    | zero =>
      simp only [Base.Out.pick]
      apply SmallOut.bind (out_make_small o args st)
      intro a _
      split <;> exact SmallOut.ok rfl
    | succ i => exact out_pick_small l args i st
termination_by sizeOf l
end

theorem promise_small (p : Promise) (args : List Val) (st : St) :
    SmallOut st (p.run args st) Prod.snd := by
  unfold Promise.run
  exact SmallOut.bind (fills_small args p.writes st) (fun a _ => out_make_small p.out args a)

/-- G links the external callbacks to the library promises. For the
concrete Promise.run implementation the flag is already proved above. -/
theorem outside_small_of_promises
    (h : ∀ (k : Nat) (f : Fun) (g : List Val → St → Got (Val × St)),
      pr.funs[k]? = some f → f.prim = .outside → f.does = some g →
      ∃ p : Promise, g = p.run) : OutsideSmall pr := by
  intro k f g hf hp hg args st
  obtain ⟨p,rfl⟩ := h k f g hf hp hg
  exact promise_small p args st

theorem run_real (ho : OutsideSmall pr) (h : run pr n j st = .ok (v,s))
    (real : st.small = false) : s.small = false :=
  (run_small ho n j st v s h).trans real

#print axioms promise_small
#print axioms outside_small_of_promises
#print axioms run_real
#print axioms step_small
#print axioms run_small
#print axioms part_small
#print axioms makes_small
end Ku.Event.Revised
