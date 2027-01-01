import Ku.Part
import Ku.Steps
/-! # The whole run keeps memory as it is typed

`Fit`: a program whose events fit their types (`Shape.ev` says so by running). `run_keeps`: whatever the machine does with it, if it comes out right, each object in memory
is still of the type that it was made with, and a result is of the type of the function. Nothing is asked of the judge here. -/
namespace Ku.Cover
set_option autoImplicit true
open Ku.Base Ku.Judge
variable {S : World} {T U : Objs} {st st' s1 : St} {ρ ρ' : Env} {pr : Prog} {rest : Rest} {seen : Nat → Nat → Bool}
/-- `seen`: the events that somebody may get to. -/
structure Fit (S : World) (pr : Prog) (seen : Nat → Nat → Bool) : Prop where
  params : ∀ {k f}, pr.funs[k]? = some f → S.params k = f.params.map (S.ty k)
  first : ∀ {k f}, pr.funs[k]? = some f → f.prim = .no → seen k 0 = true
  ev : ∀ {k f i e}, pr.funs[k]? = some f → f.prim = .no → seen k i = true → f.evs[i]? = some e → Shape.ev S k e.what = none ∧ ∀ t ∈ e.to, seen k t = true
  zero : ∀ {k f} T, pr.funs[k]? = some f → f.prim = .outside → f.does = none → Fit_ S T f.zero (S.ret k)
  prims : ∀ {k f}, pr.funs[k]? = some f → f.prim ≠ .no → f.prim ≠ .outside → isNum (S.ret k) = true
  /-- a promise of the library: what it gives is of its type, and it leaves memory as it is typed -/
  does : ∀ {k f g T st args v st'}, pr.funs[k]? = some f → f.prim = .outside → f.does = some g → Mem S T st → GlobT S T → FitL S T args (S.params k) → g args st = .ok (v, st') → Grows S T st st' fun U => Fit_ S U v (S.ret k)
/-- Memory and variables, as they are at an event of function `k`. -/
structure Fine (S : World) (T : Objs) (k : Nat) (ρ : Env) (st : St) : Prop where
  mem : Mem S T st
  env : EnvT S T k ρ
  glob : GlobT S T
  ask : AskT S T k st.asked
theorem Fine.same (h : Fine S T k ρ st) (hs : Same st st') : Fine S T k ρ st' := ⟨hs.mem h.mem, h.env, h.glob, by rw [hs.asked]; exact h.ask⟩
theorem Fine.grows (h : Fine S T k ρ st) (hg : Grows S T st st' P) : ∃ U, Objs.le T U ∧ Fine S U k ρ st' ∧ P U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hg; exact ⟨U, h1, ⟨h2, h.env.le h1, h.glob.le h1, by rw [h3]; exact h.ask.le h1⟩, h4⟩
theorem Fine.write (h : Fine S T k ρ st) (ha : tyAt S.D (T a.o).ty a.way = some t) (hx : Fit_ S T x t) (ok : st.write a x = .ok st') : Fine S T k ρ st' :=
  ⟨mem_write h.mem (fun _ => ha) hx ok, h.env, h.glob, by rw [write_asked ok]; exact h.ask⟩
theorem AdrM.at_ (h : AdrM S T a (u, false, m)) : tyAt S.D (T a.o).ty a.way = some u := by
  have := h.1.2; cases e : a.s <;> simp only [e] at this; exact this
/-! ## Variables -/
theorem env_ok (h : ρ.obj x = .ok o) : ρ.lookup x = some o := by unfold Env.obj at h; split at h <;> simp_all
theorem Fine.var_ty (h : Fine S T k ρ st) (hx : ρ.lookup x = some o) : tyAt S.D (T o).ty [] = some (S.ty k x) := by simp only [tyAt, (h.env x o hx).2.1]
theorem Fine.var_fits (h : Fine S T k ρ st) (ok : st.var ρ x = .ok v) : Fit_ S T v (S.ty k x) := by
  simp only [St.var, bind] at ok; obtain ⟨o, h1, ok⟩ := Got.bind_ok ok
  exact mem_read h.mem ok (h.var_ty (env_ok h1))
theorem new_keeps (h : Fine S T k ρ st) (hv : Fit_ S T v (S.ty k x)) (ok : new st ρ x v = (st', ρ')) : ∃ U, Objs.le T U ∧ Fine S U k ρ' st' := by
  simp only [new, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
  have hp : Grows S T st { st with objs := st.objs ++ [{ val := v }] } fun U => T.n < U.n ∧ U T.n = ⟨S.ty k x, false, false⟩ := grows_push (b := { val := v }) h.mem ⟨S.ty k x, false, false⟩ (fits_le Objs.le_push hv) (by simp) (by simp) rfl rfl (fun _ => rfl) fun U h1 h2 => ⟨by omega, h2⟩
  obtain ⟨U, h1, h2, h3⟩ := h.grows hp
  refine ⟨U, h1, h2.mem, fun y o e => ?_, h2.glob, h2.ask⟩
  rw [List.lookup_cons] at e; split at e
  · rename_i e2; cases e; rw [h.mem.size, h3.2]; exact ⟨h3.1, by rw [show y = x by simpa using e2], rfl⟩
  · exact h2.env y o e
theorem set_keeps (h : Fine S T k ρ st) (hv : Fit_ S T v (S.ty k x)) (ok : Base.set st ρ x v = .ok (st', ρ')) : ∃ U, Objs.le T U ∧ Fine S U k ρ' st' := by
  unfold Base.set at ok; split at ok
  · rename_i o e
    simp only [bind] at ok; obtain ⟨w, _, ok⟩ := Got.bind_ok ok; obtain ⟨s2, h2, ok⟩ := Got.bind_ok ok
    simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    exact ⟨T, .refl, (h.same same_loses).write (a := { o := o }) (h.var_ty e) hv h2⟩
  · exact new_keeps h hv (ok_inj ok)
theorem hand_keeps (h : Fine S T k ρ st) (ok : st.hand ρ x own = .ok (v, st')) : Fine S T k ρ st' ∧ Fit_ S T v (S.ty k x) := by
  simp only [St.hand, bind] at ok; obtain ⟨w, h1, ok⟩ := Got.bind_ok ok
  have hf := h.var_fits h1
  split at ok
  · simp at ok
  split at ok
  · simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok; exact ⟨h, hf⟩
  · obtain ⟨o, h2, ok⟩ := Got.bind_ok ok; obtain ⟨s2, h3, ok⟩ := Got.bind_ok ok
    simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
    exact ⟨h.write (a := { o := o }) (h.var_ty (env_ok h2)) (.none rfl) h3, hf⟩
theorem args_keep {l : List Nat} (h : Fine S T k ρ st) (hl : FitL S T vs ts) (ok : l.foldlM (argE own ρ) (vs, st) = .ok (vs', st')) : Fine S T k ρ st' ∧ FitL S T vs' (ts ++ l.map (S.ty k)) := by
  induction l generalizing vs ts st with
  | nil => simp only [List.foldlM, pure, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok; exact ⟨h, by simpa using hl⟩
  | cons x l ih =>
    simp only [List.foldlM, bind] at ok; obtain ⟨⟨v1, s2⟩, h1, ok⟩ := Got.bind_ok ok
    simp only [argE, bind] at h1; obtain ⟨⟨v, s3⟩, h2, h1⟩ := Got.bind_ok h1
    simp only [Got.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨h3, h4⟩ := hand_keeps h h2
    have := ih h3 (ts := ts ++ [S.ty k x]) ⟨by simp [hl.1], fun n w t h5 h6 => ?_⟩ ok
    · simpa using this
    · by_cases hn : n < vs.length
      · rw [List.getElem?_append_left hn] at h5; rw [List.getElem?_append_left (by rw [← hl.1]; exact hn)] at h6; exact hl.2 n w t h5 h6
      · rw [List.getElem?_append_right (by omega)] at h5; rw [List.getElem?_append_right (by rw [← hl.1]; omega), ← hl.1] at h6
        cases hd : n - vs.length with
        | zero => rw [hd] at h5 h6; simp at h5 h6; subst h5 h6; exact h4
        | succ m => rw [hd] at h5; simp at h5
/-! ## What goes, and what is cleaned up -/
/-- The same things, some of them not alive any more. -/
theorem mem_less (hm : Mem S T st) (h1 : st'.objs.length = st.objs.length) (h2 : ∀ (o : Nat) (b : Obj), st'.objs[o]? = some b → ∃ c : Obj, st.objs[o]? = some c ∧ b.val = c.val ∧ b.arena = c.arena) : Mem S T st' :=
  ⟨by rw [h1]; exact hm.size, hm.first, hm.plain, fun o b e => by obtain ⟨c, h3, h4, _⟩ := h2 o b e; rw [h4]; exact hm.fits o c h3,
    fun o b e => by obtain ⟨c, h3, _, h4⟩ := h2 o b e; rw [h4]; exact hm.node o c h3, fun o b e => by obtain ⟨c, h3, _⟩ := h2 o b e; exact hm.text o c h3, hm.bare⟩
theorem kill_mem (hm : Mem S T st) : Mem S T (st.kill p) := by
  refine mem_less hm (by simp [St.kill]) fun o b e => ?_
  simp only [St.kill, List.getElem?_mapIdx, Option.map_eq_some_iff] at e; obtain ⟨c, h1, rfl⟩ := e
  refine ⟨c, h1, ?_⟩; split <;> exact ⟨rfl, rfl⟩
theorem Fine.anew {b : Bool} {p : Nat → Obj → Bool} (h : Fine S T k ρ st) : Fine S T k ρ (if b then st.kill p else st) := by
  split
  · exact ⟨kill_mem h.mem, h.env, h.glob, h.ask⟩
  · exact h
theorem Fine.writeAnew {b : Bool} (h : Fine S T k ρ st) (ha : tyAt S.D (T a.o).ty a.way = some t) (hx : Fit_ S T x t) (ok : st.writeAnew b a x = .ok st') : Fine S T k ρ st' := by
  obtain ⟨s, h1, h2⟩ := Got.bind_ok ok; cases h2
  exact (h.write ha hx h1).anew
theorem same_foldl {f : St → α → St} (h : ∀ st x, Same st (f st x)) (l : List α) : Same st (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact Same.rfl_
  | cons x l ih => exact (h st x).trans ih
theorem ends_keeps (h : Fine S T k ρ st) : Fine S T k ρ (ρ.ends st l) := by
  unfold Env.ends; dsimp only
  have : ∀ l : List Nat, Same st (l.foldl (fun st o => match st.objs[o]? with | some b => if b.live then st.loses b.val else st | none => st) st) := same_foldl fun st o => by
    split
    · split; exact same_loses; exact Same.rfl_
    · exact Same.rfl_
  have h2 := h.same (this (l.filterMap fun x => ρ.lookup x))
  exact ⟨kill_mem (h2.mem), h2.env, h2.glob, h2.ask⟩
theorem owned_all {l : List Val} (h : w ∈ ownedL l) : ∃ v ∈ l, w ∈ v.owned := by
  induction l with
  | nil => simp [ownedL] at h
  | cons v l ih =>
    simp only [ownedL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨v, h1, h2⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩
theorem owned_fits (h : Fit_ S T v t) (hw : w ∈ v.owned) : ∃ t, Fit_ S T w t := by
  induction h with
  | own h0 h1 h2 => simp only [Val.owned, List.mem_singleton] at hw; subst hw; exact ⟨_, .own h0 h1 h2⟩
  | mark h nb => simp only [Val.owned, List.mem_singleton] at hw; subst hw; exact ⟨_, .mark h nb⟩
  | tup h1 h2 ih =>
    obtain ⟨v, h3, h4⟩ := owned_all hw; obtain ⟨n, h5⟩ := List.getElem?_of_mem h3
    have hlt := (List.getElem?_eq_some_iff.mp h5).1
    exact ih n v _ h5 (List.getElem?_eq_getElem (by rw [← h1]; exact hlt)) h4
  | arr _ h ih => obtain ⟨v, h3, h4⟩ := owned_all hw; exact ih v h3 h4
  | list _ h1 h2 ih =>
    obtain ⟨v, h3, h4⟩ := owned_all hw; obtain ⟨n, h5⟩ := List.getElem?_of_mem h3
    exact ih n v (.inl fun e => by subst e; simp [Val.owned] at h4) h5 h4
  | alt h0 h1 h2 ih =>
    obtain ⟨v, h3, h4⟩ := owned_all hw; obtain ⟨n, h5⟩ := List.getElem?_of_mem h3
    have hlt := (List.getElem?_eq_some_iff.mp h5).1
    exact ih n v _ h5 (List.getElem?_eq_getElem (by rw [← h1]; exact hlt)) h4
  | _ => simp [Val.owned] at hw
/-! ## What is left to do -/
/-- What has to be so before it is done. -/
def Ready (S : World) (pr : Prog) (seen : Nat → Nat → Bool) (T : Objs) (st : St) : Todo → Prop
  | .ev k i ρ => seen k i = true ∧ (∃ f, pr.funs[k]? = some f ∧ f.prim = .no) ∧ EnvT S T k ρ ∧ AskT S T k st.asked
  | .call k args vars => FitL S T args (S.params k) ∧ EnvT S T k vars
  | .clean l => ∀ v ∈ l, ∃ t, Fit_ S T v t
  | .vars _ ρ => ∃ k, EnvT S T k ρ
def OutFit (S : World) (U : Objs) (v : Val) : Todo → Prop | .ev k .. | .call k .. => Fit_ S U v (S.ret k) | _ => True
def isEv : Todo → Bool | .ev .. => true | _ => false
def Keeps (S : World) (pr : Prog) (seen : Nat → Nat → Bool) (rest : Rest) : Prop := ∀ (todo : Todo) (st : St) (T : Objs) (v : Val) (st' : St), Mem S T st → GlobT S T → Ready S pr seen T st todo → rest todo st = .ok (v, st') →
  ∃ U, Objs.le T U ∧ Mem S U st' ∧ (isEv todo = false → st'.asked = st.asked) ∧ OutFit S U v todo
/-- How an event comes out. -/
def Ends (S : World) (T : Objs) (k : Nat) (r : Got (Val × St)) : Prop := ∀ v st', r = .ok (v, st') → ∃ U, Objs.le T U ∧ Mem S U st' ∧ Fit_ S U v (S.ret k)
theorem Ends.le (hl : Objs.le T U) (h : Ends S U k r) : Ends S T k r := fun v st' e => by obtain ⟨V, h1, h2⟩ := h v st' e; exact ⟨V, hl.trans h1, h2⟩
theorem Ends.bind {m : Got α} {f : α → Got (Val × St)} (h : ∀ a, m = .ok a → Ends S T k (f a)) : Ends S T k (m.bind f) := fun v st' e => by
  obtain ⟨a, h1, h2⟩ := Got.bind_ok e; exact h a h1 v st' h2
theorem Ends.stop : Ends S T k .stop := fun _ _ e => by simp at e
theorem Ends.bad : Ends S T k (.bad w) := fun _ _ e => by simp at e
theorem Ends.ite [Decidable c] {a b : Got (Val × St)} (h1 : c → Ends S T k a) (h2 : ¬c → Ends S T k b) : Ends S T k (if c then a else b) := by
  split; exact h1 ‹_›; exact h2 ‹_›
theorem Keeps.vars (hr : Keeps S pr seen rest) (h : Fine S T k ρ st) (ok : rest (.vars l ρ) st = .ok (v, st')) : ∃ U, Objs.le T U ∧ Fine S U k ρ st' := by
  obtain ⟨U, h1, h2, h3, _⟩ := hr (.vars l ρ) _ T _ _ h.mem h.glob ⟨k, h.env⟩ ok
  exact ⟨U, h1, h2, h.env.le h1, h.glob.le h1, by rw [h3 rfl]; exact h.ask.le h1⟩
variable {e : Ev}
/-- The function is there, and all events that come next are seen. -/
def Next (pr : Prog) (seen : Nat → Nat → Bool) (k : Nat) (e : Ev) : Prop := (∃ f, pr.funs[k]? = some f ∧ f.prim = .no) ∧ ∀ t ∈ e.to, seen k t = true
theorem go_ends (hr : Keeps S pr seen rest) (hn : Next pr seen k e) (h : Fine S T k ρ st) : Ends S T k (goE rest k ρ e st i) := by
  unfold goE; split
  · rename_i t ht; intro v st' ok
    obtain ⟨U, h1, h2, _, h4⟩ := hr (.ev k t ρ) _ T _ _ h.mem h.glob ⟨hn.2 t (List.mem_of_getElem? ht), hn.1, h.env, h.ask⟩ ok
    exact ⟨U, h1, h2, h4⟩
  · exact .stop
theorem on_ends (hr : Keeps S pr seen rest) (hn : Next pr seen k e) (h : Fine S T k ρ st) : Ends S T k (onE rest k e st ρ) := by
  unfold onE; split
  · dsimp only; split
    · split
      · exact go_ends hr hn h
      · split
        · exact go_ends hr hn (h.same same_coin)
        · exact .bind fun (n, s1) h1 => go_ends hr hn (h.same (eval_same h1))
    · exact go_ends hr hn h
  · refine .bind fun (a, s1) h1 => .bind fun w _ => ?_
    have h2 := h.same (find_same h1)
    split
    · exact go_ends hr hn h2
    · exact .bad
    · exact .bad
  · split
    · exact .stop
    · split
      · exact go_ends hr hn h
      · exact go_ends hr hn (h.same same_coin)
theorem done_ends (hr : Keeps S pr seen rest) (hn : Next pr seen k e) (h : Fine S T k ρ st) : Ends S T k (doneE rest k e st ρ) :=
  .bind fun (_, s1) h1 => by obtain ⟨U, h2, h3⟩ := hr.vars h h1; exact .le h2 (on_ends hr hn h3)
/-! ## Each event -/
theorem lookup_mem {l : List (Nat × Nat)} (h : l.lookup x = some o) : (x, o) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.lookup_cons] at h; split at h
    · rename_i e; cases h; rw [show x = a.1 by simpa using e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
theorem none_of {c : Bool} {w : String} (h : (if c = true then none else some w) = none) : c = true := by cases c <;> simp_all
theorem knownE_ask (h : Fine S T k ρ st) : AskT S T k (knownE st p) := by
  unfold knownE; split
  · rename_i q a e; split
    · intro p' a' e2; cases e2; exact h.ask q a e
    · exact .none
  · exact .none
theorem open_keeps {l : List (Nat × Part)} (h : Fine S T k ρ st) (hk : AskT S T k (some (p, a))) (hl : l.all (fun (x, q) => Shape.part S k (S.ty k x) q) = true) (ok : l.foldlM (openE p a) (st, ρ) = .ok (st', ρ')) :
    ∃ U, Objs.le T U ∧ Fine S U k ρ' st' := by
  induction l generalizing T st ρ with
  | nil => simp only [List.foldlM, pure, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok; exact ⟨T, .refl, h⟩
  | cons x l ih =>
    obtain ⟨x, q⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.foldlM, bind] at ok; obtain ⟨⟨s2, ρ2⟩, h1, ok⟩ := Got.bind_ok ok
    simp only [openE, bind] at h1; obtain ⟨⟨v, s3⟩, h2, h1⟩ := Got.bind_ok h1
    obtain ⟨U, k1, k2, k3⟩ := h.grows (part_keeps h.mem h.env h.glob hk hl.1 h2)
    obtain ⟨V, k4, k5⟩ := set_keeps k2 k3 h1
    obtain ⟨W, k6, k7⟩ := ih k5 (hk.le (k1.trans k4)) hl.2 ok
    exact ⟨W, (k1.trans k4).trans k6, k7⟩
theorem apart_keeps (h : Fine S T k ρ st) (ha : AdrM S T a q) (ok : apartE st a = .ok st') : Fine S T k ρ st' := by
  obtain ⟨t, b, m⟩ := q
  obtain ⟨u, hu⟩ := ha.some_
  simp only [apartE, bind] at ok; obtain ⟨v, _, ok⟩ := Got.bind_ok ok
  split at ok
  · exact (h.same (same_foldl (fun _ _ => same_loses) _)).write hu (.none rfl) ok
  · exact h.write hu (.none rfl) ok
  · cases ok; exact h
theorem spend_keeps (h : Fine S T k ρ st) (ha : AdrM S T a q) (ok : st.spend a = .ok st') : Fine S T k ρ st' := by
  obtain ⟨t, b, m⟩ := q; obtain ⟨u, hu⟩ := ha.some_
  simp only [St.spend, bind] at ok; obtain ⟨v, _, ok⟩ := Got.bind_ok ok
  exact (h.same (same_foldl (fun _ _ => same_loses) _)).write hu (.none rfl) ok
theorem size_fits (h : Fit_ S T (.ref o w wr (some (i, n)) b nd) (.slice t m)) (hm : m' ≤ n) : Fit_ S T (.ref o w wr (some (i, m')) b nd) (.slice t m) := by
  cases h with
  | slice h1 h2 h3 h4 => exact .slice h1 h2 h3 h4
  | zero => have : m' = 0 := by omega
            subst this; exact .zero
theorem givesL_fits (h : FitL S T l as) (hg : Shape.givesL as bs = true) : FitL S T l bs := by
  induction as generalizing l bs with
  | nil => cases bs <;> simp [Shape.givesL] at hg; exact h
  | cons a as ih =>
    cases bs <;> simp only [Shape.givesL, Bool.and_eq_true] at hg
    · simp at hg
    cases l with
    | nil => have := h.1; simp at this
    | cons v l => exact .cons (gives_fits h.head hg.1) (ih h.tail hg.2)
theorem ev_ends (hr : Keeps S pr seen rest) (hn : Next pr seen k e) (hs : Shape.ev S k e.what = none) (h : Fine S T k ρ st) : Ends S T k (evE pr rest n k e ρ st) := by
  unfold evE; dsimp only
  have done : ∀ {U st ρ}, Fine S U k ρ st → Ends S U k (doneE rest k e st ρ) := fun h => done_ends hr hn h
  have on : ∀ {U st ρ}, Fine S U k ρ st → Ends S U k (onE rest k e st ρ) := fun h => on_ends hr hn h
  generalize hw : e.what = w at hs
  cases w with
  | join => exact done h
  | either => exact done h
  | head => exact done h
  | out => exact done h
  | point => exact done h
  | begin_ x v =>
    have hs := none_of hs
    obtain ⟨U, h1, h2⟩ := new_keeps (x := x) (v := v) h (value_fits hs (by simp)) rfl
    exact .le h1 (done h2)
  | def_ x how l =>
    have hs := none_of hs
    refine .bind fun (vs, s1) h1 => .bind fun v h2 => .bind fun (s2, ρ2) h3 => ?_
    obtain ⟨U, k1, k2, k3⟩ := h.grows (make_keeps h.mem h.env h.glob hs h1 h2)
    obtain ⟨V, k4, k5⟩ := set_keeps k2 k3 h3
    exact .le (k1.trans k4) (done k5)
  | put p x =>
    simp only [Shape.ev] at hs; split at hs
    · rename_i u hp; have hs := none_of hs
      refine .bind fun (v, s1) h1 => .bind fun _ _ => .bind fun (_, s2) h2 => .bind fun (a, s3) h3 => ?_
      obtain ⟨k1, k2⟩ := hand_keeps h h1
      obtain ⟨U, k3, k4⟩ := hr.vars k1 h2
      have k5 := k4.same (place_same h3)
      have ha := place_adr k4.mem k4.env k4.glob hp h3
      exact .le k3 (.bind fun s4 h4 => on ((k5.same same_loses).writeAnew ha.at_ (gives_fits (fits_le k3 k2) hs) h4))
    · simp at hs
  | fill p x =>
    simp only [Shape.ev] at hs; split at hs
    · rename_i u hp; have hs := none_of hs
      refine .bind fun (v, s1) h1 => .bind fun (a, s3) h3 => .bind fun s4 h4 => ?_
      obtain ⟨k1, k2⟩ := hand_keeps h h1
      have ha := place_adr k1.mem k1.env k1.glob hp h3
      exact done ((k1.same (place_same h3)).write ha.at_ (gives_fits k2 hs) h4)
    · simp at hs
  | swap old p x =>
    simp only [Shape.ev] at hs; split at hs
    · rename_i u hp; have hs := none_of hs
      simp only [Bool.and_eq_true] at hs
      refine .bind fun (v, s1) h1 => .bind fun (a, s3) h3 => .bind fun was h4 => .ite (fun _ => .bad) fun _ => .bind fun s5 h5 => .bind fun (s6, ρ6) h6 => ?_
      obtain ⟨k1, k2⟩ := hand_keeps h h1
      have ha := place_adr k1.mem k1.env k1.glob hp h3
      have k3 := k1.same (place_same h3)
      have k4 := gives_fits (mem_read k3.mem h4 ha.at_) hs.2
      obtain ⟨U, k5, k6⟩ := set_keeps (k3.writeAnew ha.at_ (gives_fits k2 hs.1) h5) k4 h6
      exact .le k5 (done k6)
    · simp at hs
  | look p deep =>
    refine .bind fun (a, s1) h1 => .bind fun v h2 => ?_
    have k1 := h.same (place_same h1)
    dsimp only; split
    · exact .bind fun _ _ => done (k1.same same_sees)
    · exact done (k1.same same_saw)
  | aim p => exact .bind fun (a, s1) h1 => .bind fun v h2 => done (h.same (place_same h1))
  | tag p =>
    refine .bind fun (a, s1) h1 => .bind fun v h2 => done ?_
    have k1 := h.same (place_same h1)
    exact ⟨⟨k1.mem.size, k1.mem.first, k1.mem.plain, k1.mem.fits, k1.mem.node, k1.mem.text, k1.mem.bare⟩, k1.env, k1.glob, fun q b e r hr => by cases e; exact place_adr h.mem h.env h.glob hr h1⟩
  | check a n le sure =>
    refine .bind fun (a, s1) h1 => .bind fun (n, s2) h2 => ?_
    exact .ite (fun _ => done ((h.same (eval_same h1)).same (eval_same h2))) fun _ => .ite (fun _ => .bad) fun _ => .stop
  | size x n =>
    refine .bind fun (n, s1) h1 => .bind fun v h2 => ?_
    have k1 := h.same (eval_same h1)
    have hv := k1.var_fits h2
    simp only [Shape.ev] at hs; split at hs
    · rename_i t m ht
      rw [ht] at hv
      dsimp only; split
      · split
        · rename_i hc
          refine .bind fun o h3 => .bind fun s2 h4 => done ?_
          exact k1.write (a := { o := o }) (k1.var_ty (env_ok h3)) (by rw [ht]; exact size_fits hv (by omega)) h4
        · split; exact done k1; exact .stop
      · exact .bad
      · exact .bad
    · simp at hs
  | change p n =>
    simp only [Shape.ev] at hs; split at hs
    · rename_i j t hp
      refine .bind fun (n, s1) h1 => .bind fun (a, s2) h2 => .bind fun v h3 => ?_
      have k1 := h.same (eval_same h1)
      have ha := place_adr k1.mem k1.env k1.glob hp h2
      have k2 := k1.same (place_same h2)
      have hv := mem_read k2.mem h3 ha.at_
      dsimp only; split
      · refine .ite (fun hc => .bind fun s3 h4 => done (k2.write ha.at_ ?_ h4)) fun _ => .stop
        cases hv with
        | list hn h5 h6 =>
          refine .list hn (by omega) fun i v _ h7 => ?_
          · by_cases hv : v = .none
            · subst hv; exact .none rfl
            · exact h6 i v (.inl hv) h7
      · exact .bad
      · exact .bad
    · simp at hs
  | open_ p names apart =>
    have hs := none_of hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨q, hp⟩ := Option.isSome_iff_exists.mp hs.1
    refine .bind fun (a, s1) h1 => .bind fun _ _ => .bind fun (s2, ρ2) h2 => ?_
    have ha := find_adr h.mem h.env h.glob (knownE_ask h) hp h1
    obtain ⟨U, k1, k2⟩ := open_keeps (h.same (find_same h1)) (fun p' a' e r hr => by cases e; rw [hp] at hr; cases hr; exact ha) hs.2 h2
    exact .le k1 (.ite (fun _ => .bind fun s3 h3 => done (spend_keeps k2 (ha.le k1) h3)) fun _ => .ite (fun _ => .bind fun s3 h3 => done (apart_keeps k2 (ha.le k1) h3)) fun _ => done k2)
  | call r f args =>
    refine .bind fun (l, s1) h1 => .bind fun (j, vars) h2 => .bind fun (v, s2) h3 => .bind fun (s3, ρ3) h4 => ?_
    obtain ⟨k1, k2⟩ := args_keep h .nil h1
    simp only [List.nil_append] at k2
    have key : FitL S T l (S.params j) ∧ EnvT S T j vars ∧ Shape.gives (S.ret j) (S.ty k r) = true := by
      cases f with
      | fn j' =>
        cases h2; have hs := none_of hs; simp only [Bool.and_eq_true] at hs
        exact ⟨givesL_fits k2 hs.1, fun _ _ e => by simp at e, hs.2⟩
      | val x =>
        simp only [whoE, bind] at h2; obtain ⟨w, h5, h2⟩ := Got.bind_ok h2
        have hw := k1.var_fits h5
        split at h2
        · rename_i jj vs'; simp only [Got.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
          simp only [Shape.ev] at hs
          cases hw with
          | code h6 h7 h8 h9 =>
            have : FitL S T l (S.params jj) ∧ Shape.gives (S.ret jj) (S.ty k r) = true := by
              rcases h6 with h6 | h6 <;> rw [h6] at hs <;> (have hs := none_of hs; simp only [Bool.and_eq_true] at hs; rw [h7, h8]; exact ⟨givesL_fits k2 hs.1, hs.2⟩)
            exact ⟨this.1, fun x o e => h9 x o (lookup_mem e), this.2⟩
        · simp at h2
        · simp at h2
    obtain ⟨U, k3, k4, k5, k6⟩ := hr (.call j l vars) _ T _ _ k1.mem k1.glob ⟨key.1, key.2.1⟩ h3
    have k7 : Fine S U k ρ s2 := ⟨k4, k1.env.le k3, k1.glob.le k3, by rw [k5 rfl]; exact k1.ask.le k3⟩
    obtain ⟨V, k8, k9⟩ := set_keeps k7 (gives_fits k6 key.2.2) h4
    exact .le (k3.trans k8) (done k9)
  | drop x => exact .bind fun (_, s1) h1 => by obtain ⟨U, k1, k2⟩ := hr.vars h h1; exact .le k1 (done k2)
  | end_ l => exact .bind fun (_, s1) h1 => by obtain ⟨U, k1, k2⟩ := hr.vars h h1; exact .le k1 (on (ends_keeps k2))
  | turn l => exact .bind fun (_, s1) h1 => by obtain ⟨U, k1, k2⟩ := hr.vars h h1; exact .le k1 (on (ends_keeps k2))
  | fail l => exact .bind fun (_, s1) h1 => by obtain ⟨U, k1, k2⟩ := hr.vars h h1; exact .le k1 (on (ends_keeps k2))
  | ret x =>
    have fin : ∀ {v s1}, Fine S T k ρ s1 → Fit_ S T v (S.ret k) → Ends S T k ((rest (.vars e.gone ρ) s1).bind fun (_, st) => .ok (v, ρ.ends st ((pr.funs[k]?).elim [] (·.mine)))) := by
      intro v s1 h3 h4
      refine .bind fun (_, s2) h2 => ?_
      obtain ⟨U, k1, k2⟩ := hr.vars h3 h2
      intro v' st' e; simp only [Got.ok.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨U, k1, (ends_keeps k2).mem, fits_le k1 h4⟩
    cases x with
    | none => exact fin h (isNum_fits (none_of hs))
    | some x => exact .bind fun (v, s1) h1 => by obtain ⟨k1, k2⟩ := hand_keeps h h1; exact fin k1 (gives_fits k2 (none_of hs))
/-! ## The whole run -/
theorem params_env {l : List Nat} {vs : List Val} (h : Mem S T st) (hg : GlobT S T) (he : EnvT S T k ρ) (hl : FitL S T vs (l.map (S.ty k))) :
    ∃ U, Objs.le T U ∧ Mem S U ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1 ∧ GlobT S U ∧ EnvT S U k ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).2 ∧ ((l.zip vs).foldl (fun (st, ρ) (x, v) => new st ρ x v) (st, ρ)).1.asked = st.asked := by
  induction l generalizing T vs st ρ with
  | nil => exact ⟨T, .refl, h, hg, he, rfl⟩
  | cons x l ih =>
    cases vs with
    | nil => exact ⟨T, .refl, h, hg, he, rfl⟩
    | cons v vs =>
      have h0 : Fine S T k ρ { st with asked := none } := ⟨⟨h.size, h.first, h.plain, h.fits, h.node, h.text, h.bare⟩, he, hg, .none⟩
      obtain ⟨U, h1, h2⟩ := new_keeps h0 hl.head rfl
      obtain ⟨V, h3, h4⟩ := ih (T := U) (vs := vs) (st := (new st ρ x v).1) (ρ := (new st ρ x v).2) ⟨h2.mem.size, h2.mem.first, h2.mem.plain, h2.mem.fits, h2.mem.node, h2.mem.text, h2.mem.bare⟩ h2.glob h2.env (hl.tail.le h1)
      exact ⟨V, h1.trans h3, h4⟩
theorem back_mem (h : Mem S T st) : Mem S T (st.back a s) := kill_mem h
theorem step_keeps (hp : Fit S pr seen) (hr : Keeps S pr seen rest) : Keeps S pr seen (step pr rest n) := by
  intro todo st T v st' hm hg hd ok
  cases todo with
  | ev k i ρ =>
    obtain ⟨h1, ⟨f, h2, h3⟩, h4, h5⟩ := hd
    cases he : f.evs[i]? with
    | none => simp [step, h2, he] at ok
    | some e =>
      rw [step_ev h2 he] at ok
      obtain ⟨h6, h7⟩ := hp.ev h2 h3 h1 he
      obtain ⟨U, k1, k2, k3⟩ := ev_ends hr ⟨⟨f, h2, h3⟩, h7⟩ h6 ⟨hm, h4, hg, h5⟩ v st' ok
      exact ⟨U, k1, k2, by simp [isEv], k3⟩
  | clean l =>
    cases l with
    | nil => simp only [step, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok; exact ⟨T, .refl, hm, fun _ => rfl, trivial⟩
    | cons w l =>
      have key : ∀ {s1 : St} {U : Objs}, Objs.le T U → Mem S U s1 → s1.asked = st.asked → rest (.clean l) s1 = .ok (v, st') → ∃ U, Objs.le T U ∧ Mem S U st' ∧ (isEv (.clean (w :: l)) = false → st'.asked = st.asked) ∧ OutFit S U v (.clean (w :: l)) := by
        intro s1 U h1 h2 h3 h4
        obtain ⟨V, k1, k2, k3, _⟩ := hr (.clean l) s1 U v st' h2 (hg.le h1) (fun u hu => by obtain ⟨t, h⟩ := hd u (List.mem_cons_of_mem _ hu); exact ⟨t, fits_le h1 h⟩) h4
        exact ⟨V, h1.trans k1, k2, fun _ => (k3 rfl).trans h3, trivial⟩
      simp only [step, bind] at ok
      split at ok
      · exact key .refl (back_mem hm) rfl ok
      · rename_i j vs
        obtain ⟨⟨u, s1⟩, h1, ok⟩ := Got.bind_ok ok
        obtain ⟨t, ht⟩ := hd _ (List.mem_cons_self ..)
        have hf : FitL S T [Val.own j vs] (S.params j) := by
          cases ht with
          | own h0 h1 h2 => rw [h0.1]; exact .cons (.own h0 h1 h2) .nil
        obtain ⟨U, k1, k2, k3, _⟩ := hr (.call j [Val.own j vs] []) st T _ _ hm hg ⟨hf, fun _ _ e => by simp at e⟩ h1
        exact key k1 k2 (k3 rfl) ok
      · exact key .refl hm rfl ok
  | vars l ρ =>
    obtain ⟨k, he⟩ := hd
    cases l with
    | nil => simp only [step, Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok; exact ⟨T, .refl, hm, fun _ => rfl, trivial⟩
    | cons x l =>
      obtain ⟨x, m⟩ := x
      have h0 : Fine S T k ρ { st with asked := none } := ⟨⟨hm.size, hm.first, hm.plain, hm.fits, hm.node, hm.text, hm.bare⟩, he, hg, .none⟩
      have key : ∀ {s1 : St} {U : Objs}, Objs.le T U → Mem S U s1 → s1.asked = st.asked → rest (.vars l ρ) s1 = .ok (v, st') → ∃ U, Objs.le T U ∧ Mem S U st' ∧ (isEv (.vars ((x, m) :: l) ρ) = false → st'.asked = st.asked) ∧ OutFit S U v (.vars ((x, m) :: l) ρ) := by
        intro s1 U h1 h2 h3 h4
        obtain ⟨V, k1, k2, k3, _⟩ := hr (.vars l ρ) s1 U v st' h2 (hg.le h1) ⟨k, he.le h1⟩ h4
        exact ⟨V, h1.trans k1, k2, fun _ => (k3 rfl).trans h3, trivial⟩
      simp only [step, bind] at ok; obtain ⟨w, h1, ok⟩ := Got.bind_ok ok
      have hw : Fit_ S T w (S.ty k x) := h0.var_fits h1
      split at ok
      · exact key .refl hm rfl ok
      · simp [Got.bind] at ok
      · obtain ⟨o, h2, ok⟩ := Got.bind_ok ok; obtain ⟨s2, h3, ok⟩ := Got.bind_ok ok; obtain ⟨⟨u, s3⟩, h4, ok⟩ := Got.bind_ok ok
        have k1 := mem_write (a := { o := o }) hm (fun _ => h0.var_ty (env_ok h2)) (.none rfl) h3
        obtain ⟨U, k2, k3, k4, _⟩ := hr (.clean w.owned) s2 T _ _ k1 hg (fun u hu => owned_fits hw hu) h4
        exact key k2 k3 ((k4 rfl).trans (write_asked h3)) ok
  | call k args vars =>
    obtain ⟨h1, h2⟩ := hd
    have num : ∀ {s1 : St} {n : Int}, Mem S T s1 → s1.asked = st.asked → isNum (S.ret k) = true → (Got.ok (Val.int n, s1) : Got (Val × St)) = .ok (v, st') → ∃ U, Objs.le T U ∧ Mem S U st' ∧ (isEv (.call k args vars) = false → st'.asked = st.asked) ∧ OutFit S U v (.call k args vars) := by
      intro s1 n h3 h4 h5 h6; simp only [Got.ok.injEq, Prod.mk.injEq] at h6; obtain ⟨rfl, rfl⟩ := h6
      exact ⟨T, .refl, h3, fun _ => h4, isNum_fits h5⟩
    simp only [step] at ok; split at ok
    · simp at ok
    · rename_i f hf
      split at ok
      · rename_i hx; split at ok
        · rename_i g hd
          obtain ⟨U, k1, k2, k3, k4⟩ := hp.does hf hx hd hm hg h1 ok
          exact ⟨U, k1, k2, fun _ => k3, k4⟩
        · rename_i hd; simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
          exact ⟨T, .refl, hm, fun _ => rfl, hp.zero T hf hx hd⟩
      · rename_i hx; exact (fun a b c => num a b c ok) ⟨hm.size, hm.first, hm.plain, hm.fits, hm.node, hm.text, hm.bare⟩ rfl (hp.prims hf (by simp [hx]) (by simp [hx]))
      · rename_i hx; exact num (back_mem hm) rfl (hp.prims hf (by simp [hx]) (by simp [hx])) ok
      · rename_i hx _; exact (fun a b c => num a b c ok) ⟨hm.size, hm.first, hm.plain, hm.fits, hm.node, hm.text, hm.bare⟩ rfl (hp.prims hf (by simp [hx]) (by simp [hx]))
      · simp at ok
      · rename_i hx
        split at ok
        · simp at ok
        simp only [bind] at ok; obtain ⟨⟨w, s1⟩, h3, ok⟩ := Got.bind_ok ok
        simp only [Got.ok.injEq, Prod.mk.injEq] at ok; obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨U, k1, k2, k3, k4, kk⟩ := params_env hm hg h2 (by rw [← hp.params hf]; exact h1)
        obtain ⟨V, k5, k6, _, k7⟩ := (fun h1 h2 h4 => hr _ _ U w s1 h1 h2 h4 h3) ⟨k2.size, k2.first, k2.plain, k2.fits, k2.node, k2.text, k2.bare⟩ k3 ⟨hp.first hf hx, ⟨f, hf, hx⟩, k4, .none⟩
        exact ⟨V, k1.trans k5, ⟨k6.size, k6.first, k6.plain, k6.fits, k6.node, k6.text, k6.bare⟩, fun _ => kk, k7⟩
/-- **Whatever a program does whose events fit their types, all that is in memory stays of its type.** -/
theorem run_keeps (hp : Fit S pr seen) : ∀ n, Keeps S pr seen (run pr n) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [run] at h
  | succ n ih => exact step_keeps hp ih
end Ku.Cover
