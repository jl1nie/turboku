import Ku.GFrame
import Ku.EventLiveCallLink
import Ku.EventPastCall
import Ku.Library
/-! # G 1, for the caller: `CallFrameRule`

F asks of G that a call leaves the variables of the caller there (`EventLiveCallLink.lean`). It follows from `run_stays`. -/
namespace Ku.G
open Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- A variable of this call is no node: so says what is known of types. -/
theorem slot_plain {c : Cx} {g : Call} {ρ : Env} {st : St} {x o : Nat} {b : Obj} (ht : TypCore c g ρ st) (hm : Mem g.S g.T st)
    (hx : ρ.lookup x = some o) (hb : st.objs[o]? = some b) : b.arena = none := by
  have h1 := (ht.vars x o hx).2
  cases e : b.arena with
  | none => rfl
  | some a => have h2 := (hm.node o b hb).mpr (by simp [e]); simp [h1] at h2

/-- **The rule that F asks for**, for every depth of the run, every callee and what it may get (`Known`, `Pre`: each closure comes from the program). -/
theorem call_frame_rule {pr : Prog} (own : endsOwn pr = true) (pl : plain pr = true) (out : OutsideStays pr) {c : Cx} {g : Call} {ρ : Env} {st : St}
    (ht : TypCore c g ρ st) (hm : Mem g.S g.T st) (hk : Known pr st) (n j : Nat) (vs : List Val) (vars : Env) (hv : ∀ v ∈ vs, Good pr st v) (hc : Made pr st j vars) :
    CallFrameRule (run pr n) g ρ st j vs vars := by
  intro v s ok x o b _ hx hb hl
  have h := (run_stays own pl out n st.objs.length (.call j vs vars) st hk (Nat.le_refl _) ⟨hv, hc⟩ (v, s) ok).1
  obtain ⟨b', h1, h2, _⟩ := h.live o b (List.getElem?_eq_some_iff.mp hb).1 hb hl (slot_plain ht hm hx hb)
  exact ⟨b', h1, h2⟩
/-- What a call names may be called: a function by its name, or a closure that lies in a variable. -/
theorem who_made {pr : Prog} (hk : Known pr st) {f : Who} : Ends (whoE st ρ f) fun p => Made pr st p.1 p.2 := by
  unfold whoE
  split
  · exact .pure made_none
  · refine Ends.bind _ hk.var fun v hv => ?_
    split
    · exact .pure (hv _ (by simp [codesOf]))
    · exact .bad
    · exact .bad

/-- The same as F asks for it where a function is called: after the arguments were handed over. The premises are those of the event itself. -/
theorem call_frame_args {pr : Prog} (own : endsOwn pr = true) (pl : plain pr = true) (out : OutsideStays pr) {S : World} {k : Nat} {d : List Nat} {c : Cx} {g : Call} {ρ : Env}
    {solo : Nat → Bool} {xs : List Nat} {st : St} {w : W} (hk : Known pr st) (ha : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (ok : Ok c (argsRun c xs w).2)
    (rules : ArgsLiveRules c g ρ solo xs st w []) (n : Nat) (f : Who) :
    ∀ vs s j vars, xs.foldlM (argE solo ρ) ([], st) = .ok (vs, s) → whoE s ρ f = .ok (j, vars) → CallFrameRule (run pr n) g ρ s j vs vars := by
  intro vs s j vars h hw
  have h1 := args_live_core (ps := []) ha live (by simp [PayloadsGood]) ok rules
  simp only [List.map_nil] at h1
  rw [h] at h1
  have h2 := ends_args (B := 0) (ρ := ρ) (own := solo) (l := []) hk (fun _ h => by cases h) (vs, s) h
  exact call_frame_rule own pl out h1.1.typ h1.2.1.fine.mem h2.1.known n j vs vars h2.2 (who_made h2.1.known (j, vars) hw)

/-! ## Code that is not in ku -/
theorem stays_of (hk : Known pr st) (h : ∀ o : Nat, (s.objs[o]?).map (fun b : Obj => (b.live, b.arena)) = (st.objs[o]?).map fun b : Obj => (b.live, b.arena))
    (hg : ∀ (o : Nat) (b : Obj), s.objs[o]? = some b → Good pr st b.val) : Stays pr B st s := by
  have each : ∀ (o : Nat) (b : Obj), st.objs[o]? = some b → ∃ b' : Obj, s.objs[o]? = some b' ∧ b'.live = b.live ∧ b'.arena = b.arena := by
    intro o b h1
    have h4 := h o
    rw [h1] at h4
    cases e : s.objs[o]? with
    | none => simp [e] at h4
    | some b' => simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4; exact ⟨b', rfl, h4⟩
  have ar : Arenas st s := fun o b h1 => have ⟨b', i, _, k⟩ := each o b h1; ⟨b', i, k⟩
  have more : st.objs.length ≤ s.objs.length := Nat.le_of_not_lt fun hn => by
    have h1 := h s.objs.length
    simp [List.getElem?_eq_getElem hn] at h1
  exact ⟨more, fun o b _ h1 h2 h3 => have ⟨b', i, j, k⟩ := each o b h1; ⟨b', i, j.trans h2, k.trans h3⟩, ar, ⟨Nat.le_trans hk.globs more, fun o b e => (hg o b e).mono ar⟩⟩
theorem good_spoilt {v : Val} (h : Good pr st v) : Good pr st v.spoilt := fun c hc => h c (by rw [← codes_spoilt v]; exact hc)
theorem good_any {l : List Val} {i n : Nat} (h : ∀ v ∈ l, Good pr st v) : ∀ v ∈ anyIn l i n, Good pr st v := by
  intro v hv
  obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp hv
  simp only [anyIn, List.length_mapIdx] at hm
  simp only [anyIn, List.getElem_mapIdx] at e
  have h1 := h _ (List.getElem_mem hm)
  rw [← e]; split
  · exact good_spoilt h1
  · exact h1
theorem stays_stir (hk : Known pr st) (hv : Good pr st v) : Ends (st.stir a v) (Stays pr B st) := by
  intro s h
  refine stays_of hk (write_only h).2 fun o b e => ?_
  unfold St.stir at h
  obtain ⟨b0, hb, h⟩ := Got.bind_ok h; obtain ⟨w, hw, h⟩ := Got.bind_ok h; cases h
  have hb : st.objs[a.o]? = some b0 := by
    unfold St.obj at hb; split at hb
    · rename_i h; split at hb <;> simp_all
    · simp at hb
  by_cases n : a.o = o
  · subst n
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1] at e; cases e
    exact (hk.good _ _ hb).set hv hw
  · rw [show (St.objs { st with objs := _, now := _ })[o]? = st.objs[o]? from List.getElem?_set_ne n] at e; exact hk.good _ _ e
theorem stays_fill {a : Val} (hk : Known pr st) : Ends (st.fill a) (Stays pr B st) := by
  unfold St.fill
  split
  · refine Ends.bind _ hk.read fun v hv => stays_stir hk ?_
    split
    · exact good_list rfl (good_any (good_of rfl hv))
    · exact good_list rfl (good_any (good_of rfl hv))
    · exact good_spoilt hv
  · exact .bad
theorem stays_fills {args : List Val} : ∀ {l : List Nat} {st : St}, Known pr st → Ends (fills args l st) (Stays pr B st)
  | [], _, hk => .pure (.refl hk)
  | _ :: _, _, hk => by
    unfold fills; split
    · exact Ends.bind _ (stays_fill hk) fun s h => (stays_fills h.known).mono fun _ h' => h.trans h'
    · exact .bad
/-- An object with numbers only. -/
theorem stays_text {n : Nat} (hk : Known pr st) : Stays pr B st { st with objs := st.objs ++ [{ val := .tup (List.replicate n .junk) }] } :=
  .add hk rfl (good_list rfl fun u hu => by rw [(List.mem_replicate.mp hu).2]; exact good_none rfl)
mutual
theorem out_stays (as_ : List Val) : ∀ (o : Out) (st : St), Known pr st → Ends (o.make as_ st) fun (v, s) => Stays pr B st s ∧ Good pr s v
  | .nothing, _, hk => .pure ⟨.refl hk, good_none rfl⟩
  | .never, _, _ => .stop
  | .num .., _, hk => .pure ⟨.same hk same_coin, good_none rfl⟩
  | .ptr, _, hk => .pure ⟨.refl hk, good_none rfl⟩
  | .tup l, st, hk => by unfold Out.make; exact Ends.bind _ (outs_stay as_ l st hk) fun _ h => .pure ⟨h.1, good_list rfl h.2⟩
  | .own k l, st, hk => by unfold Out.make; exact Ends.bind _ (outs_stay as_ l st hk) fun _ h => .pure ⟨h.1, good_list rfl h.2⟩
  | .alt l, st, hk => by
    unfold Out.make
    have g : Stays pr B st st.coin.2 := .same hk same_coin
    exact (pick_stays as_ l _ _ g.known).mono fun _ h => ⟨g.trans h.1, h.2⟩
  | .part i, st, hk => by
    unfold Out.make
    split
    · exact .pure ⟨.same hk (same_coin.trans same_coin), good_none rfl⟩
    · exact Ends.bind (fun _ => True) .any fun _ _ => Ends.bind (fun _ => True) .any fun _ _ => .pure ⟨.same hk same_coin, good_none rfl⟩
    · exact .bad
  | .text, st, hk => have g : Stays pr B st st.coin.2 := .same hk same_coin; .pure ⟨g.trans (stays_text g.known), good_none rfl⟩
  | .fresh _, st, hk => have g : Stays pr B st st.coin.2 := .same hk same_coin; .pure ⟨g.trans (stays_text g.known), good_none rfl⟩
  | .mark _, st, hk => by unfold Out.make; split; exact .pure ⟨.refl hk, good_none rfl⟩; exact .bad
theorem outs_stay (as_ : List Val) : ∀ (l : List Out) (st : St), Known pr st → Ends (Out.makes as_ l st) fun (vs, s) => Stays pr B st s ∧ ∀ v ∈ vs, Good pr s v
  | [], _, hk => .pure ⟨.refl hk, fun _ h => by cases h⟩
  | o :: r, st, hk => by
    unfold Out.makes
    exact Ends.bind _ (out_stays as_ o st hk) fun p h => Ends.bind _ (outs_stay as_ r p.2 h.1.known) fun _ h' => .pure ⟨h.1.trans h'.1, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h.2.stays h'.1
      · exact h'.2 u hu⟩
theorem pick_stays (as_ : List Val) : ∀ (l : List (Nat × Out)) (n : Nat) (st : St), Known pr st → Ends (Out.pick as_ l n st) fun (v, s) => Stays pr B st s ∧ Good pr s v
  | [], _, _, _ => .stop
  | (t, o) :: r, 0, st, hk => by
    unfold Out.pick
    refine Ends.bind _ (out_stays (B := B) as_ o st hk) fun p h => ?_
    split
    · exact .pure ⟨h.1, good_list rfl (good_of rfl h.2)⟩
    · exact .pure ⟨h.1, good_list rfl fun u hu => by rw [List.mem_singleton.mp hu]; exact h.2⟩
  | _ :: r, n + 1, st, hk => by unfold Out.pick; exact pick_stays as_ r n st hk
end
/-- Each promise of `Library.lean` keeps the variables of others there and makes no closure: so `OutsideStays` is no more than that code keeps its promise. -/
theorem promise_stays (p : Promise) (as_ : List Val) (st : St) (hk : Known pr st) : Ends (p.run as_ st) fun (v, s) => Stays pr B st s ∧ Good pr s v := by
  unfold Promise.run
  exact Ends.bind _ (stays_fills hk) fun s h => (out_stays as_ p.out s h.known).mono fun _ h' => ⟨h.trans h'.1, h'.2⟩
#print axioms promise_stays
#print axioms call_frame_args
#print axioms call_frame_rule
end Ku.G
