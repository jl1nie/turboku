import KuCore.Places
/-! # Writing: what holds before holds afterwards -/
namespace KuCore
set_option linter.unusedSectionVars false
variable [Sigs]
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

theorem Sat.and {m : M α} {σ : Mem} {Q R : α → Mem → Prop} (h : Sat m σ Q) (k : Sat m σ R) : Sat m σ fun a σ' => Q a σ' ∧ R a σ' := by
  unfold Sat at *
  split <;> simp_all

/-- There is this value now, and it is later. -/
def putIn (σ : Mem) (o : Nat) (w : Val) : Mem := { σ with cell := fun p => if p = o then some w else σ.cell p, time := σ.time + 1 }

theorem putIn_heap (hp : Heap P W G σ) {o : Nat} {U : Ty} {v w : Val} (e : σ.cell o = some v) (g : G o = some U) (fw : Fits G w U) (lw : W.keep o ∨ o < W.ng → v.full = true → w.full = true) (bw : W.bare o → v.owns = false → w.owns = false)
    (hw : o < W.base → ∀ m r, w.has m r → v.has m r ∨ W.ok o m r) (lv : ∀ r U, W.K r → G r.obj = some U → Live G (putIn σ o w) r) : Heap P W G (putIn σ o w) := by
  constructor
  · intro o' u h
    simp only [putIn] at h
    split at h
    · rename_i q; subst q; cases h; exact ⟨U, g, fw⟩
    · exact hp.fits _ _ h
  · exact hp.typed
  · intro o' h
    refine ⟨(hp.none o' h).1, ?_⟩
    simp only [putIn]
    split
    · rename_i q; subst q; rw [(hp.none _ h).1] at g; simp at g
    · exact (hp.none o' h).2
  · exact hp.ext
  · exact hp.old
  · intro o' V l h
    simp only [putIn]
    split
    · rename_i q; subst q
      obtain ⟨v', e', full⟩ := hp.stat _ _ l h
      rw [e] at e'; cases e'; exact ⟨w, rfl, lw (.inr l) full⟩
    · exact hp.stat _ _ l h
  · exact hp.glob
  · exact hp.slots
  · exact hp.table
  · exact hp.base
  · intro o' h
    simp only [putIn]
    split
    · exact ⟨w, rfl⟩
    · exact hp.live o' h
  · intro o' u h h'
    simp only [putIn] at h'
    split at h'
    · rename_i q; subst q; cases h'; exact lw (.inl h) (hp.keep _ _ h e)
    · exact hp.keep _ _ h h'
  · intro o' u h h'
    simp only [putIn] at h'
    split at h'
    · rename_i q; subst q; cases h'; exact bw h (hp.bare _ _ h e)
    · exact hp.bare _ _ h h'
  · intro o' u m r h h' h''
    simp only [putIn] at h'
    split at h'
    · rename_i q; subst q; cases h'
      exact (hw h m r h'').elim (hp.ok _ _ _ _ h e) id
    · exact hp.ok _ _ _ _ h h' h''
  · exact lv

/-- What is put where nothing has an owner. -/
theorem store_of {a : Addr} {x : Val} {Q : Unit → Mem → Prop} (h : Sat (trade a x) σ Q) (k : ∀ v y, σ.cell a.obj = some v → v.get a.way = some y → y.owns = false) : Sat (store a x) σ Q := by
  have : ((σ.cell a.obj).bind (·.get a.way)).any Val.owns = false := by
    cases e : σ.cell a.obj with
    | none => rfl
    | some v => cases g : v.get a.way with
      | none => simp [g]
      | some y => simp [g, k v y e g]
  simpa [Sat, store, this] using h

/-- A value that fits is put there: who looked elsewhere still can. -/
theorem trade_sat (hp : Heap P W G σ) {a : Addr} {t : Ty} {x : Val} (ty : Typed G a t) (lv : Live G σ a) (fx : Fits G x t) (full : x.full = true)
    (ok : a.obj < W.base → ∀ m r, x.has m r → W.ok a.obj m r) (un : ∀ r, W.K r → ¬ Hurts G a r) (nb : ¬ W.bare a.obj ∨ x.owns = false) :
    Sat (trade a x) σ fun _ σ' => ∃ v w, σ.cell a.obj = some v ∧ σ' = putIn σ a.obj w ∧ Heap P W G (putIn σ a.obj w) ∧ (∀ m r, w.has m r → v.has m r ∨ x.has m r) ∧ (v.full = true → w.full = true)
      ∧ (v.owns = false → x.owns = false → w.owns = false) ∧ (a.way = [] → w = x) ∧ ∀ r, Live G σ r → ¬ Hurts G a r → Live G (putIn σ a.obj w) r := by
  obtain ⟨v, U, t', e, g, s, go⟩ := lv
  obtain ⟨U', g', s'⟩ := ty
  rw [g] at g'; cases g'; rw [s] at s'; cases s'
  obtain ⟨U', g', f⟩ := hp.fits _ _ e
  rw [g] at g'; cases g'
  -- It is enough to know of the object as a whole.
  have fin : ∀ w : Val, Fits G w U → (v.full = true → w.full = true) → (∀ m r, w.has m r → v.has m r ∨ x.has m r) → (a.way = [] → w = x) →
      (∀ r q, r.obj = a.obj → U.sub r.way = some q → v.goes r.way → ¬ Hurts G a r → w.goes r.way) → (v.owns = false → x.owns = false → w.owns = false) →
      ∃ v w', σ.cell a.obj = some v ∧ putIn σ a.obj w = putIn σ a.obj w' ∧ Heap P W G (putIn σ a.obj w') ∧ (∀ m r, w'.has m r → v.has m r ∨ x.has m r) ∧ (v.full = true → w'.full = true)
      ∧ (v.owns = false → x.owns = false → w'.owns = false) ∧ (a.way = [] → w' = x) ∧ ∀ r, Live G σ r → ¬ Hurts G a r → Live G (putIn σ a.obj w') r := by
    intro w fw lw hw ww gw ow
    have live : ∀ r, Live G σ r → ¬ Hurts G a r → Live G (putIn σ a.obj w) r := by
      intro r ⟨v', U', q, c, g', k, go'⟩ n
      by_cases y : r.obj = a.obj
      · rw [y] at c g'; rw [e] at c; cases c; rw [g] at g'; cases g'
        exact ⟨w, U, q, by simp [putIn, y], by rw [y]; exact g, k, gw r q y k go' n⟩
      · exact ⟨v', U', q, by simp [putIn, y, c], g', k, go'⟩
    exact ⟨v, w, e, rfl, putIn_heap hp e g fw (fun _ => lw) (fun b o => ow o (nb.resolve_left (· b))) (fun l m r k => (hw m r k).imp id (ok l m r)) (fun r U k g => live r (hp.valid r U k g) (un r k)), hw, lw, ow, ww, live⟩
  rcases go with ⟨y, gy⟩ | ⟨q, lx⟩
  · have fy := f.part s gy
    obtain ⟨w, sw, fw, hw, lw⟩ := Fits.set fx f s gy
    have st : trade a x σ = .ok () (putIn σ a.obj w) := by simp only [trade, e, gy, sw, fy.like fx, ite_true]; rfl
    simp only [Sat, st]
    refine fin w fw (fun h => lw h full) hw (fun h => by rw [h] at sw; simp [Val.set] at sw; exact sw.symm) (fun r q y k go' n => ?_) fun o o' => set_owns sw o o'
    refine set_goes fx full f s gy sw k go' fun r' z => ?_
    cases so : t.solid r'
    · refine absurd ⟨r', U, t, q, ?_, g, s, ?_, so⟩ n
      · obtain ⟨_, _⟩ := r; simp only [Addr.to] at *; rw [y, z]
      · rw [z, sub_append, s] at k; exact k
    · rfl
  · have ng : v.get a.way = none := by
      cases h : v.get a.way with
      | none => rfl
      | some y => exact (get_lax h lx).elim
    obtain ⟨rfl, nu⟩ := lax_ty f s lx
    have so := smudge_ok (G := G) (σ.fog σ.time a) f lx
    have fo := (startV_ok (G := G) (σ.fog σ.time a) q 0 (nums_ok nu).1).1
    have st : trade a x σ = .ok () (putIn σ a.obj (v.smudge (σ.fog σ.time a) a.way)) := by simp only [trade, e, ng, lx, fo.like fx, ite_true]; rfl
    simp only [Sat, st]
    exact fin _ so.1 so.2.1 (fun m r k => .inl (so.2.2 m r k)) (fun h => by rw [h] at lx; cases v <;> simp [Val.lax] at lx) (fun r q _ k go' _ => smudge_goes _ f lx k go') fun o _ => smudge_owns _ o

/-! ## Who is not hurt by it -/

theorem sees_hurtK (gd : W.Good P) (hp : Old W G) {b r : Addr} (hb : W.sees true b) (hr : W.K r) : ¬ Hurts G b r := fun h => by
  have h' := h.old gd hp (hb.old gd)
  rcases hb with ⟨q, hb⟩ | hb
  · exact gd.apart q b r hb hr h'
  · exact (gd.solidK r hr (by rw [h.obj]; exact hb.1)).not_hurt h'

theorem own_new (vs : Vars W G σ E A) {x o : Nat} (e : E[x]? = some o) : W.base ≤ o := by
  have l := (List.getElem?_eq_some_iff.1 e).1
  have l' : x < A.length := vs.len ▸ l
  obtain ⟨o', v, e', k, _⟩ := vs.var x A[x].1 A[x].2 (by simp [l'])
  rw [e] at e'; cases e'; exact k

/-- What the caller looks at. -/
theorem unhurtK (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (bk : Back W E G σ A i a) (w : i.w = true) {r : Addr} (k : W.K r) : ¬ Hurts G a r := fun h => by
  rcases bk with ⟨x, U, _, e, _⟩ | ⟨_, b, sb, ⟨z, rfl⟩, _⟩
  · have := own_new vs e; have := gd.oldK r k; rw [h.obj] at this; omega
  · have h := to_hurts h
    rw [w] at sb
    rcases sb with ⟨m', e, sb⟩ | sb
    · obtain ⟨_, _, d⟩ := sb.near vs
      rcases dens_sees gd vs d with l | l
      · have := gd.oldK r k; rw [h.obj] at this; omega
      · exact sees_hurtK gd hp (e rfl ▸ l) k h
    · exact sees_hurtK gd hp sb k h

/-- What the variables have, and a value on its way: if no loan of theirs meets the place. -/
theorem unhurt (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {S : Bool → Addr → Prop} (cal : Calm G fun m r => S m r ∨ Held σ E A m r)
    (cls : ∀ m r, S m r → ∃ rs, W.dens E G rs m r) {i : PI} {a : Addr} (bk : Back W E G σ A i a) (w : i.w = true) {m : Bool} {r : Addr} (hr : W.or (fun m r => S m r ∨ Held σ E A m r) m r)
    {ls : List Loan} (cv : Cover W E G ls m r) {deep : Bool} (no : ∀ l, l ∈ ls → some l.x = i.x → meets deep l.way i.way = false) : ¬ Hurts G a r := fun h => by
  rcases bk with ⟨x, U, ix, e, g, wy, _⟩ | ⟨_, b, sb, ⟨z, rfl⟩, _⟩
  · obtain ⟨l, U', mem, e', _, g', p⟩ := cv (by rw [h.obj]; exact own_new vs e)
    rw [h.obj] at e' g'
    rw [g] at g'; cases g'
    have := vs.inj _ _ _ e' e
    have q := no l mem (by rw [ix, this])
    obtain ⟨z, _, _, _, rfl, _⟩ := h
    rw [pre_meets p (wy.pre.to z)] at q; simp at q
  · refine calm_or gd hp cal ?_ b m r ?_ hr (to_hurts h)
    · rintro m r (h | h)
      · obtain ⟨_, d⟩ := cls m r h; exact dens_sees gd vs d
      · obtain ⟨_, _, d⟩ := h.near vs; exact dens_sees gd vs d
    · rw [w] at sb; exact sb.mono fun _ _ => .inr

/-- What is left after the place was used for writing. -/
theorem touched (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (bk : Back W E G σ A i a) (w : i.w = true) {B : Ctx} (l : LeCtx A B) {deep : Bool} {m : Bool} {r : Addr}
    (hr : Held σ E (touch true B i.x i.way true deep) m r) : ¬ Hurts G a r := by
  have vs1 := vs.le (l.trans (touch_le true B i.x i.way true deep))
  obtain ⟨y, t, rs, ls, o, v, e1, e2, c, k⟩ := hr
  obtain ⟨o', v', e2', _, _, c', q⟩ := vs1.var y t _ e1
  rw [e2] at e2'; cases e2'; rw [c] at c'; cases c'
  refine unhurt (S := fun _ _ => False) gd hp vs (vs.calm.mono fun _ _ h => h.elim False.elim id) (fun _ _ h => h.elim) bk w
    (.inl ⟨m, id, .inr (Held.le (l.trans (touch_le ..)) ⟨y, t, rs, ls, o, v, e1, e2, c, k⟩)⟩) (q.2 m r k).2.2 (deep := deep) fun q mem h => ?_
  rw [← h] at e1
  exact touch_keeps e1 mem rfl (by simp)

theorem getElem?_addTo {rs : List Root} {ls : List Loan} {to : List Root} {A : Ctx} {y : Nat} {t : Ty} {s : St} (h : (addTo rs ls to A)[y]? = some (t, s)) :
    ∃ s', A[y]? = some (t, s') ∧ ((∃ qs ks qs' ks', s' = .has qs ks ∧ s = .has qs' ks' ∧ (∀ r, r ∈ qs → r ∈ qs') ∧ (⟨.loc y, true, true⟩ ∈ to → ∀ r, r ∈ rs → r ∈ qs')
        ∧ (∀ l, l ∈ ks → l ∈ ks') ∧ (⟨.loc y, true, true⟩ ∈ to → ∀ l, l ∈ ls → l ∈ ks'))
      ∨ s = s' ∧ ∀ qs ks, s' ≠ .has qs ks) := by
  simp only [addTo, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨⟨t', s'⟩, m, e⟩ := h
  simp at e; obtain ⟨rfl, rfl⟩ := e
  refine ⟨s', m, ?_⟩
  cases s' with
  | has qs ks =>
    left
    dsimp only
    split
    · refine ⟨qs, ks, _, _, rfl, rfl, fun r h => List.mem_append_left _ h, fun _ r h => ?_, fun r h => List.mem_append_left _ h, fun _ r h => ?_⟩
      · by_cases k : r ∈ qs
        · exact List.mem_append_left _ k
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using k⟩)
      · by_cases k : r ∈ ks
        · exact List.mem_append_left _ k
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using k⟩)
    · rename_i n
      exact ⟨qs, ks, _, _, rfl, rfl, fun _ => id, fun k => absurd k (by simpa using n), fun _ => id, fun k => absurd k (by simpa using n)⟩
  | _ => right; simp

/-- What may be kept where the root leads is allowed there. -/
theorem canKeep_ok {stores : Nat → Bool} (gd : W.Good P) (hp : Old W G) (hS : W.S = stores) {rs : List Root} {r : Root} {m : Bool} {a b : Addr} (rd : r.deep = true) (rw_ : r.w = true)
    (k : canKeep stores rs r = true) (at_ : W.at_ E r.at_ true a) (nl : ∀ x, r.at_ ≠ .loc x) (old : a.obj < W.base) (dp : DeepA G a) (d : W.dens E G rs m b) : W.ok a.obj m b := by
  obtain ⟨s, mem, b', f⟩ := d
  have dp' : DeepA W.G₀ a := by
    obtain ⟨U, t, g, s, p⟩ := dp
    obtain ⟨V, g', s'⟩ := Typed.old gd hp old (t := t) ⟨U, g, s⟩
    exact ⟨V, t, g', s', p⟩
  have both : ∀ p, r.at_ = .par p ∨ r.at_ = .past p → W.ok a.obj m b := by
    intro p q
    have at' : W.D p true a ∨ W.B p true a := by rcases q with q | q <;> simp [q, World.at_] at at_ <;> simp [at_]
    have k' : stores p = true ∧ ∀ s, s ∈ rs → s.at_ = .past p ∨ s = ⟨.stat, false, false⟩ := by
      rcases q with q | q <;> simpa [canKeep, rd, rw_, q] using k
    refine gd.stores p a m b (hS ▸ k'.1) at' dp' ?_
    rcases k'.2 s mem with e | e
    · rw [e] at b'; exact .inl b'
    · subst e
      have lt : b.obj < W.ng ∧ SolidA W.G₀ b := b'
      exact .inr ⟨lt, (f.1 rfl).elim (fun f => .inr (f.old gd hp (Nat.lt_of_lt_of_le lt.1 gd.ngb))) fun f => .inl f.2⟩
  cases q : r.at_ with
  | loc x => exact absurd q (nl x)
  | par p => exact both p (.inl q)
  | past p => exact both p (.inr q)
  | stat =>
    simp only [canKeep, rd, rw_, q, Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at k
    rw [q] at at_; rw [k s mem] at b'
    exact (gd.globs _ _ _ at_.1).2 b'

/-- What leads to references that can be written: it says so. -/
theorem deep_of {r : Root} {a : Addr} (k : (r.deep = false → FlatA G a ∨ r.at_ = .stat ∧ true = false) ∧ (r.w = false → true = true → FlatA G a)) (n : ¬ FlatA G a) : r.deep = true := by
  cases q : r.deep
  · rcases k.1 q with f | ⟨_, f⟩
    · exact absurd f n
    · simp at f
  · rfl

theorem wide_of {r : Root} {a : Addr} (k : (r.deep = false → FlatA G a ∨ r.at_ = .stat ∧ true = false) ∧ (r.w = false → true = true → FlatA G a)) (n : ¬ FlatA G a) : r.w = true := by
  cases q : r.w
  · exact absurd (k.2 q rfl) n
  · rfl

theorem Vars.put (vs : Vars W G σ E A) {o : Nat} {w : Val} {B : Ctx} (len : A.length = B.length)
    (h : ∀ (y : Nat) (t : Ty) (s : St), B[y]? = some (t, s) → ∃ s', A[y]? = some (t, s') ∧ (E[y]? ≠ some o → LeSt s' s)
      ∧ (E[y]? = some o → ∀ v, σ.cell o = some v → W.stOk E G σ v s' → W.stOk E G (putIn σ o w) w s))
    (dn : ∀ (y : Nat) (t : Ty), B[y]? = some (t, .empty) → t.owns = true → (E[y]? ≠ some o → A[y]? = some (t, .empty)) ∧ (E[y]? = some o → w.owns = false))
    (lv : ∀ m r, Held σ E A m r → Live G (putIn σ o w) r) (cal : Calm G (Held (putIn σ o w) E B)) : Vars W G (putIn σ o w) E B where
  len := vs.len.trans len
  inj := vs.inj
  calm := cal
  done y t o' u m z e c := by
    obtain ⟨m', k⟩ := dn y t m z
    simp only [putIn] at c
    split at c
    · rename_i x; subst x; cases c; exact k e
    · rename_i n; exact vs.done y t o' u (m' fun h => n (by rw [e] at h; exact Option.some.inj h)) z e c
  var y t s m := by
    obtain ⟨s', m', k, l⟩ := h y t s m
    obtain ⟨o', v, e, b, g, c, q⟩ := vs.var y t s' m'
    by_cases x : o' = o
    · subst x
      exact ⟨o', w, e, b, g, by simp [putIn], l e v c q⟩
    · refine ⟨o', v, e, b, g, by simp [putIn, x, c], World.stOk.le ?_ (k ?_)⟩
      · cases s' with
        | has rs ls => exact ⟨q.1, fun m r z => ⟨(q.2 m r z).1, lv m r ⟨y, t, rs, ls, o', v, m', e, c, z⟩, (q.2 m r z).2.2⟩⟩
        | _ => exact q
      · intro h; rw [e] at h; cases h; exact x rfl

theorem over_keeps {x : Option Nat} {way : List Step} {ls : List Loan} {q : Loan} (h : q ∈ ls) (n : q.way.contains .deref = false) : q ∈ over x way ls := by
  unfold over; split
  · exact h
  · refine List.mem_filter.2 ⟨h, ?_⟩
    have : (q.way.drop way.length).contains .deref = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not] at n ⊢
      exact fun h => n (List.mem_of_mem_drop h)
    simp only [this, Bool.and_false, Bool.not_false]

/-- It only takes away from what is known, unless a variable gets another value as a whole. -/
theorem put_le {stores : Nat → Bool} {deep more : Bool} {i : PI} {p : Place} {g : Given} {B : Ctx} (h : put true stores A i p g deep more = some B) (np : ∀ x, p ≠ .var x) : LeCtx A B := by
  unfold put at h
  split at h
  · simp at h
  split at h
  · simp at h
  dsimp only at h
  have l2 : LeCtx A (if more then touch true A i.x i.way true deep else forget (touch true A i.x i.way true deep) i.x i.way) := by
    split
    · exact touch_le ..
    · exact (touch_le ..).trans (forget_le ..)
  split at h
  · exact absurd rfl (np _)
  · split at h
    · simp at h; subst h; exact l2
    · split at h
      · simp at h; subst h; exact l2.trans (addTo_le ..)
      · simp at h

/-- A value is put where a place leads. `A₀`: what was known when the place was found. -/
theorem put_sat (gd : W.Good P) (hp : Heap P W G σ) {A₀ : Ctx} (vs₀ : Vars W G σ E A₀) (l₀ : LeCtx A₀ A) {deep : Bool} {i : PI} {p : Place} {g : Given} {a : Addr} {x : Val} {B : Ctx}
    {more : Bool} (h : put true W.S A i p g deep more = some B) (dp : i.ty.plain = false → DeepA G a) (d : W.lies E G i.rs i.w a) (bk : Back W E G σ A₀ i a)
    {w₀ : List Bool} {u : Ty} {X : Val} (ty : Typed G (a.to w₀) u) (lv : Live G σ (a.to w₀)) (fX : Fits G X u) (lX : X.full = true) (sX : ∀ m r, X.has m r → x.has m r)
    (isVar : ∀ y, p = .var y → E[y]? = some a.obj ∧ a.way = [] ∧ w₀ = [] ∧ X = x)
    (fx : Fits G x g.ty) (full : x.full = true) (rx : ∀ m r, x.has m r → W.near E G σ g.rs g.ls m r) (cal : Calm G fun m r => x.has m r ∨ Held σ E A₀ m r)
    (ow : X.owns = false ∨ (∀ (y : Nat) (t : Ty), E[y]? = some a.obj → A₀[y]? ≠ some (t, .empty)) ∨ ∃ y, p = .var y) :
    Sat (trade (a.to w₀) X) σ fun _ σ' => Heap P W G σ' ∧ Vars W G σ' E B ∧ (∀ r, Live G σ r → ¬ Hurts G a r → Live G σ' r) ∧ ∀ m r, Held σ' E B m r → x.has m r ∨ Held σ E A₀ m r := by
  have vs := vs₀.le l₀
  unfold put at h
  split at h
  · simp at h
  rename_i c
  have te : g.ty = i.ty := by
    by_cases k : g.ty = i.ty
    · exact k
    · simp [k] at c
  have wt : i.w = true := by
    cases k : i.w
    · simp [k] at c
    · rfl
  rw [wt] at d
  rw [te] at fx
  split at h
  · simp at h
  rename_i nc
  have unx : ∀ m r, x.has m r → ¬ Hurts G a r := fun m r k => by
    have np : i.ty.plain = false := by
      cases q : i.ty.plain
      · rfl
      · exact absurd k (fx.plain q)
    refine unhurt gd hp vs₀ cal (fun m r k => ⟨_, (rx m r k).1⟩) bk wt (.inl ⟨m, id, .inl k⟩) (rx m r k).2.2 (deep := deep) fun l mem e => ?_
    cases q : meets deep l.way i.way
    · rfl
    · refine absurd ?_ nc
      simp only [te, np, Bool.not_false, Bool.true_and, List.any_eq_true]
      exact ⟨l, mem, by simp [← e, q]⟩
  have l1 : LeCtx A (touch true A i.x i.way true deep) := touch_le ..
  have l2 : LeCtx (touch true A i.x i.way true deep) (if more then touch true A i.x i.way true deep else forget (touch true A i.x i.way true deep) i.x i.way) := by
    split
    · exact .refl _
    · exact forget_le ..
  have le := l1.trans l2
  have unh := fun m r k => touched gd hp vs₀ bk wt l₀ (Held.le (m := m) (r := r) l2 k)
  have unK : ∀ r, W.K r → ¬ Hurts G a r := fun r k => unhurtK gd hp vs₀ bk wt k
  have vs1 := vs.le le
  dsimp only at h
  have h0 := fun m r => Held.le (σ := σ) (E := E) (m := m) (r := r) (l₀.trans le)
  have ovk : ∀ q, q ∈ g.ls → q.way.contains .deref = false → q ∈ if more then g.ls else over i.x i.way g.ls := fun q k n => by
    split
    · exact k
    · exact over_keeps k n
  generalize (if more then touch true A i.x i.way true deep else forget (touch true A i.x i.way true deep) i.x i.way) = A1 at *
  generalize (if more then g.ls else over i.x i.way g.ls) = gl at *
  split at h
  · -- a variable as a whole
    rename_i y
    obtain ⟨ey, aw, w0, xe⟩ := isVar y rfl
    subst w0; subst x
    rw [to_nil] at ty lv ⊢
    have ylt : y < A1.length := by have := (List.getElem?_eq_some_iff.1 ey).1; have := vs1.len; omega
    have bo := own_new vs₀ ey
    refine (trade_sat hp ty lv fX full (fun l => absurd l (by omega)) unK (.inl fun h => by have := (gd.bare _ h).2; omega)).mono fun _ σ' ⟨v, w, e, e1, hp', _, _, _, wx, live⟩ => ?_
    subst e1; cases wx aw
    simp only [Option.some.injEq] at h; subst h
    have q : A1[y]? = some (A1[y].1, A1[y].2) := by simp [ylt]
    have get : ∀ z t s, (setSt A1 y (.has g.rs gl))[z]? = some (t, s) → z = y ∧ s = .has g.rs gl ∧ t = A1[y].1 ∨ z ≠ y ∧ A1[z]? = some (t, s) := by
      intro z t s m
      simp only [setSt, q] at m
      by_cases yz : y = z
      · subst yz; simp [ylt] at m; exact .inl ⟨rfl, m.2.symm, m.1.symm⟩
      · rw [List.getElem?_set_ne yz] at m; exact .inr ⟨fun h => yz h.symm, m⟩
    have sub : ∀ m r, Held (putIn σ a.obj X) E (setSt A1 y (.has g.rs gl)) m r → X.has m r ∨ Held σ E A1 m r := by
      rintro m r ⟨z, t, rs, ls, o, u, e1, e2, c, k⟩
      rcases get z t _ e1 with ⟨rfl, _, _⟩ | ⟨n, e1⟩
      · rw [ey] at e2; cases e2; simp [putIn] at c; subst c; exact .inl k
      · have : o ≠ a.obj := fun h => n (vs₀.inj _ _ _ e2 (h ▸ ey))
        simp [putIn, this] at c
        exact .inr ⟨z, t, rs, ls, o, u, e1, e2, c, k⟩
    refine ⟨hp', vs1.put (by simp [setSt]; split <;> simp) (fun z t s m => ?_) (fun z t m _ => ?_) (fun m r k => live r (k.near vs1).1 (unh m r k)) (cal.mono fun m r k => (sub m r k).imp id (h0 m r)),
      live, fun m r k => (sub m r k).imp id (h0 m r)⟩
    · rcases get z t s m with ⟨rfl, rfl, rfl⟩ | ⟨n, m⟩
      · refine ⟨A1[z].2, q, fun n => absurd ey n, fun _ _ _ _ => ⟨full, fun m r k => ?_⟩⟩
        obtain ⟨r1, r2, r3⟩ := rx m r k
        exact ⟨r1, live r r2 (unx m r k), r3.mono (fun _ _ => id) (fun _ _ => id) fun l mem n => ovk l mem n⟩
      · exact ⟨s, m, fun _ => .refl s, fun e => absurd (vs.inj _ _ _ e ey) n⟩
    · rcases get z t _ m with ⟨_, h, _⟩ | ⟨n, m⟩
      · simp at h
      · exact ⟨fun _ => m, fun e => absurd (vs.inj _ _ _ e ey) n⟩
  · -- a part of something, or behind a reference
    rename_i notVar
    have okc : g.ty.plain = true ∨ i.rs.all (canKeep W.S g.rs) = true := by
      split at h
      · exact .inl ‹_›
      · split at h
        · exact .inr ‹_›
        · simp at h
    have okW : a.obj < W.base → ∀ m r, x.has m r → W.ok a.obj m r := by
      intro l m' r k
      rcases okc with pl | ck
      · exact absurd k (fx.plain (te ▸ pl))
      · have np : i.ty.plain = false := by
          cases q : i.ty.plain
          · rfl
          · exact absurd k (fx.plain q)
        obtain ⟨q, m, at_⟩ := d
        have rd : q.deep = true := deep_of at_.2 (dp np).not_flat
        have rw_ : q.w = true := wide_of at_.2 (dp np).not_flat
        replace at_ := at_.1
        have ck := List.all_eq_true.1 ck q m
        unfold World.lie at at_
        cases z : q.at_ with
        | loc y => rw [z] at at_; have := own_new vs (x := y) at_; omega
        | par p =>
          simp only [z] at at_; obtain ⟨c, v, at_, rfl⟩ := at_
          exact canKeep_ok (a := c) gd hp rfl rd rw_ ck (by rw [z]; exact at_) (by simp [z]) l (dp np).whole (rx m' r k).1
        | past p =>
          simp only [z] at at_; obtain ⟨c, v, at_, rfl⟩ := at_
          exact canKeep_ok (a := c) gd hp rfl rd rw_ ck (by rw [z]; exact at_) (by simp [z]) l (dp np).whole (rx m' r k).1
        | stat =>
          simp only [z] at at_
          simp only [canKeep, rd, rw_, z, Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at ck
          obtain ⟨⟨s, sm, sa, _⟩, _⟩ := rx m' r k
          rw [ck s sm] at sa
          exact (gd.globs _ _ _ at_).2 sa
    refine (trade_sat hp ty lv fX lX (fun l m r k => okW l m r (sX m r k)) (fun r k h => unK r k (to_hurts h)) (.inl (lies_bare (a := a) gd vs.len (fun _ _ => own_new vs) d))).mono fun _ σ' ⟨v, w, e, e1, hp', hw', lw, wo, _, live'⟩ => ?_
    have hw : ∀ m r, w.has m r → v.has m r ∨ x.has m r := fun m r k => (hw' m r k).imp id (sX m r)
    have live : ∀ r, Live G σ r → ¬ Hurts G a r → Live G (putIn σ a.obj w) r := fun r k n => live' r k fun h => n (to_hurts h)
    have e : σ.cell a.obj = some v := e
    have hp' : Heap P W G (putIn σ a.obj w) := hp'
    have e1 : σ' = putIn σ a.obj w := e1
    subst e1
    have live1 : ∀ m r, Held σ E A1 m r → Live G (putIn σ a.obj w) r := fun m r k => live r (k.near vs1).1 (unh m r k)
    -- Whoever has something afterwards had it before, or it is what was put there.
    have subs : ∀ B : Ctx, LeCtx A1 B → ∀ m r, Held (putIn σ a.obj w) E B m r → x.has m r ∨ Held σ E A1 m r := by
      rintro B l m r ⟨z, t, rs, ls, o, u, e1, e2, c, k⟩
      obtain ⟨s', e1', le'⟩ := l.2 z t _ e1
      cases s' with
      | has rs' ls' =>
        by_cases h : o = a.obj
        · subst h
          simp [putIn] at c; subst c
          exact (hw m r k).symm.imp id fun k => ⟨z, t, rs', ls', _, v, e1', e2, e, k⟩
        · simp [putIn, h] at c; exact .inr ⟨z, t, rs', ls', o, u, e1', e2, c, k⟩
      | _ => exact le'.1.elim
    have dn : ∀ B : Ctx, LeCtx A1 B → ∀ (y : Nat) (t : Ty), B[y]? = some (t, .empty) → t.owns = true → (E[y]? ≠ some a.obj → A1[y]? = some (t, .empty)) ∧ (E[y]? = some a.obj → w.owns = false) := by
      intro B l y t m z
      obtain ⟨s', m', _, k⟩ := l.2 y t _ m
      rw [k z rfl] at m'
      refine ⟨fun _ => m', fun ey => wo (vs1.done y t _ v m' z ey e) ?_⟩
      rcases ow with ow | ow | ⟨q, rfl⟩
      · exact ow
      · obtain ⟨s', m'', _, k⟩ := (l₀.trans le).2 y t _ m'
        rw [k z rfl] at m''; exact absurd m'' (ow y t ey)
      · exact absurd rfl (notVar q)
    by_cases pl : g.ty.plain = true
    · simp only [pl, ite_true, Option.some.injEq] at h; subst h
      have sub := subs _ (.refl A1)
      refine ⟨hp', vs1.put rfl (fun y t s m => ⟨s, m, fun _ => .refl s, fun ey u eu k => ?_⟩) (dn _ (.refl A1)) live1 (cal.mono fun m r k => (sub m r k).imp id (h0 m r)), live, fun m r k => (sub m r k).imp id (h0 m r)⟩
      rw [e] at eu; cases eu
      have same : ∀ m r, w.has m r → v.has m r := fun m r k => (hw m r k).elim id fun k => absurd k (fx.plain (te ▸ pl))
      cases s with
      | empty => trivial
      | gone => exact lw k
      | has rs ls =>
        exact ⟨lw k.1, fun m' r q => ⟨(k.2 m' r (same m' r q)).1, live1 m' r ⟨y, t, rs, ls, _, v, m, ey, e, same m' r q⟩, (k.2 m' r (same m' r q)).2.2⟩⟩
    · have ck := okc.resolve_left pl
      simp only [pl, ck, ite_true] at h
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
      have sub := subs _ (addTo_le g.rs gl i.rs A1)
      refine ⟨hp', vs1.put (by simp [addTo]) (fun y t s m => ?_) (dn _ (addTo_le g.rs gl i.rs A1)) live1 (cal.mono fun m r k => (sub m r k).imp id (h0 m r)), live, fun m r k => (sub m r k).imp id (h0 m r)⟩
      obtain ⟨s', m', l⟩ := (addTo_le _ _ _ _).2 y t s m
      obtain ⟨s'', m'', q⟩ := getElem?_addTo m
      rw [m'] at m''; cases m''
      refine ⟨s', m', fun _ => l.1, fun ey u eu k => ?_⟩
      rw [e] at eu; cases eu
      rcases q with ⟨qs, ks, qs', ks', rfl, rfl, q1, q2, q3, q4⟩ | ⟨rfl, q⟩
      · refine ⟨lw k.1, fun md r z => ?_⟩
        rcases hw md r z with z | z
        · obtain ⟨k1, _, k3⟩ := k.2 md r z
          exact ⟨World.dens.mono (fun _ _ => id) (fun _ _ => id) q1 k1, live1 md r ⟨y, t, qs, ks, _, v, m', ey, e, z⟩, k3.mono (fun _ _ => id) (fun _ _ => id) fun l h _ => q3 l h⟩
        · have np : i.ty.plain = false := by rw [← te]; simpa using pl
          have mem : ⟨.loc y, true, true⟩ ∈ i.rs := by
            obtain ⟨q, mem, at_⟩ := d
            have rd : q.deep = true := deep_of at_.2 (dp np).not_flat
            have rw_ : q.w = true := wide_of at_.2 (dp np).not_flat
            replace at_ := at_.1
            have bo := own_new vs₀ ey
            obtain ⟨z, zd, zw⟩ := q
            simp only at rd rw_; subst rd; subst rw_
            cases z with
            | loc y' => have := vs.inj _ _ _ at_ ey; subst this; exact mem
            | par p => obtain ⟨c, v, at_, rfl⟩ := at_; have := Good.obj (a := c) gd (.inl at_); simp only [Addr.to] at bo; omega
            | past p => obtain ⟨c, v, at_, rfl⟩ := at_; have := Good.obj (a := c) gd (.inr at_); simp only [Addr.to] at bo; omega
            | stat => have at_ : a.obj < W.ng := at_; have := gd.ngb; omega
          obtain ⟨r1, r2, r3⟩ := rx md r z
          exact ⟨World.dens.mono (fun _ _ => id) (fun _ _ => id) (q2 mem) r1, live r r2 (unx md r z), r3.mono (fun _ _ => id) (fun _ _ => id) fun l h n => q4 mem l (ovk l h n)⟩
      · cases s with
        | empty => trivial
        | gone => exact lw k
        | has qs ks => exact absurd rfl (q qs ks)

/-- The same where the place is what the value is for. -/
theorem put_here (gd : W.Good P) (hp : Heap P W G σ) {A₀ : Ctx} (vs₀ : Vars W G σ E A₀) (l₀ : LeCtx A₀ A) {deep more : Bool} {i : PI} {p : Place} {g : Given} {a : Addr} {x : Val} {B : Ctx}
    (h : put true W.S A i p g deep more = some B) (pl : PlaceOk W E G σ A₀ i a) (isVar : ∀ y, p = .var y → E[y]? = some a.obj ∧ a.way = [])
    (fx : Fits G x g.ty) (full : x.full = true) (rx : ∀ m r, x.has m r → W.near E G σ g.rs g.ls m r) (cal : Calm G fun m r => x.has m r ∨ Held σ E A₀ m r)
    (ow : x.owns = false ∨ (∀ (y : Nat) (t : Ty), E[y]? = some a.obj → A₀[y]? ≠ some (t, .empty)) ∨ ∃ y, p = .var y) :
    Sat (trade a x) σ fun _ σ' => Heap P W G σ' ∧ Vars W G σ' E B ∧ (∀ r, Live G σ r → ¬ Hurts G a r → Live G σ' r) ∧ ∀ m r, Held σ' E B m r → x.has m r ∨ Held σ E A₀ m r := by
  have te : g.ty = i.ty := by
    by_cases z : g.ty = i.ty
    · exact z
    · simp [put, z] at h
  have key := put_sat gd hp vs₀ l₀ h (fun n => pl.1.elim fun U s => ⟨U, _, s.1, s.2, n⟩) pl.2.1 pl.2.2.2.1 (w₀ := []) (by rw [to_nil]; exact pl.1) (by rw [to_nil]; exact pl.2.2.1)
    (X := x) (te ▸ fx) full (fun _ _ => id) (fun y h => ⟨(isVar y h).1, (isVar y h).2, rfl, rfl⟩) fx full rx cal ow
  rwa [to_nil] at key

/-- Who still has something when a part of variable `x` was lent does not meet it. -/
theorem lent_keeps {B : Ctx} {x : Nat} {way : List Step} {m deep : Bool} (vs : Vars W G σ E (touch true B (some x) way m deep)) {o : Nat} {U : Ty} (e : E[x]? = some o) (g : G o = some U)
    {k : Bool} {r : Addr} (h : Held σ E (touch true B (some x) way m deep) k r) (ro : r.obj = o) {z : List Bool} (p : Pre U way (r.way ++ z)) (mk : m = true ∨ k = true) : False := by
  obtain ⟨y, t, rs, ls, o', v, e1, e2, c, k'⟩ := h
  obtain ⟨o'', v', e2', _, _, c', q⟩ := vs.var y t _ e1
  rw [e2] at e2'; cases e2'; rw [c] at c'; cases c'
  obtain ⟨l, U', mem, e', lm, g', p'⟩ := (q.2 _ r k').2.2 (by rw [ro]; exact own_new vs e)
  rw [ro] at e' g'
  rw [g] at g'; cases g'
  have := touch_keeps e1 mem (vs.inj _ _ _ e' e) (by rcases mk with h | h <;> simp [h, lm])
  rw [pre_meets (p'.to z) p] at this; simp at this

/-! ## A variable is given away -/

theorem get_setSt {A : Ctx} {x y : Nat} {t : Ty} {s s' : St} (h : (setSt A x s')[y]? = some (t, s)) : (y = x ∧ s = s' ∧ ∃ q, A[y]? = some (t, q)) ∨ (y ≠ x ∧ A[y]? = some (t, s)) := by
  unfold setSt at h
  split at h
  · rename_i u q e
    by_cases k : x = y
    · subst k
      have : x < A.length := (List.getElem?_eq_some_iff.1 e).1
      simp [this] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, rfl, q, e⟩
    · rw [List.getElem?_set_ne k] at h; exact .inr ⟨fun h => k h.symm, h⟩
  · rename_i n
    refine .inr ⟨fun k => ?_, h⟩
    subst k; rw [n] at h; simp at h

theorem setSt_len {A : Ctx} {x : Nat} {s : St} : (setSt A x s).length = A.length := by
  unfold setSt; split <;> simp

theorem held_setSt {A : Ctx} {x : Nat} {m : Bool} {r : Addr} (h : Held σ E (setSt A x .empty) m r) : ∃ (y : Nat) (t : Ty) (rs : List Root) (ls : List Loan) (o : Nat) (v : Val),
    y ≠ x ∧ A[y]? = some (t, .has rs ls) ∧ E[y]? = some o ∧ σ.cell o = some v ∧ v.has m r := by
  obtain ⟨y, t, rs, ls, o, v, a, b⟩ := h
  rcases get_setSt a with ⟨_, h, _⟩ | ⟨n, a⟩
  · simp at h
  · exact ⟨y, t, rs, ls, o, v, n, a, b⟩

/-- Somebody else has what was in the variable: nobody looks there any more, and nothing with an owner is there. -/
theorem wipe_sat (gd : W.Good P) (hp : Heap P W G σ) (vs : Vars W G σ E A) {B : Ctx} (le : LeCtx A B) {x o : Nat} {t : Ty} {s : St} {V v : Val} (ax : A[x]? = some (t, s)) (ex : E[x]? = some o)
    (c : σ.cell o = some V) (same : v.owns = V.owns) :
    Sat (wipe ⟨o, []⟩ V v) σ fun _ σ' => Heap P W G σ' ∧ Vars W G σ' E (setSt (touch true B (some x) [] true true) x .empty) ∧ (∀ r, Live G σ r → (t.owns = true → r.obj ≠ o) → Live G σ' r)
      ∧ ∀ m r, Held σ' E (setSt (touch true B (some x) [] true true) x .empty) m r → Held σ E A m r := by
  have le' := le.trans (touch_le true B (some x) [] true true)
  have vs1 := vs.le le'
  obtain ⟨o', V', e', bo, g, c', _⟩ := vs.var x t s ax
  rw [ex] at e'; cases e'; rw [c] at c'; cases c'
  obtain ⟨U, g', f⟩ := hp.fits _ _ c
  rw [g] at g'; cases g'
  unfold wipe
  cases ow : v.owns with
  | false =>
    rw [ow] at same
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨hp, ⟨vs1.len.trans setSt_len.symm, vs1.inj, fun y u q m => ?_, fun y u p w m z e c' => ?_, vs1.calm.mono fun m r h => ?_⟩, fun r l _ => l, fun m r h => ?_⟩
    · rcases get_setSt m with ⟨rfl, rfl, q, m⟩ | ⟨_, m⟩
      · obtain ⟨p, w, a, b, c, d, _⟩ := vs1.var y u q m; exact ⟨p, w, a, b, c, d, trivial⟩
      · exact vs1.var y u q m
    · rcases get_setSt m with ⟨rfl, _, _⟩ | ⟨_, m⟩
      · rw [ex] at e; cases e; rw [c] at c'; cases c'; exact same.symm
      · exact vs1.done y u p w m z e c'
    · obtain ⟨y, u, rs, ls, p, w, _, h⟩ := held_setSt h; exact ⟨y, u, rs, ls, p, w, h⟩
    · obtain ⟨y, u, rs, ls, p, w, _, h⟩ := held_setSt h; exact Held.le le' ⟨y, u, rs, ls, p, w, h⟩
  | true =>
    have to : t.owns = true := by
      cases k : t.owns
      · rw [f.owns k] at same; rw [same] at ow; simp at ow
      · rfl
    obtain ⟨fh, oh, nh⟩ := hollow_ok f
    have live : ∀ r, Live G σ r → r.obj ≠ o → Live G (putIn σ o V.hollow) r := by
      rintro r ⟨w, U, q, c, k⟩ n
      exact ⟨w, U, q, by simp [putIn, n, c], k⟩
    have st : trade ⟨o, []⟩ V.hollow σ = .ok () (putIn σ o V.hollow) := by
      simp only [trade, c, Val.get, Val.set, f.like fh, ite_true]; rfl
    have hp' : Heap P W G (putIn σ o V.hollow) := putIn_heap hp c g fh
      (fun h => by rcases h with h | h
                   · have := gd.live _ (gd.keep _ h); omega
                   · have := gd.ngb; omega) (fun _ _ => oh) (fun h => by omega) fun r U k q => live r (hp.valid r U k q) fun h => by have := gd.oldK r k; omega
    have off : ∀ m r, Held σ E (touch true B (some x) [] true true) m r → r.obj ≠ o := fun m r h e =>
      lent_keeps vs1 ex g h e (z := []) (by simp [Pre]) (.inl rfl)
    have back : ∀ m r, Held (putIn σ o V.hollow) E (setSt (touch true B (some x) [] true true) x .empty) m r → Held σ E (touch true B (some x) [] true true) m r := by
      intro m r h
      obtain ⟨y, u, rs, ls, p, w, n, a, e, k, h⟩ := held_setSt h
      have : p ≠ o := fun h => n (vs.inj _ _ _ e (h ▸ ex))
      simp [putIn, this] at k
      exact ⟨y, u, rs, ls, p, w, a, e, k, h⟩
    simp only [ite_true, Sat, st]
    refine ⟨hp', vs1.put setSt_len.symm (fun y u q m => ?_) (fun y u m z => ?_) (fun m r h => live r (h.near vs1).1 (off m r h)) (vs1.calm.mono back), fun r l n => live r l (n to), fun m r h => Held.le le' (back m r h)⟩
    · rcases get_setSt m with ⟨rfl, rfl, q, m⟩ | ⟨n, m⟩
      · exact ⟨q, m, fun n => absurd ex n, fun _ _ _ _ => trivial⟩
      · exact ⟨q, m, fun _ => .refl q, fun e => absurd (vs.inj _ _ _ e ex) n⟩
    · rcases get_setSt m with ⟨rfl, _⟩ | ⟨n, m⟩
      · exact ⟨fun n => absurd ex n, fun _ => oh⟩
      · exact ⟨fun _ => m, fun e => absurd (vs.inj _ _ _ e ex) n⟩

end KuCore
