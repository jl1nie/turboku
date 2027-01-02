import KuCore.Calls
/-! # Everything that gives a value -/
namespace KuCore
variable {W : World} {E : Env} {G : Tys} {P : Prog} {σ : Mem} {A : Ctx}

/-- The value is what the rules say of it, and so is all else. -/
def GivenOk (W : World) (E : Env) (G : Tys) (g : Given) : Val → Mem → Prop := fun v σ' =>
  ∃ G', Ext G G' ∧ Heap W G' σ' ∧ Vars W G' σ' E g.A ∧ Fits G' v g.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G' g.rs m r

theorem GivenOk.here {g : Given} {v : Val} (hp : Heap W G σ) (vs : Vars W G σ E g.A) (f : Fits G v g.ty) (l : v.full = true) (r : ∀ m r, v.has m r → W.dens E G g.rs m r) :
    GivenOk W E G g v σ := ⟨G, fun _ _ => id, hp, vs, f, l, r⟩

theorem take_sat (hp : Heap W G σ) (vs : Vars W G σ E A) {strict : Bool} {x : Nat} {g : Given} (h : take strict A x = some g) :
    Sat (var E x) σ (Here σ fun v => Vars W G σ E g.A ∧ Fits G v g.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G g.rs m r) := by
  simp only [take, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨t, s⟩, e, h⟩ := h
  cases s with
  | has rs ls =>
    simp only [Option.some.injEq] at h
    subst h
    refine (var_sat hp vs e (by simp)).mono fun v σ' k => ?_
    obtain ⟨rfl, f, full, k⟩ := k
    refine ⟨rfl, vs.le ?_, f, full, fun m r q => dens_ofVal f q (k.2 m r q)⟩
    split
    · exact touch_le ..
    · split
      · exact (touch_le ..).trans (setSt_le _ _ _ fun _ _ _ => by trivial)
      · exact .refl _
  | _ => simp at h

theorem num_fits {v : Int} (t : Ty) (h : Fits G (.num v) t) : ∀ G', Fits G' (.num v) t := by
  intro G'; cases t <;> simp_all [Fits]

theorem tyAt_has {x : Nat} {t : Ty} (h : tyAt A x = some t) : ∃ rs ls, A[x]? = some (t, .has rs ls) := by
  unfold tyAt at h
  split at h
  · rename_i e; simp at h; subst h; exact ⟨_, _, e⟩
  · simp at h

theorem plain_given {t : Ty} {B : Ctx} {v : Val} (hp : Heap W G σ) (vs : Vars W G σ E A) (l : LeCtx A B) (f : Fits G v t) (full : v.full = true) (p : t.plain = true) {ls : List Loan} :
    GivenOk W E G ⟨t, [], ls, B⟩ v σ :=
  .here hp (vs.le l) f full fun _ _ k => absurd k (f.plain p)

theorem tick_ok {n : Nat} (hp : Heap W G σ) : Heap W G { σ with tick := n } := ⟨hp.fits, hp.typed, hp.none, hp.ext, hp.base, hp.live, hp.keep, hp.ok⟩
theorem tick_vs {n : Nat} (vs : Vars W G σ E A) : Vars W G { σ with tick := n } E A := ⟨vs.len, vs.inj, vs.var⟩

theorem bool_or {o : Op} (s : Bool) (b : Nat) : (if o.isCmp then Ty.bool else Ty.int s b).plain = true := by cases o.isCmp <;> rfl

theorem isVar_sat (_vs : Vars W G σ E A) (p : Place) {i : PI} (h : place P A p = some i) : Sat (addr E p) σ (fun _ _ => True) →
    Sat (addr E p) σ (fun a _ => ∀ y, p = .var y → E[y]? = some a.obj ∧ a.way = []) := by
  intro k
  cases p with
  | var x =>
    simp only [Sat, addr] at k ⊢
    cases e : E[x]? with
    | none => simp [e, broken] at k
    | some o =>
      rintro y q
      cases q; exact ⟨e, rfl⟩
  | _ => exact k.mono fun _ _ _ y q => by cases q

theorem place_le (strict : Bool) (A : Ctx) (xs : List Nat) (x : Option Nat) (way : List Step) (w d : Bool) : LeCtx A (touch strict (nums strict A xs) x way w d) :=
  (nums_le ..).trans (touch_le ..)

/-- A reference that cannot write may come from a place that can be written. -/
theorem dens_as (gd : W.Good P) {rs : List Root} {w m : Bool} {a : Addr} (h : m = true → w = true) (d : W.dens E G rs w a) : W.dens E G rs m a := by
  cases m
  · exact dens_down gd false d
  · rw [h rfl] at d; exact d

theorem lend_given (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {a : Addr} {m : Bool} {i : PI} {ls : List Loan} (ty : Typed G a i.ty) (d : W.dens E G i.rs i.w a)
    (h : m = true → i.w = true) : GivenOk W E G ⟨.ref m i.ty, ofVal (.ref m i.ty) i.rs, ls, B⟩ (.ref m a) σ := by
  have f : Fits G (.ref m a) (.ref m i.ty) := ⟨rfl, ty⟩
  exact .here hp (vs.le l) f rfl fun k r q => dens_ofVal f q (by obtain ⟨rfl, rfl⟩ := q; exact dens_as gd h d)

theorem cut_given (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {B : Ctx} (l : LeCtx A B) {a : Addr} {w m : Bool} {t : Ty} {rs : List Root} {ls : List Loan} {k n : Nat} {lo hi : Int}
    (ty : Typed G a (.arr k t)) (d : W.dens E G rs w a) (h : m = true → w = true) (nk : n ≤ k) (small : n < 2 ^ sizeBits) :
    Sat (cut m a n lo hi) σ (GivenOk W E G ⟨.slice m t, ofVal (.slice m t) rs, ls, B⟩) := by
  unfold cut
  split
  · rename_i c
    have sb := sub_skip t lo.toNat k (by omega)
    obtain ⟨U, g, s⟩ := ty.to sb
    have f : Fits G (.slice m (a.to (List.replicate lo.toNat true)) (hi - lo).toNat) (.slice m t) := ⟨rfl, U, _, g, s, by omega, by omega⟩
    exact .here hp (vs.le l) f rfl fun k r q => dens_ofVal f q (by obtain ⟨rfl, rfl⟩ := q; exact dens_to gd hp ty sb (dens_as gd h d))
  · trivial

/-- The value in a place, where nobody asks for the references in it. -/
theorem load_fill (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {t : Ty} {a : Addr} (ty : Typed G a t) {rs : List Root} {w : Bool} (d : W.dens E G rs w a)
    (h : filled A rs = true) : Sat (load a) σ (Here σ fun v => Fits G v t ∧ v.full = true) := by
  obtain ⟨v, e⟩ := dens_live gd hp vs d
  obtain ⟨U, g, f⟩ := hp.fits _ _ e
  obtain ⟨U', g', s⟩ := ty
  rw [g] at g'; cases g'
  obtain ⟨x, gx, fx⟩ := f.get s
  have full : v.full = true := by
    rcases filled_keep gd h d with k | ⟨y, t, s, ey, ay, n⟩
    · exact hp.keep _ _ k e
    · obtain ⟨o, v', e', _, _, c, k⟩ := vs.var y t s ay
      rw [ey] at e'; cases e'; rw [e] at c; cases c
      cases s with
      | empty => exact absurd rfl n
      | gone => exact k
      | has => exact k.1
  simp only [Sat, load, e, gx, get_full gx full, ite_true]
  exact ⟨rfl, fx, get_full gx full⟩

/-- The value in a place that `get` or `swap` takes. -/
theorem value_sat (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {i : PI} {a : Addr} (ty : Typed G a i.ty) (d : W.dens E G i.rs i.w a) {rs : List Root} (h : valueOf A i = some rs)
    (cw : i.ty.copy = true ∨ i.w = true) : Sat (load a) σ (Here σ fun v => Fits G v i.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G rs m r) := by
  unfold valueOf at h
  split at h
  · rename_i p
    split at h
    · exact (load_fill gd hp vs ty d ‹_›).mono fun v σ' k => ⟨k.1, k.2.1, k.2.2, fun m r q => absurd q (k.2.1.plain p)⟩
    · simp at h
  · rename_i p
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨cs, c, rfl⟩ := h
    refine (load_sat gd hp vs ty d (by simpa using p) c).mono fun v σ' k => ⟨k.1, k.2.1, k.2.2.1, fun m r q => dens_ofVal k.2.1 q ?_⟩
    have e : (i.w && m) = m := by
      rcases cw with c | c
      · simp [k.2.1.copied c q]
      · simp [c]
    exact e ▸ k.2.2.2 m r q

/-- The values are what the rules say of them. -/
def Passed (W : World) (E : Env) (G : Tys) : List (Ty × List Root × List Loan) → List Val → Prop
  | [], [] => True
  | q :: l, v :: vs => (Fits G v q.1 ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G q.2.1 m r) ∧ Passed W E G l vs
  | _, _ => False

theorem takes_sat (hp : Heap W G σ) {strict : Bool} : ∀ (xs : List Nat) (A : Ctx) (l : List (Ty × List Root × List Loan)) (B : Ctx), Vars W G σ E A → takes strict A xs = some (l, B) →
    Sat (vars E xs) σ (Here σ fun vs => Vars W G σ E B ∧ Passed W E G l vs) := by
  intro xs
  induction xs with
  | nil => intro A l B v h; simp [takes] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, v, trivial⟩
  | cons x xs ih =>
    intro A l B v h
    simp only [takes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, ⟨l', B'⟩, ht, h⟩ := h
    simp at h; obtain ⟨rfl, rfl⟩ := h
    refine sat_bind.2 ((take_sat hp v hg).mono fun w σ' k => ?_)
    obtain ⟨rfl, v1, f, full, r⟩ := k
    refine sat_bind.2 ((ih _ _ _ v1 ht).mono fun ws σ' k => ?_)
    obtain ⟨rfl, v2, ps⟩ := k
    exact ⟨rfl, v2, ⟨f, full, r⟩, ps⟩

theorem argOf_eq {a : Ty × List Root × List Loan} {x : Arg} (h : argOf A a = some x) : x.ty = a.1 ∧ x.D = a.2.1 := by
  unfold argOf at h
  split at h
  · simp at h; subst h; exact ⟨rfl, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, _, c, _, h⟩ := h
    simp at h; subst h; exact ⟨rfl, rfl⟩

theorem argsOf_get : ∀ (l : List (Ty × List Root × List Loan)) (args : List Arg) (vs : List Val), argsOf A l = some args → Passed W E G l vs →
    vs.length = args.length ∧ ∀ (i : Nat) (v : Val), vs[i]? = some v → ∃ x, args[i]? = some x ∧ Fits G v x.ty ∧ v.full = true ∧ ∀ m r, v.has m r → W.dens E G x.D m r := by
  intro l
  induction l with
  | nil =>
    intro args vs h p
    simp [argsOf] at h; subst h
    cases vs with
    | nil => simp
    | cons => exact p.elim
  | cons q l ih =>
    intro args vs h p
    simp only [argsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, xs, hs, h⟩ := h
    simp at h; subst h
    obtain ⟨t, d⟩ := argOf_eq hx
    cases vs with
    | nil => exact p.elim
    | cons v vs =>
      obtain ⟨len, k⟩ := ih xs vs hs p.2
      refine ⟨by simp [len], fun i w e => ?_⟩
      cases i with
      | zero => simp at e; subst e; exact ⟨x, by simp, by rw [t, d]; exact p.1⟩
      | succ i => simpa using k i w (by simpa using e)

theorem call_sat {call : Nat → List Val → M Val} (hc : CallOk P call) (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {f : Nat} {F : Fn} (hf : P.fns[f]? = some F)
    {l : List (Ty × List Root × List Loan)} {ws : List Val} (ps : Passed W E G l ws) {g : Given} (h : callOf W.S A F l = some g) : Sat (call f ws) σ (GivenOk W E G g) := by
  simp only [callOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨args, ha, h⟩ := h
  split at h
  · rename_i c
    simp at h; subst h
    obtain ⟨c1, c2, c3⟩ := c
    have ck : Checked W (after args A) F args := by
      refine ⟨c1, fun x m => List.all_eq_true.1 c2 x m, fun x m st => ?_, fun x m st => after_mem args A x m st⟩
      have := List.all_eq_true.1 c3 x m
      simp only [st, Bool.not_true, Bool.false_or] at this
      exact fun r m' => List.all_eq_true.1 this r m'
    have vs1 := vs.le (after_le args A)
    obtain ⟨len, get⟩ := argsOf_get l args ws ha ps
    have en : Entry (W.inner E G σ args (after args A) F) G σ F ws := by
      refine ⟨⟨rfl, rfl, rfl⟩, inner_heap hp vs1 F args, by rw [len, ← c1]; simp, fun i v t e pt => ?_⟩
      obtain ⟨x, ex, fx, full, r⟩ := get i v e
      rw [ck.ty ex] at pt; cases pt
      exact ⟨fx, full, fun m q k => ⟨x, ex, r m q k, fun d => fx.flat d k⟩⟩
    refine (hc f F _ G σ ws hf (inner_good gd hp vs1 ck) en).mono fun v σ' k => ?_
    obtain ⟨G', ex, hp', fv, full, r⟩ := k
    obtain ⟨hp'', vs'⟩ := inner_back hp vs1 ex hp'
    refine ⟨G', ex, hp'', vs', fv, full, fun m q k => dens_ofVal fv k ?_⟩
    rcases r m q k with ⟨p, src, pq⟩ | lt
    · have key : ∃ x, args[p]? = some x ∧ W.dens E G (x.D ++ x.B) m q := by
        rcases pq with ⟨x, e, d, _⟩ | ⟨x, e, d, _⟩
        · exact ⟨x, e, dens_append.2 (.inl d)⟩
        · exact ⟨x, e, dens_append.2 (.inr d)⟩
      obtain ⟨x, e, d⟩ := key
      refine World.dens.mono (fun _ _ => id) ex (fun z mem => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, ?_, mem⟩)) d
      refine List.mem_map.2 ⟨(x, p), List.mem_filter.2 ⟨?_, by simpa using src⟩, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]; exact e
    · exact ⟨⟨.stat, true⟩, List.mem_cons_self, lt, by simp⟩
  · simp at h

theorem exp_sat {call : Nat → List Val → M Val} (hc : CallOk P call) (inp : Nat → Int) (gd : W.Good P) (hp : Heap W G σ) (vs : Vars W G σ E A) {strict : Bool} (e : Exp)
    {g : Given} (h : exp strict W.S P A e = some g) : Sat (eval inp call E e) σ (GivenOk W E G g) := by
  cases e with
  | lit t n =>
    simp only [exp] at h
    split at h
    · split at h
      · simp at h; subst h; exact plain_given hp vs (.refl _) (by simpa [Fits]) rfl rfl
      · simp at h
    · split at h
      · simp at h; subst h; exact plain_given hp vs (.refl _) (by simpa [Fits]) rfl rfl
      · simp at h
    · simp at h
  | unit => simp [exp] at h; subst h; exact plain_given hp vs (.refl _) (by simp [Fits]) rfl rfl
  | ask t =>
    simp only [exp] at h
    split at h
    · simp at h; subst h
      exact plain_given (tick_ok hp) (tick_vs vs) (.refl _) (by simp [Fits, wrap_in]) rfl rfl
    · simp at h
  | start t =>
    simp only [exp] at h
    split at h
    · rename_i st
      simp at h; subst h
      have k := startV_ok (G := G) inp t σ.tick st
      exact .here (tick_ok hp) (tick_vs vs) k.1 k.2.1 fun m r q => absurd q (k.2.2 m r)
    · simp at h
  | op s b o x y =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, tx, u, ty, h⟩ := h
    obtain ⟨rs, ls, ax⟩ := tyAt_has tx
    obtain ⟨rs', ls', ay⟩ := tyAt_has ty
    have res : g = ⟨if o.isCmp then .bool else .int s b, [], [], nums strict A [x, y]⟩ ∧ (t = .bool ∨ ∃ s b, t = .int s b) ∧ (u = .bool ∨ ∃ s b, u = .int s b) := by
      split at h
      · rename_i c
        simp at h
        refine ⟨h.symm, .inr ⟨_, _, c.1⟩, ?_⟩
        rcases c.2 with c' | c'
        · exact .inr ⟨_, _, c'.trans c.1⟩
        · exact .inr ⟨_, _, c'.1⟩
      · split at h
        · rename_i c; simp at h; exact ⟨h.symm, .inl c.1, .inl c.2.1⟩
        · simp at h
    obtain ⟨rfl, it, iu⟩ := res
    refine sat_bind.2 ((num_sat hp vs ax it).mono fun m σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    refine sat_bind.2 ((num_sat hp vs ay iu).mono fun n σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    exact plain_given hp vs (nums_le ..) (eval_fits ..) rfl (bool_or ..)
  | conv t x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, tx, h⟩ := h
    obtain ⟨rs, ls, ax⟩ := tyAt_has tx
    have res : ∃ s b, t = .int s b ∧ g = ⟨t, [], [], nums strict A [x]⟩ ∧ (u = .bool ∨ ∃ s b, u = .int s b) := by
      split at h
      · simp at h; exact ⟨_, _, rfl, h.symm, .inr ⟨_, _, rfl⟩⟩
      · simp at h; exact ⟨_, _, rfl, h.symm, .inl rfl⟩
      · simp at h
    obtain ⟨s, b, rfl, rfl, iu⟩ := res
    refine sat_bind.2 ((num_sat hp vs ax iu).mono fun m σ' k => ?_)
    obtain ⟨rfl, _⟩ := k
    exact plain_given hp vs (nums_le ..) (by simp [Fits, wrap_in]) rfl rfl
  | get p =>
    simp only [exp] at h
    split at h
    · rename_i x
      have := take_sat hp vs h
      unfold var at this
      show Sat (addr E (.var x) >>= load) σ _
      refine sat_bind.2 ?_
      cases e : E[x]? with
      | none => simp only [e] at this; exact this.elim
      | some o =>
        simp only [e] at this
        simp only [addr, e]
        refine sat_pure.2 ?_
        refine Sat.mono this fun v σ' k => ?_
        obtain ⟨rfl, a, b, c, d⟩ := k
        exact .here hp a b c d
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, pi, rs, vo, h⟩ := h
      refine sat_bind.2 ((addr_sat gd hp vs _ i pi).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d⟩ := k
      have cw : i.ty.copy = true ∨ i.w = true := by
        split at h
        · rename_i c; simp at c; exact c.imp id (·.1)
        · split at h
          · split at h
            · rename_i c; simp only [Bool.and_eq_true] at c; exact .inr c.1
            · simp at h
          · simp at h
      refine (value_sat gd hp vs ty d vo cw).mono fun v σ' k => ?_
      obtain ⟨rfl, f, full, r⟩ := k
      split at h
      · simp at h; subst h; exact .here hp (vs.le (place_le ..)) f full r
      · split at h
        · split at h
          · simp at h; subst h
            exact .here hp (vs.le ((touch_le ..).trans (setSt_le _ _ _ fun _ _ _ => by trivial))) f full r
          · simp at h
        · simp at h
  | swap p x =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g1, t1, i, pi, rs, vo, B, pu, h⟩ := h
    simp at h; subst h
    refine sat_bind.2 ((take_sat hp vs t1).mono fun v σ' k => ?_)
    obtain ⟨rfl, vs1, f, full, r⟩ := k
    have pl := addr_sat gd hp vs1 p i pi
    refine sat_bind.2 ((pl.and (isVar_sat vs1 p pi (pl.mono fun _ _ _ => trivial))).mono fun a σ' k => ?_)
    obtain ⟨⟨rfl, ty, d⟩, iv⟩ := k
    have iw : i.w = true := by
      cases k : i.w
      · simp [put, k] at pu
      · rfl
    refine sat_bind.2 ((value_sat gd hp vs1 ty d vo (.inr iw)).mono fun old σ' k => ?_)
    obtain ⟨rfl, f', full', r'⟩ := k
    refine sat_bind.2 ((put_sat gd hp (vs1.le (nums_le strict p.nums _)) pu ty d iv f full r).mono fun _ σ' k => ?_)
    exact .here k.1 k.2 f' full' r'
  | lend m p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    · rename_i c
      simp at h; subst h
      refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d⟩ := k
      exact lend_given gd hp vs (place_le ..) ty d fun q => by simpa [q] using c
  | cutA m p n lo hi =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    split at h
    · rename_i k t q
      split at h
      · rename_i c'
        simp at h; subst h
        obtain ⟨rfl, small⟩ := c'
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
        obtain ⟨rfl, ty, d⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs c.1.2).mono fun l σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        refine sat_bind.2 ((isInt_sat hp vs c.2).mono fun u σ' k => ?_)
        obtain ⟨rfl, _⟩ := k
        rw [q] at ty
        exact cut_given gd hp vs (place_le ..) ty d (fun q => by simpa [q] using c.1.1) (Nat.le_refl _) small
      · simp at h
    · simp at h
  | cutS m p lo hi =>
    simp only [exp, exp.sliceAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, ⟨j, pj, hi'⟩, h⟩ := h
    split at h
    · simp at h
    rename_i c
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at c
    split at hi'
    · rename_i m' t q
      simp only [Option.bind_eq_some_iff] at hi'
      obtain ⟨rs, co, hi'⟩ := hi'
      simp at hi' h; subst hi'; subst h
      refine sat_bind.2 ((addr_sat gd hp vs p j pj).mono fun a σ' k => ?_)
      obtain ⟨rfl, ty, d⟩ := k
      refine sat_bind.2 ((load_sat gd hp vs ty d (by simp [q, Ty.plain]) co).mono fun v σ' k => ?_)
      obtain ⟨rfl, f, full, r⟩ := k
      refine sat_bind.2 ((isInt_sat hp vs c.1.2).mono fun l σ' k => ?_)
      obtain ⟨rfl, _⟩ := k
      refine sat_bind.2 ((isInt_sat hp vs c.2).mono fun u σ' k => ?_)
      obtain ⟨rfl, _⟩ := k
      rw [q] at f
      cases v <;> simp [Fits, Val.full] at f full
      · rename_i k' b n
        obtain ⟨rfl, U, g, k, s, nk, small⟩ := f
        have d' : W.dens E G (ofPlace (.arr k t) rs) (j.w && k') b := dens_ofPlace ⟨U, g, s⟩ (r _ b ⟨rfl, rfl⟩)
        exact cut_given gd hp vs (place_le ..) ⟨U, g, s⟩ d' (fun q => by simpa [q] using c.1.1) nk small
      · simp only
        split
        · exact .here hp (vs.le (place_le ..)) (by simp [Fits]) rfl (by simp [Val.has])
        · trivial
    · simp at hi'
  | len p =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, pi, h⟩ := h
    split at h
    · rename_i m t q
      split at h
      · rename_i fl
        simp at h; subst h
        refine sat_bind.2 ((addr_sat gd hp vs p i pi).mono fun a σ' k => ?_)
        obtain ⟨rfl, ty, d⟩ := k
        refine sat_bind.2 ((load_fill gd hp vs ty d fl).mono fun v σ' k => ?_)
        obtain ⟨rfl, f, full⟩ := k
        rw [q] at f
        cases v <;> simp [Fits, Val.full] at f full
        · rename_i b n
          obtain ⟨_, U, g, k, s, nk, small⟩ := f
          exact plain_given hp vs (place_le ..) (by simp [Fits, InRange, half]; have := small; simp only [sizeBits] at *; omega) rfl rfl
        · exact plain_given hp vs (place_le ..) (by simp [Fits, InRange, half, sizeBits]) rfl rfl
      · simp at h
    · simp at h
  | mk x y =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    simp at h; subst h
    refine sat_bind.2 ((take_sat hp vs ha).mono fun v σ' k => ?_)
    obtain ⟨rfl, vs1, f1, l1, r1⟩ := k
    refine sat_bind.2 ((take_sat hp vs1 hb).mono fun w σ' k => ?_)
    obtain ⟨rfl, vs2, f2, l2, r2⟩ := k
    have f : Fits G (.pair v w) (.pair a.ty b.ty) := ⟨f1, f2⟩
    refine .here hp vs2 f (by simp [Val.full, l1, l2]) fun m r q => dens_ofVal f q (dens_append.2 ?_)
    exact q.elim (fun q => .inl (r1 m r q)) fun q => .inr (r2 m r q)
  | call f xs =>
    simp only [exp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, hf, ⟨l, B⟩, ht, h⟩ := h
    refine sat_bind.2 ((takes_sat hp xs A l B vs ht).mono fun ws σ' k => ?_)
    obtain ⟨rfl, vs1, ps⟩ := k
    exact call_sat hc gd hp vs1 hf ps h

end KuCore
