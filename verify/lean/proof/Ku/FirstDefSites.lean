import Ku.FirstDef

/-! # Each `def_` of an accepted program has its site, where `defFit` says yes -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

/-- What is so from the first event on is so behind an event that gives names new slots. -/
theorem env_entry {p : Loaded} {C : Cert} {G : Calls} (a : accepts p C = true)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    {k i : Nat} (r : Reached p C k i) {g : Call} {ρ ρ' : Env} (env : EnvStep (Ku.Event.Revised.binds (mev p C k i).what) ρ ρ') (h : G.entry k g ρ) : G.entry k g ρ' :=
  env_ (pr_fn (fun_ok a r.fun_).1) (fun x hx => env.same x fun hb => hx (binds_mine (ev_at r.lt) hb)) h

theorem def_sites {p : Loaded} {C : Cert} {G : Calls} (a : accepts p C = true) (clean : CleanOk p C G)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ x how ps, (mev p C k i).what = .def_ x how ps → defFit p C k i x how ps = true) :
    EventSites (B p C G) (pr p C) .def_ (DefSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,how,ps,hw⟩ : ∃ x how ps, (mev p C k i).what = .def_ x how ps := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,_,rfl⟩
  have f := fit k i h.r x how ps hw
  simp only [defFit,defConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.isEmpty_iff] at f
  obtain ⟨make,addr,shape,parts,stl,⟨⟨okParts,okPre⟩,okGot⟩,scalar,arena,mark,loans,slot,marks,lens,nums,nums',okClean⟩ := f
  have rules : DeadCorePartsRules (S p) (cx p C k) k (defExtra p C k i) (defPtr (cx p C k) x) ρ (dead C k i) ps
      (makeTypes (S p) ((cx p C k).f.types.getD x .void) how ps) (start C k i) [] := parts_fit h.bound parts
  obtain ⟨ν,h1,h2,h3⟩ := counts_of h.core lens
  have ord : defOrdinary how := by cases how <;> first | trivial | cases make
  have w' := way k i h.r (by simp [hw])
  have world : g.S.ty k x = handTy (cx p C k) x := by rw [h.lives.world]; rfl
  -- What the value is that comes out of the parts.
  have value : ∀ vs v s, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v → ∃ g1, Grown g g1 ∧ AtCore (cx p C k) g1 ρ s (defPre p C k i x ps).2.f ∧
      Live (S p) g1 k ρ s (dead C k i) ∧ Fits g1.S false g1.T v ((cx p C k).f.types.getD x .void) ∧
      Said g1 ρ s v ((cx p C k).f.types.getD x .void) (defPre p C k i x ps).1.v ∧ (defPre p C k i x ps).1.v.has = .full ∧
      ScalarReady ((cx p C k).f.types.getD x .void) v := by
    intro vs v s hm hb
    have prep := defPrepare_merge_checked (c := cx p C k) addr okPre
    have shape' : makeShapeExtended g.S k ((cx p C k).f.types.getD x .void) how ps = true := by rw [h.lives.world]; exact shape
    have ready := (shape_make_extended_ready ord shape').2 vs (makes_length hm)
    have run := def_parts_core rules (l := []) rfl h.core h.lives (by simp [Carried]) (partsOkB_use okParts)
    rw [hm] at run
    obtain ⟨g1,gr,ha,hl,lt,lg,hc⟩ := run
    have sw : g1.S = g.S := by obtain ⟨_,rfl,_⟩ := gr; rfl
    have build := make_ready (all := (defParts p C k i x ps).2.f.marks.map (·.var)) (makeReady_grown gr ready) (by rw [h.lives.world]; exact lt) lg
      (by rw [h.lives.world]; simpa only [List.nil_append] using hc)
    rw [hb] at build
    obtain ⟨b1,b2,b3⟩ := build
    refine ⟨g1,gr,?_,hl,b1,?_,?_,scalar_ready_from_def_source h.lives.settled (scalarFit_use h.core.typ scalar) ready hm hb⟩
    · rw [show (defPre p C k i x ps).2.f = _ from prep.1]; exact ha
    · rw [show (defPre p C k i x ps).1 = _ from prep.2]; exact b2
    · rw [show (defPre p C k i x ps).1 = _ from prep.2]; exact b3
  have bland : ∀ vs v s, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v → Bland s v := by
    intro vs v s hm hb
    obtain ⟨g1,gr,ha,hl,f1,f2,f3,_⟩ := value vs v s hm hb
    exact bland_of ha.typ (near k g1 ρ (G.grow gr h.ent)) f1 f2 f3 mark loans
  have numbers : ∀ {g0 g' ρ' vs v s s' now}, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v → ValSet g0 g' ρ ρ' s s' x v →
      numsEither (cx p C k) (fact C k i).nums (roomOf (cx p C k) (bound C k i) (start C k i)) x how ps now = true → ∃ ν, numOf ρ' s' ν ∧ Num.Holds now ν := by
    intro g0 g' ρ' vs v s s' now hm hb set check
    obtain ⟨g1,_,_,_,f1,_,_,f4⟩ := value vs v s hm hb
    have same := makes_kept stl (fun _ _ => h.lives.var_bound) hm
    have typed : ∀ y o b, ρ.lookup y = some o → st.objs[o]? = some b → b.live = true → b.val = .none ∨ Fits g.S false g.T b.val ((cx p C k).f.types.getD y .void) := by
      intro y o b ho hb hl
      rw [← (h.core.typ.vars y o ho).1]; exact h.core.typ.typed.fits o b hb
    have key : ∀ was, Num.Holds was ν → numsFit (cx p C k) was (roomOf (cx p C k) (bound C k i) (start C k i)) x how ps now = true → ∃ ν, numOf ρ' s' ν ∧ Num.Holds now ν := by
     intro was h2 check
     refine nums_set set (same.nums h1) h2 f4 f1 (fun K z hc => stored_of hm hb f1 typed h1 h2 (fun q n a s' u h3 h4 h5 => room_use h.bound (w := start C k i) h.core h3 h4 h5) ?_ hc) check
     rintro e rfl rfl n s1 he
     have pf : numFit (cx p C k) (start C k i).f (bound C k i) e = true := by
       simp only [makeTypes,partsFit,partFit,Bool.and_eq_true] at parts; exact parts.1.1.2
     have old : (start C k i).f.old = false := by
       simp only [makeTypes,partsFit,partFit,Bool.and_eq_true,Bool.not_eq_true'] at parts; exact parts.1.1.1
     have ok : Ok (cx p C k) (num e (cx p C k) (start C k i)).2 := by
       have := (partsOkB_use okParts).1
       rw [part_num_judge] at this; exact this
     rcases (num_ready h.core.tab h.core.typ h.lives.settled (num_fit h.core h.bound e pf).1 (num_ready_all old e) h.core.cov ok).2 with e1 | ⟨m,s2,_,e1,hn⟩
     · rw [e1] at he; cases he
     · rw [e1] at he; cases he; exact hn ν h1 h3
    rcases (Bool.or_eq_true _ _).mp check with e | e
    · exact key _ h2 e
    · exact key _ (lose_right h2) e
  have setter : ∀ {vs v s s' ρ'}, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v → Base.set s ρ x v = .ok (s',ρ') → ∃ g0 g', ValSet g0 g' ρ ρ' s s' x v := by
    intro vs v s s' ρ' hm hb hs
    obtain ⟨g1,gr,ha,hl,_⟩ := value vs v s hm hb
    have b := bland vs v s hm hb
    cases ho : ρ.lookup x with
    | some o =>
      have e : ρ' = ρ := by
        simp only [Base.set,ho,bind] at hs
        obtain ⟨_,_,hs⟩ := Got.bind_ok hs
        obtain ⟨_,_,hs⟩ := Got.bind_ok hs
        cases hs; rfl
      subst e
      exact ⟨_,_,val_old hl b (by rw [ha.typ.D,(ha.typ.vars x o ho).1]; exact arena) ho hs⟩
    | none =>
      simp only [Base.set,ho] at hs; cases hs
      exact ⟨_,_,val_new hl b⟩
  exact ⟨_,⟨.ordinaryDef {
    toSiteBind := ⟨siteStep a h.r,fun _ ht y hy => dead_edges' (G := G) a h.r (by simp [hw,noBegin]) _ ht y hy,
        way_guard w',way_selected w'⟩,
    x, how, ps, hw, hj := hw, ordinary := ord, world, metaReady := addr, shape, rules, okParts := partsOkB_use okParts, prepare := okPre
    scalarSource := by rw [world]; exact scalarFit_use h.core.typ scalar
    assign := fun g' vs v s gr hm hb ha hl => by
      have b := bland vs v s hm hb
      have cov := ha.cov
      refine ⟨(near k g' ρ (G.grow gr h.ent)).entry,.inl arena,fun ho => ?_,fun s' hs => ?_⟩
      · have set := val_new (k := k) (x := x) hl b
        exact ⟨marks_val set cov marks,numbers hm hb set nums⟩
      · obtain ⟨o,ho⟩ : ∃ o, ρ.lookup x = some o := by
          cases ho : ρ.lookup x with
          | some o => exact ⟨o,rfl⟩
          | none => simp only [Base.set,ho] at hs; cases hs
        have set := val_old hl b (by rw [ha.typ.D,(ha.typ.vars x o ho).1]; exact arena) ho hs
        exact ⟨marks_val set cov marks,numbers hm hb set nums⟩
    check := slot, okGets := okGot
    numbers := fun vs s v s' ρ' hm hb hs => by
      obtain ⟨_,_,set⟩ := setter hm hb hs
      exact numbers hm hb set nums'
    okClean
    clean := fun g' s ρ' gr env => clean rest h.ih h.also k i ρ' s g' _ h.r (env_entry a env_ h.r env (G.grow gr h.ent)) }⟩⟩

end Ku.First
