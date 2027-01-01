import Ku.EventFindCore
import Ku.EventOpenCached
import Ku.EventOpenHead
import Ku.EventOpenReadFact
import Ku.EventPastOpenCached
import Ku.FOpen

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem openPartsFrom_names (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked names acc c w).1.2.map Prod.fst =
      acc.2.map Prod.fst ++ names.map Prod.fst := by
  induction names generalizing acc w with
  | nil => simp [openPartsFrom_nil]
  | cons x xs ih =>
    obtain ⟨x,p⟩ := x
    rw [openPartsFrom_cons]
    simp only [ih,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rfl

theorem openPartsFrom_took (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (names : List (Nat × Part)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked names acc c w).1.1 =
      (acc.1 || names.any (fun x => tookPart x.2)) := by
  induction names generalizing acc w with
  | nil => simp [openPartsFrom_nil]
  | cons x xs ih =>
    obtain ⟨x,p⟩ := x
    rw [openPartsFrom_cons]
    simp only [ih,List.any_cons,Bool.or_assoc]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem open_start_ready_uncached_core {P : Place → Prop} {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {p : Place} {t : Ty} {b : Bool}
    (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c (there p false c w).2)
    (uncached : knownE st p = none) :
    OpenStartReady pr g k ρ st p (there p false c w).1 t b := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  unfold OpenStartReady
  rw [uncached]
  change st.place ρ p = .stop ∨ _
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · exact .inl stop
  · exact .inr ⟨a,s,same,place,fnd,open_right_place place⟩

theorem event_open_single_num_core {P : Place → Prop} {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {p q : Place} {lo hi : Int} {t source : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ p [(x,.num (.cut lo hi (.at_ q)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : P p) (type : ReadType (M.cx k) g ρ p t b)
    (okThere : Ok (M.cx k) (there p false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st p (there p false (M.cx k) (reset w i)).1 t b)
    (known : ∀ a s, st.find ρ (knownE st p) p = .ok (a,s) →
      OpenKnownRead g ρ s p a q (there q true (M.cx k) (there p false (M.cx k) (reset w i)).2).1 source)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st p) p = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)) = .ok (v,s') →
      AssignDeadRule (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2
        x v {} (M.dead k i))
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))).2)
    (clean : ∀ g' s ρ', CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_single_num_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live hT hP type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  change Safe (do St.right pr ρ k p a; let (v,s') ← (Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a)); let (s'',r) ← Base.set s' ρ x v; doneE rest k e s'' r) _
  rw [right]
  change Safe (((Part.num (.cut lo hi (.at_ q))).make s ρ (some (p,a))).bind fun (v,s') =>
    (Base.set s' ρ x v).bind fun (s'',r) => doneE rest k e s'' r) _
  have ht : (handTy (M.cx k) x).int = true ∨ handTy (M.cx k) x = .bool := world ▸ scalar
  have hpart := open_named_num_core (lo := lo) (hi := hi) ha hl (known a s hp) numTy
    (Or.imp_right Or.inl ht) okPart
  refine Safe.bind hpart fun (v,s') hmk ⟨ha',hl',said,fit,⟨z,hz⟩⟩ => ?_
  have stored : openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))) =
      (gets x {} (M.cx k) (openSinglePart (M.cx k) (reset w i) p (.num (.cut lo hi (.at_ q)))).2).2 := by
    unfold openSingleStored openSinglePart
    dsimp only
    rw [open_num_got]
  have ready : ScalarReady (g.S.ty k x) v := hz.symm ▸ scalar_ready_int _
  have hs := assign_core ha' hl' (world.symm ▸ fit) ready world said rfl
    (assign a s v s' hp hmk) (stored ▸ okGets)
  refine Safe.bind hs fun (s'',ρ') _ ⟨g',hg,_,hat,hlt⟩ => ?_
  have after := open_single_judge (w := w) (e := e) hj gone plain rfl
  exact done_core_live_dead (w := w) (i := i) (mid := openSingleStored (M.cx k) (reset w i) p x (.num (.cut lo hi (.at_ q))))
    hg (congrArg W.f stored.symm ▸ hat) hlt okClean (clean g' s'' ρ')
    (congrArg W.f after.symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro r hr; rw [hw] at hr; cases hr)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual unprojected root has exactly the canonical Found. -/
theorem root_there_found {c : Cx} {r : Root} {w : W}
    (ok : Ok c (there ⟨r,[]⟩ false c w).2) :
    (there ⟨r,[]⟩ false c w).1 = rootFound c r := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[]⟩ false)
      fun r' _ => r' = rootFound c r := by
    unfold there
    have hf : Tri c (fun w' => w'.f = w.f) (find ⟨r,[]⟩ false)
        fun r' z => z.f = w.f ∧ r' = rootFound c r := by
      unfold find
      refine by_seq begun_f fun _ => by_read ?_
      simp only [stepsOn]
      refine by_pure ?_
      exact by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h,rfl⟩
    refine tri_bind hf fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := r' = rootFound c r) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem tri_find_cached_root_step_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {f : Fact} {r : Root} {s : Step} {u : Ty}
    (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (noTo : s ≠ .to) (hs : stepTy g.S.D (rootTy c r, false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (find ⟨r,[s]⟩ true)
      fun r' w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
  unfold find
  refine by_seq begun_f fun _ => by_read ?_
  change Tri c (fun w => w.f = f)
    (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s] >>= fun r' =>
      (r'.at_.forM fun l => touch l.loc) >>= fun _ => pure r')
    _
  have hstep : Tri c (fun w => w.f = f) (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s])
      fun r' w => w.f = f ∧ Both g ρ st a s r' u false := by
    simp only [stepsOn]
    exact tri_bind (step_on_no_to ht hb hc root hs hi noTo (fun i n he _ => hk i n he)) fun r' =>
      tri_pure fun _ h => h
  refine tri_bind hstep fun r' => ?_
  refine tri_bind (Q := fun _ w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u)
    (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h =>
      forM_touch.post fun _ _ h' => ⟨h'.1,?_⟩) fun _ =>
      tri_pure fun _ h => h
  unfold OpenKnownRead
  rw [cached_root_find]
  rcases h.resolve_left (fun ⟨l,h1,h2⟩ => h2 (ht.hot _ (h'.2 l h1))) [] with stop | ⟨a',st',same,eq,hf⟩
  · exact Or.inl stop
  · exact Or.inr ⟨a',st',same,eq,hf⟩

theorem open_known_root_step_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {s : Step} {u : Ty}
    (h : AtCore c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (noTo : s ≠ .to) (hs : stepTy g.S.D (rootTy c r,false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l))
    (ok : Ok c (there ⟨r,[s]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ (there ⟨r,[s]⟩ true c w).1 u := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[s]⟩ true)
      fun r' _ => OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
    unfold there
    refine tri_bind (tri_find_cached_root_step_core h.typ h.tab h.cov root noTo hs hi hk) fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

/-- For a named variant field of a cached unprojected root, the tag
premise of E is derived from the actual singleton Asked fact. -/
theorem open_known_root_variant_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {i n : Nat} {v : List Loc} {u : Ty}
    (h : AtCore c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (hs : stepTy g.S.D (rootTy c r,false) (.in_ i n none) = some (u,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[i],v))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (ok : Ok c (there ⟨r,[.in_ i n none]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[.in_ i n none]⟩
      (there ⟨r,[.in_ i n none]⟩ true c w).1 u := by
  refine open_known_root_step_core h root (by simp) hs (by simp) ?_ ok
  intro j m eq
  cases eq
  exact cached_single_tag_core h fact cache

/-- A root-shaped cached question agrees with the actual root read.
No equality between the cache and its read is assumed. -/
theorem open_start_ready_cached_root_core {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {r : Root} {a : Base.At} {tags : List Nat} {t : Ty}
    (h : AtCore c g ρ st w.f)
    (ty : ReadType c g ρ ⟨r,[]⟩ t false)
    (ok : Ok c (there ⟨r,[]⟩ false c w).2)
    (fact : w.f.asked = some (⟨r,[]⟩,tags,[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none) :
    OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false c w).1 t false := by
  have obj := cached_root_object_core h fact cache
  have place : st.place ρ ⟨r,[]⟩ = .ok (a,st) := by
    obtain ⟨o,way,s,since⟩ := a
    obtain ⟨rfl,rfl,rfl⟩ := shape
    cases r with
    | var x => simp [St.place,Env.obj,obj,St.at_,bind,Got.bind]
    | glob n =>
      change o = n at obj
      subst n
      rfl
  have known : st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,st) := by
    simp [knownE,cache,St.find,St.at_]
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := (tri_there_no_to h.tab h.typ hr hp (by simp) hi).spec w h.cov ok
  rcases found with stop | ⟨a',s,same,read,fnd⟩
  · rw [place] at stop
    cases stop
  · rw [place] at read
    cases read
    exact Or.inr ⟨a,st,same,known,fnd,open_right_place place⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

theorem gets_empty_num_fact {c : Cx} {w : W} {x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false) :
    (gets x {} c w).2.f = plainNumGet c x w.f := by
  have empty' : (w.f.vs[x]?.getD {}).has = .none := by simpa using empty
  have s1 : shares c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).1
    simpa [handTy] using h
  have s2 : views c.D (c.f.types[x]?.getD .void) = false := by
    have h := (Bool.or_eq_false_iff.mp scalar).2
    simpa [handTy] using h
  have hclear : (clears x (handTy c x) {} c w).2 = w := by
    unfold clears vf
    simp [bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
      empty', pure,ReaderT.pure,StateT.pure]
  unfold gets
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,ty,fit,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure]
  rw [fit_default_got]
  generalize hcl : clears x (handTy c x) {} c w = out
  obtain ⟨v,s⟩ := out
  have se : s = w := by rw [hcl] at hclear; exact hclear
  subst s
  unfold knows loses plainNumGet
  simp [upd,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift,ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,scalar,s1,s2,List.forM]
  cases w.f.asked <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_find_variant_root_fact {c : Cx} {r : Root} {tag field : Nat} {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (find ⟨r,[.in_ tag field none]⟩ true)
      fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field := by
  unfold find begun
  have beg : Tri c (fun w => w.f = f ∧ w.now = now)
      (match r with | .var x => if ([Step.in_ tag field none]).isEmpty then pure () else usable x | _ => pure ())
      fun _ w => w.f = f ∧ w.now = now := by
    cases r
    · exact tri_usable.post fun _ _ h => h.1
    · exact tri_pure fun _ h => h
  refine by_seq beg fun _ => by_read ?_
  have stepJ : Tri c (fun w => w.f = f ∧ w.now = now)
      (stepsOn ⟨r,[.in_ tag field none]⟩ true 0 (rootFound c r) [.in_ tag field none])
      fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field := by
    simp only [stepsOn]
    refine tri_bind (Q := fun r' w => w.f = f ∧ w.now = now ∧ r' = variantRootFound c r tag field) ?_
      fun r' => tri_pure fun _ h => h
    unfold stepOn
    refine by_read (by_get fun w0 => ?_)
    simp only [Option.isSome_none, Bool.false_eq_true,ite_false]
    split
    all_goals split
    all_goals first | exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim | exact tri_pure fun w h => ⟨h.2.1,h.2.2,rfl⟩
  refine tri_bind stepJ fun r' => ?_
  have keep : Tri c (fun w => w.f = f ∧ w.now = now)
      (r'.at_.forM fun l => touch l.loc) fun _ w => w.f = f ∧ w.now = now :=
    (tri_forM (Z := fun _ => True) fun _ _ =>
      tri_touch_fact_now.post fun _ _ h => ⟨h,trivial⟩).post fun _ _ h => h.1
  have tail : Tri c (fun w => w.f = f ∧ w.now = now)
      ((r'.at_.forM fun l => touch l.loc) >>= fun _ => pure r')
      fun _ w => w.f = f ∧ w.now = now := by_seq keep fun _ => tri_pure fun _ h => h
  exact (tri_pull (P := fun w => w.f = f ∧ w.now = now) (p := r' = variantRootFound c r tag field) tail
    (fun hr => by_seq keep fun _ => tri_pure fun _ h => ⟨h.1,h.2,hr⟩)).pre
    fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem variantRootFound_loans (c : Cx) (r : Root) (tag field : Nat) :
    (variantRootFound c r tag field).at_ = [variantRootLoan c r tag field] ∧
    (variantRootFound c r tag field).by_ = [] := by
  simp [variantRootFound,rootFound,variantRootLoan,Found.on,S.join]

theorem tri_there_root_variant_exact {c : Cx} {r : Root} {tag field : Nat}
    {f : Fact} {now : Nat} :
    Tri c (fun w => w.f = f ∧ w.now = now) (there ⟨r,[.in_ tag field none]⟩ true)
      fun r' w => w.f = c.actOn now (variantRootLoan c r tag field) .read [] true f ∧
        w.now = now ∧ r' = variantRootFound c r tag field := by
  unfold there
  refine tri_bind tri_find_variant_root_fact fun r' => ?_
  have tail : Tri c (fun _ => True)
      ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
      fun _ _ => True :=
    by_seq (reads_f (F := fun _ => True) fun _ _ _ _ => trivial) fun _ => tri_pure fun _ _ => trivial
  refine (tri_pull' (P := fun w => w.f = f ∧ w.now = now) (p := r' = variantRootFound c r tag field) tail.no (fun eq => ?_)).pre (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  subst r'
  rw [(variantRootFound_loans c r tag field).1,(variantRootFound_loans c r tag field).2]
  simp only [List.forM,bind_assoc,pure_bind]
  change Tri c (fun w => w.f = f ∧ w.now = now)
    ((do usableAt (variantRootLoan c r tag field).loc
         act (variantRootLoan c r tag field) .read []) >>= fun _ => pure (variantRootFound c r tag field)) _
  refine tri_bind (by_seq tri_usableAt_any fun _ => tri_act_read_exact) fun _ =>
    tri_pure fun _ h => ⟨h.1,h.2,rfl⟩

theorem there_root_variant_exact {c : Cx} {w : W} {r : Root} {tag field : Nat}
    (ok : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2) :
    (there ⟨r,[.in_ tag field none]⟩ true c w).2.f =
      c.actOn w.now (variantRootLoan c r tag field) .read [] true w.f ∧
      (there ⟨r,[.in_ tag field none]⟩ true c w).2.now = w.now :=
  let h := tri_there_root_variant_exact.spec w ⟨rfl,rfl⟩ ok
  ⟨h.1,h.2.1⟩

/-- Actual root-variant read and empty numeric gets commute on Fact,
when the two read schedules are accepted. We use the real read loan
and real clock, not an arbitrary post-read state. -/
theorem actual_variant_get_read_commute {c : Cx} {w : W} {r : Root} {tag field x : Nat}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (late : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2)
    (early : Ok c (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2) :
    (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2.f =
    (gets x {} c (there ⟨r,[.in_ tag field none]⟩ true c w).2).2.f := by
  have get := gets_empty_num_state empty scalar
  have rd := there_root_variant_exact late
  have rd' := there_root_variant_exact early
  have empty' : ((there ⟨r,[.in_ tag field none]⟩ true c w).2.f.vs.getD x {}).has = .none := by
    rw [rd.1]
    exact read_keeps_empty empty
  have get' := gets_empty_num_fact empty' scalar
  rw [rd'.1,get,get',rd.1]
  exact plain_get_read_commute c w.now x (variantRootLoan c r tag field) [] true w.f

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- For a numeric destination separate from the source, the early
read is accepted whenever the late read is accepted. The real read
state equations show the Ok components are unchanged by the exchange. -/
theorem actual_variant_early_ok {c : Cx} {w : W} {r : Root} {tag field x : Nat} {ls : List Loc}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (root : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = [])
    (distinct : r ≠ .var x) (off : .var x ∉ ls)
    (late : Ok c (there ⟨r,[.in_ tag field none]⟩ true c w).2) :
    Ok c (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2 := by
  have get := gets_empty_num_state empty scalar
  rw [get]
  have root' := plainNumGet_root_usable (c := c) root distinct
  have asked' : (plainNumGet c x w.f).asked = some (⟨r,[]⟩,[tag],ls) :=
    (plainNumGet_asked_same (c := c) (x := x) asked off).trans asked
  rw [variant_read_state root' asked' held]
  rw [variant_read_state root asked held] at late
  exact late

/-- The entire judge W, not only its Fact, commutes for these numeric
names. This includes the sum, errors, held values, and clock. -/
theorem actual_variant_get_read_state_commute {c : Cx} {w : W} {r : Root} {tag field x : Nat} {ls : List Loc}
    (empty : (w.f.vs.getD x {}).has = .none)
    (scalar : (shares c.D (handTy c x) || views c.D (handTy c x)) = false)
    (root : RootUsable r w)
    (asked : w.f.asked = some (⟨r,[]⟩,[tag],ls))
    (held : w.held = [])
    (distinct : r ≠ .var x) (off : .var x ∉ ls) :
    (there ⟨r,[.in_ tag field none]⟩ true c (gets x {} c w).2).2 =
    (gets x {} c (there ⟨r,[.in_ tag field none]⟩ true c w).2).2 := by
  have get := gets_empty_num_state empty scalar
  have late := variant_read_state (c := c) (field := field) root asked held
  have root' := plainNumGet_root_usable (c := c) root distinct
  have asked' : (plainNumGet c x w.f).asked = some (⟨r,[]⟩,[tag],ls) :=
    (plainNumGet_asked_same (c := c) (x := x) asked off).trans asked
  have early := variant_read_state (c := c) (field := field) (w := {w with f := plainNumGet c x w.f}) root' asked' held
  have empty' : ((there ⟨r,[.in_ tag field none]⟩ true c w).2.f.vs.getD x {}).has = .none := by
    rw [late]
    exact read_keeps_empty empty
  have get' := gets_empty_num_state empty' scalar
  rw [get,early,get',late]
  unfold variantReadState
  simp only [plain_get_read_commute]

end Ku.Event.Revised
