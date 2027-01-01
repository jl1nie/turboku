import Ku.EventPastHand
import Ku.EventPastSet
import Ku.EventPastDefLiteral
import Ku.EventDefOrdinaryMore
import Ku.EventNumCore
import Ku.EventMoreJudge
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem part_num_core {P : Place → Prop} {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)} {d : List Nat} {e : NumE} {t : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (hT : ThereCoreFor c g ρ P) (hp : NumPlaces P e) (settled : Settled g ρ st) (numTy : NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void)
    (ok : Ok c (defPartJ extra ptr (.num e) c w).2) :
    Safe (Part.make st ρ none (.num e)) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.num e) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.num e) c w).1.v)]) := by
  have htri := tri_num_core_of (st := st) hT h.tab h.typ settled numTy hp
  have eqFact : (defPartJ extra ptr (.num e) c w).2 = (num e c w).2 := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  have eqGot : (defPartJ extra ptr (.num e) c w).1 = ({} : Judge.Got) := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  obtain ⟨cov,ho⟩ := htri.spec w h.cov (eqFact ▸ ok)
  rw [part_num_machine]
  rcases ho with he | ⟨n,s,hs,he,_⟩
  · rw [he]; trivial
  · rw [he]
    have at' : AtCore c g ρ s (defPartJ extra ptr (.num e) c w).2.f := by
      rw [eqFact]
      have hm := (tri_num_more (c := c) (m := w.f.more) (e := e)).spec w rfl (eqFact ▸ ok)
      exact (show AtCore c g ρ st (num e c w).2.f from ⟨cov,h.typ,h.tab,fun p hp => h.more p (hm.symm.trans hp)⟩).same hs
    have said : Said g ρ s (.int n) t ({} : Judge.Got).v :=
      ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩
    rw [eqGot]
    exact ⟨at',live.same hs,carried_append (carry.same hs) (.int ty) said rfl⟩

theorem part_take_copy_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {extra ptr : Bool} {l : List (Val × Ty × VF)} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (full : (w.f.vs.getD x {}).has = .full) (ho : c.D.own (handTy c x) = false)
    (ok : Ok c (defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).2) :
    Safe (Part.make st ρ none (.take ⟨.var x,[]⟩ false)) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,handTy c x,(defPartJ extra ptr (.take ⟨.var x,[]⟩ false) c w).1.v)]) := by
  rw [part_take_var_judge ho.symm] at ok ⊢
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ :=
    hand_said_before_core h full ok
  have howned := plain_no_owned hfit (by rw [h.typ.D]; exact ho)
  rw [part_take_var_copy hl hr hne (by simp [howned])]
  have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
  have hm := hand_more_fact ok
  rw [ho] at hm
  have ha : AtCore c g ρ st (hand x c w).2.f := ⟨by rw [he]; exact hcov,h.typ,h.tab, fun p hp => h.more p (hm.symm.trans hp)⟩
  exact ⟨ha.same same_saw,live.same same_saw,
    carried_append (carried_same_take carry same_saw) hfit (same_said same_saw hsaid) hfull⟩

/-- The prior held values are explicitly checked by E's Off condition;
for an owner move no whole-event postcondition is assumed. -/
theorem part_take_move_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x : Nat} {extra ptr : Bool} {l : List (Val × Ty × VF)} {d : List Nat}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (full : (w.f.vs.getD x {}).has = .full) (ho : c.D.own (handTy c x) = true)
    (ok : Ok c (defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).2)
    (rule : HandMoveRule c g ρ st w x)
    (prior : ∀ v t A, (v,t,A) ∈ l → Off x A.loans) :
    Safe (Part.make st ρ none (.take ⟨.var x,[]⟩ true)) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,handTy c x,(defPartJ extra ptr (.take ⟨.var x,[]⟩ true) c w).1.v)]) := by
  rw [part_take_var_judge ho.symm] at ok ⊢
  obtain ⟨o,b,hl,hb,hlive,hr,hne,hfit,hcov,hsaid,hfull⟩ :=
    hand_said_before_core h full ok
  have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by rw [hand_state_eq,ho]; rfl
  obtain ⟨s,hw,_⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
  have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
  have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
    (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
  have last := hand_write_lasts hw (rule.arena o hl)
  have left := write_left hw last
  have cov : Cov g ρ s (hand x c w).2.f := by
    rw [he]
    exact gone_cov hcov left (rule.lone o hl) h.tab hj.1 (by rw [← he]; exact rule.aside o s hl hw)
  have ⟨typ,tab⟩ := move_typ_tab_core h.typ h.tab live.fine.mem hl (live.toLiveBase.local_bound hl) hw last
  have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
  have hlive' := live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw) (Settled.write live.settled hw (fun _ _ _ => scalar_ready_none _)) last (live.arenas.write hw)
  have carry' : Carried g ρ s l := fun v t A hm =>
    let ⟨fit,said,full⟩ := carry v t A hm
    ⟨fit,said_after_move said left (rule.lone o hl) h.tab (prior v t A hm),full⟩
  rw [part_take_var_move hl hr hne hw]
  have hm := hand_more_fact ok
  rw [ho] at hm
  exact ⟨⟨cov,typ,tab,More.none hm⟩,hlive',carried_append carry' hfit
    (said_after_move hsaid left (rule.lone o hl) h.tab rule.off) hfull⟩

def DeadCorePartRule (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (p : Part) (t : Ty)
    (d : List Nat) (w : W) (prior : List Judge.Got) : Prop :=
  ∀ (g : Call) (st : St) (l : List (Val × Ty × VF)), carriedVF l = prior.map (·.v) →
    AtCore c g ρ st w.f → Live S g k ρ st d → Carried g ρ st l →
    Ok c (defPartJ extra ptr p c w).2 →
    Safe (p.make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ AtCore c g' ρ s (defPartJ extra ptr p c w).2.f ∧
        Live S g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)])

inductive DeadCorePartsRules (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (d : List Nat) :
    List Part → List Ty → W → List Judge.Got → Prop
  | nil : DeadCorePartsRules S c k extra ptr ρ d [] [] w prior
  | cons : DeadCorePartRule S c k extra ptr ρ p t d w prior →
      DeadCorePartsRules S c k extra ptr ρ d ps ts (defPartJ extra ptr p c w).2
        (prior ++ [(defPartJ extra ptr p c w).1]) →
      DeadCorePartsRules S c k extra ptr ρ d (p :: ps) (t :: ts) w prior

theorem def_parts_core {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {ps : List Part} {ts : List Ty} {d : List Nat} {w : W} {prior : List Judge.Got}
    (rules : DeadCorePartsRules S c k extra ptr ρ d ps ts w prior)
    {g : Call} {st : St} {l : List (Val × Ty × VF)}
    (plan : carriedVF l = prior.map (·.v))
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (okParts : PartsOk c extra ptr ps w) :
    Safe (makes st ρ ps) fun (vs,s) =>
      ∃ g', Grown g g' ∧ AtCore c g' ρ s (defPartsJ extra ptr ps c w).2.f ∧ Live S g' k ρ s d ∧
        vs.length = ts.length ∧ vs.length = (defPartsJ extra ptr ps c w).1.length ∧
        Carried g' ρ s (l ++ linked vs ts (defPartsJ extra ptr ps c w).1) := by
  induction rules generalizing g st l with
  | nil =>
    exact ⟨g,Grown.refl _,h,live,rfl,rfl,by simpa [linked,defPartsJ] using carry⟩
  | cons r rs ih =>
    rename_i p t w prior ps ts
    change Safe ((p.make st ρ .none).bind (fun (v,s) => (makes s ρ ps).bind fun (vs,s') => .ok (v :: vs,s'))) _
    refine Safe.bind (r g st l plan h live carry okParts.1) fun (v,s) _ ⟨g1,gr1,ha,hl,hc⟩ => ?_
    have plan' : carriedVF (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)]) = (prior ++ [(defPartJ extra ptr p c w).1]).map (·.v) := by simp [carriedVF,List.map_append,← plan]
    refine Safe.bind (ih plan' ha hl hc okParts.2) fun (vs,s') _ ⟨g2,gr2,ha',hl',len1,len2,carry'⟩ => ?_
    rw [defPartsJ_cons]
    exact ⟨g2,gr1.trans gr2,ha',hl',by simp [len1],by simp [len2],by simpa [linked_cons,List.append_assoc] using carry'⟩


theorem dead_core_part_num_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {e : NumE} {t : Ty} {w : W} {prior : List Judge.Got}
    (types : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → NumTy c g ρ e)
    (places : NumPlaces (fun p => .to ∉ p.way) e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void) : DeadCorePartRule S c k extra ptr ρ (.num e) t d w prior := by
  intro g st l plan h live carry ok
  have numTy := types g st h live
  exact (part_num_core h live carry there_core_no_to places live.settled numTy ty ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_core_part_fn_rule {S : World} {c : Cx} {k j : Nat} {ρ : Env} {extra ptr : Bool} {d : List Nat} {p : List Ty} {r : Ty} {w : W} {prior : List Judge.Got}
    (types : S.params j = p ∧ S.ret j = r) :
    DeadCorePartRule S c k extra ptr ρ (.fn j) (.fn p r) d w prior := by
  intro g st l plan h live carry _
  obtain ⟨hp,hr⟩ : g.S.params j = p ∧ g.S.ret j = r := by rw [live.world]; exact types
  have fit : Fits g.S false g.T (.code j []) (.fn p r) := .code (.inl rfl) hp hr (by simp) (by simp)
  have said : Said g ρ st (.code j []) (.fn p r) {has := .full,codes := [j]} := by
    refine ⟨⟨by simp,by simp,by simp [refs],?_,by simp [refs]⟩,by simp [refs]⟩
    intro a ha
    simp [codesOf] at ha
    rw [ha]
    simp
  exact ⟨g,Grown.refl _,h,live,carried_append carry fit said rfl⟩

theorem dead_core_part_take_copy_rule {S : World} {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool}
    {d : List Nat} {w : W} {prior : List Judge.Got}
    (own : c.D.own (handTy c x) = false) :
    DeadCorePartRule S c k extra ptr ρ (.take ⟨.var x,[]⟩ false) (handTy c x) d w prior := by
  intro g st l plan h live carry ok
  have okHand : Ok c (hand x c w).2 := by rwa [part_take_var_judge own.symm] at ok
  exact (part_take_copy_core h live carry (hand_full_ok okHand) own ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

theorem dead_core_part_take_move_rule {S : World} {c : Cx} {k x : Nat} {ρ : Env} {extra ptr : Bool}
    {d : List Nat} {w : W} {prior : List Judge.Got}
    (rule : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → HandMoveRule c g ρ st w x)
    (off : priorOff x prior = true) (own : c.D.own (handTy c x) = true) :
    DeadCorePartRule S c k extra ptr ρ (.take ⟨.var x,[]⟩ true) (handTy c x) d w prior := by
  intro g st l plan h live carry ok
  have okHand : Ok c (hand x c w).2 := by rwa [part_take_var_judge own.symm] at ok
  exact (part_take_move_core h live carry (hand_full_ok okHand) own ok (rule g st h live)
    (priorOff_actual off plan)).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem def_says_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {y : Nat} {n : Option Int}
    (h : AtCore c g ρ st f) (known : ∀ z, n = some z → st.var ρ y = .ok (.int z)) :
    AtCore c g ρ st (sayFact c f y n) := by
  refine ⟨{h.cov with flags := ?_},h.typ,h.tab,h.more⟩
  intro x l hm
  unfold sayFact at hm
  dsimp only at hm
  cases n with
  | none => exact h.cov.flags x l (List.mem_filter.mp hm).1
  | some z =>
    have hv := known z rfl
    by_cases zero : z = 0
    · subst z
      simp only at hm
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro v he
        rw [hv] at he
        cases he; exact .inr rfl
      · exact h.cov.flags x l (List.mem_filter.mp he).1
    · have hm' : (x,l) ∈ (y,some ((List.range c.f.names.size).filter fun x => (f.vs.getD x {}).has == .full)) :: f.flags.filter (·.1 != y) := by
        cases z with
        | ofNat n => cases n <;> simp_all
        | negSucc n => exact hm
      have hm := hm'
      rcases List.mem_cons.mp hm with he | he
      · cases he
        intro n' hn _ x hx
        have full : (f.vs.getD x {}).has = .full := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there x full
        have hv' : st.var ρ x = .ok b.val := by simp [St.var,Env.obj,ho,St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
        exact ⟨b.val,hv',(h.cov.vars x o b ho hb hl).full full⟩
      · exact h.cov.flags x l (List.mem_filter.mp he).1

theorem defFlags_core {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {x : Nat} {how : Make} {ps : List Part}
    (h : AtCore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z)) :
    AtCore c g ρ st (defFlagsJ c x how ps c w).2.f := by
  unfold defFlagsJ
  split
  · rw [says_fact]
    exact def_says_core h lit
  · exact ⟨{h.cov with},h.typ,h.tab,h.more⟩

/-- The ordinary def tail modifies only flags/lit and numeric facts.
I supplies the actual valuation for those numbers, not a post-Cov.
In particular More is unaffected for all four number-producing forms. -/
theorem defTail_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} {how : Make} {ps : List Part} {known : Num.State}
    (h : AtCore c g ρ st w.f)
    (lit : ∀ z, defLit how ps = some z → st.var ρ x = .ok (.int z))
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds (defTail c x how ps known c w).2.f.nums ν) :
    AtCore c g ρ st (defTail c x how ps known c w).2.f := by
  rw [defTail_split] at nums ⊢
  let wf := (defFlagsJ c x how ps c w).2
  have hf := defFlags_core (w := w) h lit
  have hn : (defNumsJ x how ps known c wf).2.f =
      {wf.f with nums := (defNumsJ x how ps known c wf).2.f.nums} := defNums_only
  change AtCore c g ρ st (defNumsJ x how ps known c wf).2.f
  rw [hn]
  exact at_nums_core hf nums

theorem event_def_ordinary_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part} {ts : List Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (ordinary : defOrdinary how)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (noPtr : deref ((M.cx k).f.types.getD x .void) = none)
    (rules : DeadCorePartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps ts (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (ready : ∀ g' vs s, makes st ρ ps = .ok (vs,s) → Grown g g' → MakeReady g' how (g'.S.ty k x) ts vs)
    (readyScalar : ∀ g' vs s v, makes st ρ ps = .ok (vs,s) → Grown g g' →
      built s ρ how vs = .ok v → ScalarReady (g'.S.ty k x) v)
    (assign : ∀ g' v s, Grown g g' →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g' k ρ s p.2 x v p.1 (M.dead k i))
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (literal : ∀ vs s v, makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      ∀ z, defLit how ps = some z → v = .int z)
    (numbers : ∀ vs s v s' ρ', makes st ρ ps = .ok (vs,s) → built s ρ how vs = .ok v →
      Base.set s ρ x v = .ok (s',ρ') →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      ∃ ν, numOf ρ' s' ν ∧ Num.Holds (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2.f.nums ν)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      Ok (M.cx k) (cleanJ e.gone (M.cx k) tail).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      CoreCleanRule M.S (M.cx k) k rest g' ρ' s tail e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let extra := (c.f.evs.getD i default).extra
  let mid := defPartsJ extra (defPtr c x) ps c (reset w i)
  let p := defPrepare c x extra ps c (reset w i)
  have prep : p.2.f = mid.2.f ∧ p.1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) :=
    defPrepare_merge noPtr prepare
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_core rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,lt,lg,hc⟩ => ?_
  have hc' : Carried g' ρ s (linked vs ts mid.1) := by
    change Carried g' ρ s ([] ++ linked vs ts mid.1) at hc
    simpa only [List.nil_append] using hc
  have ha' : AtCore c g' ρ s p.2.f := by rw [prep.1]; exact ha
  have world' : g'.S.ty k x = handTy c x := by obtain ⟨U,rfl,_⟩ := gr; exact world
  have build := make_ready (all := mid.2.f.marks.map (·.var)) (ready g' vs s actual gr) lt lg hc'
  refine Safe.bind build fun v builtOk ⟨fit,said,full⟩ => ?_
  rw [← prep.2] at said full
  refine Safe.bind (assign_core ha' hl fit (readyScalar g' vs s v actual gr builtOk) world' (world' ▸ said) full (assign g' v s gr) okGets) fun (s',ρ') hs ⟨g'',gr',value,ha'',hl'⟩ => ?_
  have tail := defTail_core (how := how) (ps := ps) (known := w.f.nums) ha''
    (fun z hz => by rw [← literal vs s v actual builtOk z hz]; exact value)
    (numbers vs s v s' ρ' actual builtOk hs)
  exact done_core_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ')
    (congrArg W.f (def_ordinary_after hj ordinary gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)


#print axioms part_num_core
#print axioms part_take_copy_core
#print axioms part_take_move_core
#print axioms def_parts_core
#print axioms dead_core_part_fn_rule
#print axioms dead_core_part_num_rule
#print axioms dead_core_part_take_copy_rule
#print axioms dead_core_part_take_move_rule
#print axioms defTail_core
#print axioms event_def_ordinary_core
end Ku.Event.Revised
