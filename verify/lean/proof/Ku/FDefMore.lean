import Ku.EventAppendPlain
import Ku.EventBareMake
import Ku.EventDefMetaReady
import Ku.EventDefTake
import Ku.EventDefTakePlain
import Ku.EventFindBeforeReset
import Ku.EventNumCore
import Ku.EventPastDefTakeMeta
import Ku.EventPastHand
import Ku.EventPriorCheck
import Ku.EventShapeMakeExtended
import Ku.FDef

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_part_fine_grown {g : Call} {k : Nat} {ρ : Env} {st : St} {t : Ty}
    (fine : Fine g.S g.T k ρ st) :
    ∃ g', Grown g g' ∧ Fine g'.S g'.T k ρ (pendingSt st) ∧
      Fits g'.S false g'.T (pendingVal st) (.ref t) ∧ (g'.T st.objs.length).node = true := by
  have hg : Grows g.S g.T st (pendingSt st) fun T =>
      T.n > g.T.n ∧ T g.T.n = ⟨t,true,false⟩ :=
    grows_push fine.mem ⟨t,true,false⟩ (.none rfl) (by simp) (by simp) rfl rfl
      (fun U h1 h2 => ⟨by omega,h2⟩)
  obtain ⟨U,le,hf,hlt,he⟩ := fine.grows hg
  have hh : st.objs.length < U.n := by rw [fine.mem.size]; exact hlt
  have slot : U st.objs.length = ⟨t,true,false⟩ := by rw [fine.mem.size,he]
  exact ⟨{g with T := U},⟨U,rfl,le⟩,hf,.shared hh (by rw [slot]) (by rw [slot]),by rw [slot]⟩

theorem carried_append {g : Call} {ρ : Env} {st : St} {l : List (Val × Ty × VF)} {v : Val} {t : Ty} {A : VF}
    (h : Carried g ρ st l) (fit : Fits g.S false g.T v t)
    (said : Said g ρ st v t A) (full : A.has = .full) :
    Carried g ρ st (l ++ [(v,t,A)]) := by
  intro v' t' A' hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h _ _ _ hm
  · cases List.mem_singleton.mp hm; exact ⟨fit,said,full⟩

theorem part_take_var_judge {c : Cx} {w : W} {x : Nat} {mv extra ptr : Bool}
    (agree : mv = c.D.own (handTy c x)) :
    defPartJ extra ptr (.take ⟨.var x,[]⟩ mv) c w = hand x c w := by
  unfold defPartJ part hand
  simp [isOwned,ty,ofD,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,agree,handTy]

theorem carried_same_take {g : Call} {ρ : Env} {st s : St} {l : List (Val × Ty × VF)}
    (h : Carried g ρ st l) (hs : Same st s) : Carried g ρ s l :=
  fun v t A hm => let ⟨hf,hv,ha⟩ := h v t A hm; ⟨hf,same_said hs hv,ha⟩

theorem part_num_judge (extra ptr : Bool) (e : NumE) :
    defPartJ extra ptr (.num e) = (do num e; return {}) := by
  cases e with
  | cut lo hi e => cases e <;> rfl
  | _ => rfl

theorem Carried.same {g : Call} {ρ : Env} {st s : St} {l : List (Val × Ty × VF)}
    (h : Carried g ρ st l) (hs : Same st s) : Carried g ρ s l :=
  fun v t A hm => let ⟨hf,hv,ha⟩ := h v t A hm; ⟨hf,same_said hs hv,ha⟩

theorem priorOff_actual {prior : List Judge.Got} {l : List (Val × Ty × VF)} {x : Nat}
    (check : priorOff x prior = true) (plan : carriedVF l = prior.map (·.v)) :
    ∀ v t A, (v,t,A) ∈ l → Off x A.loans := by
  intro v t A hm
  have h : A ∈ prior.map (·.v) := by rw [← plan]; exact List.mem_map.mpr ⟨(v,t,A),hm,rfl⟩
  obtain ⟨G,hG,eq⟩ := List.mem_map.mp h
  subst A
  intro loan hl
  have q := List.all_eq_true.mp (List.all_eq_true.mp check G hG) loan hl
  simpa using q

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

theorem append_carried_grown {g : Call} {U : Objs} {ρ : Env} {st : St}
    {l : List (Val × Ty × VF)} {u : Val}
    (le : Objs.le g.T U) (h : Carried g ρ st l) :
    Carried {g with T := U} ρ (newSt st u) l := by
  intro v t A hm
  obtain ⟨fit,said,full⟩ := h v t A hm
  have grown := grown_said le fit said
  exact ⟨fits_le le fit,⟨append_val_old grown.val,grown.node⟩,full⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem defIntCheck_false {c : Cx} {x : Nat} {f : Fact} {p : Part}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (defIntCheck x p) fun b w => w.f = f ∧ b = false := by
  cases p <;> try exact tri_pure (fun _ h => ⟨h,rfl⟩)
  unfold defIntCheck ty
  refine by_read ?_
  simp only [noPtr,Option.isSome_none,Bool.false_and]
  exact tri_bind (find_f (c := c) (f := f)) fun _ => tri_pure fun _ h => ⟨h,rfl⟩

theorem defIntList_false {c : Cx} {x : Nat} {f : Fact} {ps : List Part}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (ps.anyM (defIntCheck x)) fun b w => w.f = f ∧ b = false := by
  induction ps with
  | nil => exact tri_pure fun _ h => ⟨h,rfl⟩
  | cons p ps ih =>
    simp only [List.anyM_cons]
    refine tri_bind (defIntCheck_false noPtr) fun b => ?_
    cases b
    · exact ih.pre fun _ h => h.1
    · exact tri_pure fun _ h => (Bool.noConfusion h.2)

theorem defMetadata_merge {c : Cx} {x : Nat} {f : Fact} {ps : List Part} {gs : List Judge.Got} {all : List Nat}
    (noPtr : deref (c.f.types.getD x .void) = none) :
    Tri c (fun w => w.f = f) (defMetadata x ps gs all) fun G w => w.f = f ∧ G = mergedGot gs all := by
  unfold defMetadata ty
  refine by_read ?_
  simp only [noPtr,Option.isSome_none,Bool.false_and]
  refine tri_bind (defIntList_false (ps := ps) noPtr) fun b => ?_
  cases b
  · exact tri_pure fun _ h => ⟨h.1,rfl⟩
  · exact tri_pure fun _ h => (Bool.noConfusion h.2)

theorem defPrepare_merge {c : Cx} {x : Nat} {extra : Bool} {ps : List Part} {w : W}
    (noPtr : deref (c.f.types.getD x .void) = none) (ok : Ok c (defPrepare c x extra ps c w).2) :
    let mid := defPartsJ extra (defPtr c x) ps c w
    (defPrepare c x extra ps c w).2.f = mid.2.f ∧
      (defPrepare c x extra ps c w).1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) := by
  simp only [defPrepare_run] at ok ⊢
  exact (defMetadata_merge noPtr).spec _ rfl ok

theorem defTail_nonSame {c : Cx} {x : Nat} {how : Make} {ps : List Part} {w : W} {known : Num.State}
    (ns : how ≠ .same) : (defTail c x how ps known c w).2 = newDefTail c x w := by
  cases how <;> try contradiction
  all_goals unfold defTail newDefTail
  all_goals by_cases h : x < c.f.names.size <;> simp only [h,ite_true,ite_false] <;> rfl

theorem defTail_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x : Nat} {how : Make} {ps : List Part} {known : Num.State}
    (ns : how ≠ .same) (h : At c g ρ st w.f) : At c g ρ st (defTail c x how ps known c w).2.f := by
  rw [defTail_nonSame ns,new_tail_fact]
  split
  · exact ⟨{h.cov with flags := fun y v hv => h.cov.flags y v (List.mem_filter.mp hv).1},h.typ,h.tab⟩
  · exact ⟨{h.cov with},h.typ,h.tab⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem part_num_core {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)} {d : List Nat} {e : NumE} {t : Ty}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (hp : NumPlaces (FindReady c g ρ st w.f) e) (settled : Settled g ρ st) (numTy : NumTy c g ρ e)
    (ty : t.int = true ∨ t = .bool ∨ t = .void)
    (ok : Ok c (defPartJ extra ptr (.num e) c w).2) :
    Safe (Part.make st ρ none (.num e)) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.num e) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.num e) c w).1.v)]) := by
  have eqFact : (defPartJ extra ptr (.num e) c w).2 = (num e c w).2 := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  have eqGot : (defPartJ extra ptr (.num e) c w).1 = ({} : Judge.Got) := by
    rw [part_num_judge]
    simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]; cases num e c w <;> rfl
  obtain ⟨cov,ho⟩ := num_ready h.tab h.typ settled numTy hp h.cov (eqFact ▸ ok)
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

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- The executable Shape.make test supplies the actual Make constructor's
type list and readiness. No formed output value or event safety is assumed.
Only the length of the successfully collected machine parts is needed. -/
theorem shape_make_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part} {vs : List Val}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) (len : vs.length = ps.length) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ MakeReady g how t ts vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact ⟨[t],by simpa [Shape.make,Shape.parts] using shape,.same⟩
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨_,shape,.struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨List.replicate n u,by rw [← shape.1];exact shape_parts_repeat shape.2,.array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; exact ⟨ts,shape,.alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨_,shape.2,.own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨List.replicate ps.length .u8,shape_parts_repeat all,.empty ?_⟩
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact ⟨[u],by simpa [h1,h2,Shape.parts] using shape,.wrap h1 h2⟩
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape

theorem shape_make_ready_uniform {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t ts vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        refine ⟨[t],by simpa [Shape.make,Shape.parts] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨_,shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨List.replicate n u,by rw [← shape.1];exact shape_parts_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; exact ⟨ts,shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨_,shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨List.replicate ps.length .u8,shape_parts_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    refine ⟨[u],by simpa [h1,h2,Shape.parts] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape

/-- Choose the fixed type list before the state/parts run, then derive
MakeReady for every actual successful evaluation and grown table. -/
theorem shape_make_ready_after_parts {g : Call} {st : St} {ρ : Env} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ ∀ g' vs s, makes st ρ ps = .ok (vs,s) → Grown g g' → MakeReady g' how t ts vs := by
  obtain ⟨ts,h,ready⟩ := shape_make_ready_uniform ordinary shape
  exact ⟨ts,h,fun _ _ _ made grow => makeReady_grown grow (ready _ (makes_length made))⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

theorem shape_make_extended_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : makeShapeExtended g.S k t how ps = true) :
    partsShapeExtended g.S k (makeTypes g.S t how ps) ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t (makeTypes g.S t how ps) vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [makeShapeExtended] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [makeTypes]
        refine ⟨by simpa [makeShapeExtended,partsShapeExtended] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [makeShapeExtended] at shape
  | tup =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨by rw [← shape.1];exact parts_extended_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; simp only [makeTypes,Shape.variant,eq,Option.getD_some]; exact ⟨shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [makeShapeExtended,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [makeShapeExtended,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨parts_extended_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [makeShapeExtended,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    simp only [makeTypes,Shape.variant,h1,Option.getD_some]
                    refine ⟨by simpa [h1,h2,partsShapeExtended] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [makeShapeExtended] at shape

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem priorPart_eq (extra ptr : Bool) (p : Part) : priorDefPartJ extra ptr p = defPartJ extra ptr p := rfl

/-- I's result is indexed by exactly the prefix state and returned Got
sequence. In particular there is no quantification over unrelated Facts. -/
def DefPriorPlan (c : Cx) (extra ptr : Bool) : List Part → W → List Judge.Got → Prop
  | [], _, _ => True
  | p::ps,w,prior =>
    (∀ x, wholeMove p = some x → priorOff x prior = true) ∧
    DefPriorPlan c extra ptr ps (defPartJ extra ptr p c w).2 (prior ++ [(defPartJ extra ptr p c w).1])

theorem priorDefBad_sound {c : Cx} {extra ptr : Bool} {ps : List Part} {w : W} {prior : List Judge.Got} {i : Nat}
    (h : priorDefBad c extra ptr ps w prior i = []) : DefPriorPlan c extra ptr ps w prior := by
  induction ps generalizing w prior i with
  | nil => trivial
  | cons p ps ih =>
    simp only [priorDefBad,List.append_eq_nil_iff] at h
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hx] at h
      by_cases he : priorOff x prior = true
      · exact he
      · simp [he] at h
    · exact ih (by simpa only [priorPart_eq] using h.2)

theorem defPriorCheck_sound {c : Cx} {extra ptr : Bool} {ps : List Part} {w : W}
    (h : defPriorCheck c extra ptr ps w = true) : DefPriorPlan c extra ptr ps w [] := by
  apply priorDefBad_sound (i := 0)
  simpa [defPriorCheck] using h

theorem bare_active_said {g : Call} {ρ : Env} {st : St} {i tag : Nat} {a : List Ty}
    {v : Val} {t : Ty} {G : Judge.Got} {all : List Nat}
    (active : (g.S.D.variants i a)[tag]? = some [t])
    (sharesEq : shares g.S.D (.enum i a) = shares g.S.D t)
    (viewsEq : views g.S.D (.enum i a) = views g.S.D t)
    (carry : Carried g ρ st (linked [.alt tag [v]] [.enum i a] [G])) :
    Safe (built st ρ (.bare tag) [.alt tag [v]]) fun out =>
      Fits g.S false g.T out t ∧ Said g ρ st out t (mergedGot [G] all).v ∧
      (mergedGot [G] all).v.has = .full := by
  obtain ⟨fit,said,full⟩ := same_built (all := all) carry
  have hv : Fits g.S false g.T v t := by
    obtain ⟨v',he,hv⟩ := bare_active_value active fit
    simp only [List.cons.injEq] at he
    cases he.1
    exact hv
  have notNone : v ≠ .none := by
    intro h
    subst v
    cases hv
    contradiction
  have refsEq : refs (.alt tag [v]) = refs v := by simp [refs,refsL]
  have codesEq : codesOf (.alt tag [v]) = codesOf v := by simp [codesOf,codesL]
  have val : Val' g ρ st v (mergedGot [G] all).v := by
    refine ⟨?_,fun _ => notNone,?_,?_,?_⟩
    · intro he; rw [full] at he; cases he
    · simpa [refsEq] using said.val.loans
    · simpa [codesEq] using said.val.codes
    · simpa [refsEq] using said.val.good
  have hs : Said g ρ st v t (mergedGot [G] all).v :=
    ⟨val,fun sh vw hr => said.node (sharesEq.trans sh) (viewsEq.trans vw) (by simpa [refsEq] using hr)⟩
  simpa [built,Safe] using And.intro hv (And.intro hs full)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem addressFree_intList {c : Cx} {x : Nat} {ps : List Part} {w : W}
    (h : ps.all addressFreePart = true) : (ps.anyM (defIntCheck x) c w) = (false,w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hp,ht⟩ := h
    cases p <;> simp only [addressFreePart,Bool.false_eq_true] at hp
    all_goals simp only [List.anyM_cons,defIntCheck,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,ite_false]
    all_goals exact ih ht

theorem metadataRaw_addressFree {c : Cx} {x : Nat} {ps : List Part} {w : W}
    (h : ps.all addressFreePart = true) : metadataRaw c x ps w = false := by
  have hn : (ps.any fun | .num _ => true | _ => false) = false := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      obtain ⟨hp,ht⟩ := h
      cases p <;> simp only [addressFreePart,Bool.false_eq_true] at hp
      all_goals simp only [List.any_cons, Bool.false_or,ih ht]
  unfold metadataRaw
  rw [addressFree_intList h]
  show ((_ && (ps.any fun | .num _ => true | _ => false)) || false) = false; rw [hn]; simp

theorem part_take_plain_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place} {t : Ty}
    {l : List (Val × Ty × VF)} {extra ptr : Bool}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p t false)
    (path : FindReady c g ρ st w.f p)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    Safe ((Part.take p false).make st ρ none) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take p false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.take p false) c w).1.v)]) := by
  obtain ⟨hr,ht,hi⟩ := ty
  have hread := path.elim
    (fun noTo => (tri_there_no_to h.tab h.typ hr ht noTo hi).spec w h.cov okThere)
    (fun late => (tri_there_renewed h.tab h.typ hr ht hi).spec w ⟨h.cov,late⟩ okThere)
  obtain ⟨hc,hfind⟩ := hread
  have more := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl okThere
  rcases hfind with hstop | ⟨a,s,same,hp,fnd⟩
  · simp [Part.make,St.find,hstop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,hr,hn,hfit⟩ := found.here
      have ha : a.s = none := by cases e : a.s <;> simp_all
      rw [ha] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have ht : (there p false c w).1.ty = t := found.ty
      obtain ⟨state,metadata⟩ := take_plain_eval ht ho hv hs hf
      have own := plain_no_owned fit (by rw [h.typ.D]; exact ho)
      rw [part_take_copy_machine hp hr hn (by simp [own])]
      have jEq : defPartJ extra ptr (.take p false) = take p false false := rfl
      rw [jEq,state,metadata]
      have sa : Same st (s.saw a) := same.trans same_saw
      have val := plain_take_said (g := g) (ρ := ρ) (st := st) fit hn
        (by rw [h.typ.D]; exact hv) (by rw [h.typ.D]; exact hs) (by rw [h.typ.D]; exact hf)
      exact ⟨⟨sa.cov hc,h.typ.same sa,sa.tab h.tab,fun q hq => (h.more.same sa) q (more.symm.trans hq)⟩,live.same sa,
        carried_append (carry.same sa) fit (Ku.Event.same_said sa val) rfl⟩
    · cases bad

theorem dead_core_part_take_plain_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {w : W} {d : List Nat}
    {p : Place} {t : Ty} {extra ptr : Bool} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (types : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → ReadType c g ρ p t false)
    (ho : c.D.own t = false) (hv : views c.D t = false)
    (hs : shares c.D t = false) (hf : fns c.D t = false)
    (okThere : Ok c (there p false c w).2) :
    DeadCorePartRule S c k extra ptr ρ (.take p false) t d w prior := by
  intro g st l plan h live carry ok
  exact (part_take_plain_core (extra := extra) (ptr := ptr) h live carry (types g st h live) (path g st h live)
    ho hv hs hf okThere).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem part_take_meta_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place} {t : Ty}
    {l : List (Val × Ty × VF)} {extra ptr : Bool}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (hp : FindReady c g ρ st w.f p) (type : ReadType c g ρ p t false)
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩) (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (ready : TakeMetaReady c g ρ st p w)
    (okThere : Ok c (there p false c w).2) (ok : Ok c (defPartJ extra ptr (.take p false) c w).2) :
    Safe ((Part.take p false).make st ρ none) fun (v,s) =>
      AtCore c g ρ s (defPartJ extra ptr (.take p false) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,t,(defPartJ extra ptr (.take p false) c w).1.v)]) := by
  obtain ⟨root,ty,idx⟩ := type
  obtain ⟨cv,hfind⟩ := there_ready h.tab h.typ root ty idx hp h.cov okThere
  have more := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl okThere
  rcases hfind with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · rcases fnd with found | ⟨bad,_⟩
    · obtain ⟨v,read,nonnull,hfit⟩ := found.here
      have bare : a.s = none := by cases e : a.s <;> simp_all
      rw [bare] at hfit
      have fit : Fits g.S false g.T v t := hfit.2
      have cv' : AtCore c g ρ s (there p false c w).2.f := ⟨same.cov cv,h.typ.same same,same.tab h.tab,fun p hp => (h.more.same same) p (more.symm.trans hp)⟩
      have actual : readP st ρ p = .ok (a,s,v) := by simp [readP,place,read,bind,Got.bind,pure]
      obtain ⟨gather,codes⟩ := ready a s v actual
      have ht : (there p false c w).1.ty = t := found.ty
      obtain ⟨state,hmeta⟩ := take_copy_gather_eq nonwhole (ht.symm ▸ noOwn) (ht.symm ▸ metaReady)
      have defEq : defPartJ extra ptr (.take p false) = take p false false := rfl
      rw [defEq,state] at ok
      obtain ⟨fact,said,full⟩ := swapWas_other_said_core cv' found read nonnull fit codes gather ok
      have own := plain_no_owned fit (by rw [h.typ.D]; exact noOwn)
      rw [part_take_copy_machine place read nonnull (by simp [own]),defEq,state,hmeta]
      have sameAll : Same st (s.saw a) := same.trans same_saw
      have hc : AtCore c g ρ s (swapWasOtherJ (there p false c w).1 c (there p false c w).2).2.f := fact.symm ▸ cv'
      exact ⟨hc.same same_saw,live.same sameAll,carried_append (carry.same sameAll) fit (Ku.Event.same_said same_saw said) full⟩
    · cases bad

theorem dead_core_part_take_meta_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {w : W} {d : List Nat}
    {p : Place} {t : Ty} {extra ptr : Bool} {prior : List Judge.Got}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (types : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d → ReadType c g ρ p t false ∧ TakeMetaReady c g ρ st p w)
    (nonwhole : ∀ x, p ≠ ⟨.var x,[]⟩) (noOwn : c.D.own t = false)
    (metaReady : (views c.D t || shares c.D t || fns c.D t) = true)
    (okThere : Ok c (there p false c w).2) :
    DeadCorePartRule S c k extra ptr ρ (.take p false) t d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready⟩ := types g st h live
  exact (part_take_meta_core h live carry (path g st h live) ty nonwhole noOwn metaReady ready okThere ok).map fun (v,s) ⟨ha,hl,hc⟩ =>
    ⟨g,Grown.refl _,ha,hl,hc⟩

end Ku.Event.Revised
