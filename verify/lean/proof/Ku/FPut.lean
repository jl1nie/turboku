import Ku.EventBindAssoc
import Ku.EventCountShape
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventPastDef
import Ku.EventPastDefLiteral
import Ku.EventPastFillNested
import Ku.EventPastHand
import Ku.EventPastSet

/-! # `put`: a value goes to a place -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {f : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .put p x)
    (fresh : e.anew = false) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      s.kept pr ρ k p
      let (_, s) ← rest (.vars e.gone ρ) s
      let (a, s) ← s.place ρ p true
      let was := match s.read a with | .ok w => w | _ => .none
      onE rest k e (← (s.loses was).write a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw, fresh, writeAnew_no]
  rfl

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A put ending in .last first resolves exactly the ordinary prefix
place, then selects the slot at its list count. The machine's more flag
does not widen any index in that prefix. -/
theorem at_last_append_exact (st : St) (ρ : Env) (a : Base.At) (w : List Step)
    (stable : ∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near) :
    st.at_ ρ true a (w ++ [.elem .last]) =
      (st.at_ ρ false a w).bind (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
  induction w generalizing st a with
  | nil => rfl
  | cons x w ih =>
    have tail : ∀ q ∈ w, q ≠ .elem .any ∧ q ≠ .elem .near :=
      fun q hq => stable q (List.mem_cons_of_mem _ hq)
    have hn : (w ++ [Step.elem Idx.last]).isEmpty = false := by cases w <;> rfl
    have branch : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {sure : Bool} {s : St},
        (if cond then s.at_ ρ true a' (w ++ [.elem .last]) else if sure then .bad .outside else .stop) =
        (if cond then s.at_ ρ false a' w else if sure then .bad .outside else .stop).bind
          (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
      intro cond _ a' sure s
      by_cases hc : cond
      · rw [ite_eq_left hc,ite_eq_left hc]
        exact ih s a' tail
      · rw [ite_eq_right hc,ite_eq_right hc]
        cases sure <;> rfl
    have last : ∀ {cond : Prop} [Decidable cond] {a' : Base.At} {s : St},
        (if cond then s.at_ ρ true a' (w ++ [.elem .last]) else .stop) =
        (if cond then s.at_ ρ false a' w else .stop).bind
          (fun (a,s) => s.at_ ρ true a [.elem .last]) :=
      by intro cond inst a0 s0; exact branch (sure := false)
    cases x with
    | part j => exact ih _ _ tail
    | in_ j k r => exact ih _ _ tail
    | to =>
      simp only [List.cons_append,St.at_,bind]
      cases h : st.read a <;> simp only [Got.bind]
      rename_i v
      cases v <;> try rfl
      exact ih _ _ tail
    | elem i =>
      cases i with
      | any => exact ((stable _ (List.mem_cons_self ..)).1 rfl).elim
      | near => exact ((stable _ (List.mem_cons_self ..)).2 rfl).elim
      | var x sure =>
        simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
        cases h : st.read a <;> simp only [Got.bind]
        rename_i v
        cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals cases hvar : st.var ρ x <;> try rfl
        all_goals try dsimp only
        all_goals
          rename_i v'
          cases hnum : st.num v' <;> try rfl
          try dsimp only
          exact branch
      | _ =>
        all_goals
          simp only [List.cons_append,St.at_,bind,hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
          cases h : st.read a <;> simp only [Got.bind]
          rename_i v
          cases hs : a.s
        all_goals try (cases hc : count v <;> try rfl)
        all_goals try dsimp only
        all_goals try exact branch
        all_goals try (cases v <;> try dsimp only <;> try rfl <;> exact last)
        all_goals exact last

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_last_append {st : St} {ρ : Env} {p : Place}
    (stable : MorePlace p) :
    st.place ρ {p with way := p.way ++ [.elem .last]} true =
      (st.place ρ p false).bind (fun (a,s) => s.at_ ρ true a [.elem .last]) := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => exact at_last_append_exact st ρ {o := o} way stable.no_random
    | var x =>
      simp only [St.place,bind]
      cases h : ρ.obj x <;> simp only [Got.bind]
      exact at_last_append_exact _ _ _ _ stable.no_random

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- An actual write at the count, nested at any typed list location,
sets precisely that slot and leaves the original count unchanged. -/
theorem list_slot_set_get {v v' x : Val} {w : List Sel} {l : List Val} {k : Nat}
    (read : v.get w = .ok (.list l k)) (bound : k < l.length)
    (write : v.set (w ++ [.idx k]) x = .ok v') :
    v'.get w = .ok (.list (l.set k x) k) := by
  induction w generalizing v v' with
  | nil =>
    cases read
    simp only [List.nil_append,Val.set,Val.sel,bind,Got.bind] at write
    have hn : nth l k .outside = .ok l[k] := by simp [nth,List.getElem?_eq_getElem bound]
    rw [hn] at write
    simpa [Got.bind,Val.set,Val.get] using write.symm
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok read
    simp only [List.cons_append] at write
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    all_goals try
      (simp only [Val.set,hu,bind,Got.bind] at write
       obtain ⟨u',hset,ee⟩ := Got.bind_ok write
       cases ee
       simp only [Val.get,Val.sel]
       rw [nth_set hu]
       simp only [ite_true,Got.bind]
       exact ih hget hset)
    all_goals
      rename_i t l0 tag j raw
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at write
        obtain ⟨u',hset,ee⟩ := Got.bind_ok write
        cases ee
        simp only [Val.get,Val.sel,he,ite_true]
        rw [nth_set hu]
        simp only [ite_true,Got.bind]
        exact ih hget hset
      · cases raw with
        | none => simp [Val.sel,he] at hu
        | some r =>
          simp [Val.sel,he] at hu
          subst u
          have hh := (junk_no_list r).get hget
          cases hh

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual machine write at the count produces a nonempty next slot
of the same list. The type of that slot follows from the write's type
preservation and the old list path; no post-More premise is used. -/
theorem list_slot_write {st s : St} {a : Base.At} {l : List Val} {k : Nat} {x : Val}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x := by
  obtain ⟨obj,hobj,hl,hget⟩ := read_get read
  obtain ⟨obj',hobj',_,he⟩ := (write_objs write).2 a.o obj hobj
  have lasts := nested_write_lasts write (by simp)
  have hl' := (lasts a.o obj obj' hobj hobj').trans hl
  rcases he with ⟨bad,_⟩ | ⟨_,_,hw⟩
  · exact (bad rfl).elim
  · have new := list_slot_set_get hget bound hw
    exact ⟨by simp [St.read,St.obj,hobj',hl',bind,Got.bind,new],
      List.getElem?_set_self bound⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A successful write to a nonempty selector path cannot change any
other root value or live bit. -/
theorem nested_write_other_root {st s : St} {a : Base.At} {v : Val}
    (write : st.write a v = .ok s) (nested : a.way ≠ []) (other : o ≠ a.o) :
    s.read {o := o} = st.read {o := o} := by
  have size := (write_objs write).1
  by_cases bound : o < st.objs.length
  · have ho : st.objs[o]? = some st.objs[o] := List.getElem?_eq_getElem bound
    obtain ⟨b',hb',_,hv⟩ := (write_objs write).2 o _ ho
    have hl := nested_write_lasts write nested o _ b' ho hb'
    rcases hv with ⟨_,hv⟩ | ⟨bad,_,_⟩
    · simp only [St.read,St.obj,ho,hb',hl,bind]; split <;> simp [Got.bind,hv]
    · exact (other bad).elim
  · have ho : st.objs[o]? = none := List.getElem?_eq_none (by omega)
    have hs : s.objs[o]? = none := List.getElem?_eq_none (by omega)
    simp [St.read,St.obj,ho,hs,bind,Got.bind]

theorem root_ref_not_list {st : St} {a : Base.At} {o : Nat} {l : List Val} {k : Nat}
    (hr : st.read {o := o} = .ok (.ref z w wr sl born nd))
    (hl : st.read a = .ok (.list l k)) : o ≠ a.o := by
  intro eq
  subst o
  obtain ⟨obj,hobj,hlive,hget⟩ := read_get hr
  obtain ⟨obj',hobj',_,hget'⟩ := read_get hl
  rw [hobj] at hobj'; cases hobj'
  simp only [Val.get,Got.ok.injEq] at hget
  rw [hget] at hget'
  cases hway : a.way with
  | nil => simp [hway,Val.get] at hget'
  | cons y ys => cases y <;> simp [hway,Val.get,Val.sel,Got.bind] at hget'

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem place_more_after {ρ : Env} {st s : St} {p : Place} {a : Base.At} {x : Val}
    {l : List Val} {k : Nat}
    (more : MorePlace p) (hp : st.place ρ p = .ok (a,st))
    (hr : st.read a = .ok (.list l k))
    (write : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    s.place ρ p = .ok (a,s) := by
  rcases more with parts | ⟨w,way,parts⟩
  · exact (place_parts_replay parts hp).1
  · obtain ⟨o,root,h0⟩ := place_ok hp
    rw [way] at h0
    simp only [St.at_,bind] at h0
    obtain ⟨v,hv,h0⟩ := Got.bind_ok h0
    cases v <;> try (simp at h0; done)
    rename_i z ws wr sl born nd
    have other : o ≠ a.o := root_ref_not_list hv hr
    have he := nested_write_other_root write (by simp) (show o ≠ a.o from other)
    have hv' : s.read {o := o} = .ok (.ref z ws wr sl born nd) := he.trans hv
    have path := (at_parts_replay parts h0 (s := s)).1
    rcases root with ho | ⟨r,ho,hx⟩
    · simp only [St.place,ho,way,bind,Got.bind,St.at_,hv']
      exact path
    · simp only [St.place,ho,way,Env.obj,hx,bind,Got.bind,St.at_,hv']
      exact path

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def lastPlace (p : Place) : Place := {p with way := p.way ++ [.elem .last]}

def lastFound (c : Cx) (r : Found) : Found :=
  r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2

/-- In the strengthened place syntax, the stepOn prefix does not use the
rest of the place: a field does not inspect it, and a dereference
inspects only the root for cares. -/
theorem stepOn_root {p q : Place} {names : Bool} {k : Nat} {r : Found} {s : Step}
    (root : p.root = q.root) (shape : (∃ n, s = .part n) ∨ s = .to) :
    stepOn p names k r s = stepOn q names k r s := by
  rcases shape with ⟨n,rfl⟩ | rfl
  · rfl
  · unfold stepOn cares
    rw [root]

theorem stepsOn_last_prefix {c : Cx} {p q : Place} {w : List Step} {k : Nat}
    {r : Found} {names : Bool}
    (root : p.root = q.root) (shape : ∀ s ∈ w, (∃ n, s = .part n) ∨ s = .to) :
    stepsOn p names k r (w ++ [.elem .last]) c =
      (do let rr ← stepsOn q names k r w
          pure (lastFound c rr)) c := by
  induction w generalizing k r with
  | nil => rfl
  | cons s w ih =>
    simp only [List.cons_append,stepsOn,bind,ReaderT.bind,StateT.bind]
    rw [stepOn_root root (shape s (List.mem_cons_self ..))]
    funext st
    simp only [StateT.bind,bind]
    generalize he : stepOn q names k r s c st = z
    cases z with
    | mk r' st' =>
      try dsimp only
      exact congrFun (ih (k := k+1) (r := r') (fun s hs => shape s (List.mem_cons_of_mem _ hs))) st'

theorem lastFound_way {c : Cx} {g : Call} {ρ : Env} {a : Base.At} {r : Found}
    {room k : Nat} {t : Ty}
    (ty : r.ty = .list room t) (bare : r.bare = false)
    (D : g.S.D = c.D) (addrTy : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (loan : ∃ q ∈ r.at_, Way g ρ q false a.o a.way) :
    ∃ q ∈ (lastFound c r).at_, Way g ρ q false a.o (a.way ++ [.idx k]) := by
  obtain ⟨q,hq,hway⟩ := loan
  let s := (Ty.elem_ c.D false (.list room t)).1
  have hs : OneStep g.S.D false (.list room t) s (.idx k) := by
    simp [s,Ty.elem_,OneStep,Stp,cellOf,D]
  have hty : tySel g.S.D (.list room t) (.idx k) = some t := rfl
  have h' := way_step hway addrTy hs hty
  refine ⟨{q with way := Ku.Judge.S.join q.way [s]},?_,h'⟩
  simp only [lastFound,Found.on,bare,ty]
  exact List.mem_map_of_mem hq

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem usable_noop {c : Cx} {w : W} {x : Nat}
    (full : (w.f.vs.getD x {}).has = .full) : usable x c w = ((),w) := by
  have full' : (w.f.vs[x]?.getD {}).has = .full := by simpa only [Array.getD_eq_getD_getElem?] using full
  simp [usable,vf,bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,
    liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure,full']

theorem begun_last_eq {c : Cx} {w : W} {p : Place}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    begun (lastPlace p) c w = begun p c w := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => rfl
    | var x =>
      cases way with
      | nil =>
        simp only [lastPlace,List.nil_append,begun,List.isEmpty_cons,List.isEmpty_nil,Bool.false_eq_true,ite_false,ite_true]
        exact usable_noop (full x rfl)
      | cons q w => rfl

theorem touch_lastFound (c : Cx) (r : Found) :
    (lastFound c r).at_.forM (fun a => touch a.loc) = r.at_.forM (fun a => touch a.loc) := by
  simp [lastFound,Found.on,List.forM_map]

theorem find_last_eq {c : Cx} {w : W} {p : Place} (shape : MorePlace p)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    find (lastPlace p) false c w =
      (lastFound c (find p false c w).1,(find p false c w).2) := by
  have hs : ∀ s ∈ p.way, (∃ n, s = .part n) ∨ s = .to := by
    intro s h
    rcases shape with parts | ⟨l,hl,parts⟩
    · exact .inl (parts s h)
    · rw [hl] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (parts s h)
  unfold find
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read]
  rw [begun_last_eq full]
  generalize hb : begun p c w = z
  cases z with
  | mk u s =>
    simp only [lastPlace]
    have eq := stepsOn_last_prefix (c := c) (p := lastPlace p) (q := p)
      (w := p.way) (k := 0) (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]}) (names := false) rfl hs
    simp only [lastPlace] at eq
    rw [eq]
    simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    generalize he : stepsOn p false 0 {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]} p.way c s = z
    cases z with
    | mk r s' =>
      try dsimp only
      rw [touch_lastFound]
      generalize he' : (r.at_.forM fun a => touch a.loc) c s' = zz
      cases zz
      rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {S : World} {T : Objs} {v v' : Val} {t u : Ty} {w : List Sel} {l l' : List Val} {old new : Nat}

theorem set_list_fit (h : Fits S false T v t) (hs : tyAt S.D t w = some u) (hx : Fits S false T (.list l' new) u) (read : v.get w = .ok (.list l old)) (he : v.set w (.list l' new) = .ok v') : Fits S false T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w (.list l' new)).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fits S false T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w (.list l' new) with
          | bad => rw [h4] at h3; simp at h3
          | stop => rw [h4] at h3; simp at h3
          | ok y' =>
            rw [h4] at h3
            simp only [Got.ok.injEq] at h3
            have yr : y.get w = .ok (.list l old) := by simpa only [Val.get,h2,Got.bind] using read
            have hn : y ≠ .none := by
              intro eq
              subst y
              cases w with
              | nil => cases yr
              | cons s r => cases s <;> simp [Val.get,Val.sel,Got.bind] at yr
            have hf := (sel_fits h h1 h2).resolve_left (fun h => hn h.1)
            exact ⟨y', ih hf hs yr h4, h3.symm⟩
      cases h with
      | none => simp [Val.set] at he
      | int => cases s <;> simp [Val.set] at he
      | junk => cases s <;> simp [Val.set] at he
      | mark => cases s <;> simp [Val.set] at he
      | lent => cases s <;> simp [Val.set] at he
      | shared => cases s <;> simp [Val.set] at he
      | slice => cases s <;> simp [Val.set] at he
      | zero => cases s <;> simp [Val.set] at he
      | code => cases s <;> simp [Val.set] at he
      | tup hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .tup (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | own hk hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .own hk (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | arr hn h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .arr (by rw [List.length_set]; exact hn) fun v hv => ?_
          rcases List.mem_or_eq_of_mem_set hv with h2 | rfl
          · exact h v h2
          · exact hy
        | in_ => simp [tySel] at h1
      | list hn hk h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .list (by rw [List.length_set]; exact hn) (by rw [List.length_set]; exact hk) fun m v h2 h3 => ?_
          rcases set_get h3 with ⟨rfl, rfl⟩ | h3
          · exact hy
          · exact h m v h2 h3
        | in_ => simp [tySel] at h1
      | alt ht hl h =>
        have put : ∀ n y, (∀ c, _ = some c → c = t1) → Fits S false T y t1 → Fits S false T (.alt _ (List.set _ n y)) (.enum _ _) := fun n y hn hy =>
          .alt ht (by rw [List.length_set]; exact hl) (fun m v t h2 h3 => by
            rcases set_get h2 with ⟨rfl, rfl⟩ | h2
            · rw [hn t h3]; exact hy
            · exact h m v t h2 h3)
        cases s with
        | idx n => simp [tySel] at h1
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          exact put n y (fun c h2 => by rw [part_all h1 (List.mem_of_getElem? ht)] at h2; cases h2; rfl) hy
        | in_ i n raw =>
          simp only [Val.set] at he
          split at he
          · rename_i e; subst e
            obtain ⟨y, hy, rfl⟩ := one rfl he
            simp only [tySel, ht, Option.bind] at h1
            refine put n y (fun c h2 => ?_) hy
            rw [h2] at h1; dsimp only at h1; split at h1
            · cases h1; rfl
            · simp at h1
          · rename_i hn
            cases raw with
            | none => simp at he
            | some raw =>
              have hr : raw.junk.get w = .ok (.list l old) := by
                simpa [Val.get,Val.sel,hn,Got.bind] using read
              have hh := (junk_no_list raw).get hr
              cases hh

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem list_slot_set_whole {v v' x : Val} {w : List Sel} {l : List Val} {k : Nat}
    (read : v.get w = .ok (.list l k)) (bound : k < l.length)
    (write : v.set (w ++ [.idx k]) x = .ok v') :
    v.set w (.list (l.set k x) k) = .ok v' := by
  induction w generalizing v v' with
  | nil =>
    cases read
    simp only [List.nil_append,Val.set,Val.sel,bind,Got.bind] at write
    have hn : nth l k .outside = .ok l[k] := by simp [nth,List.getElem?_eq_getElem bound]
    rw [hn] at write
    simpa [Got.bind,Val.set] using write
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok read
    simp only [List.cons_append] at write
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    case alt.in_ t l0 tag j raw =>
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at write ⊢
        obtain ⟨u',hset,ee⟩ := Got.bind_ok write
        cases ee
        rw [ih hget hset]
      · cases raw with
        | none => simp [Val.sel,he] at hu
        | some r =>
          simp [Val.sel,he] at hu
          subst u
          have hh := (junk_no_list r).get hget
          cases hh
    all_goals
      simp only [Val.set,hu,bind,Got.bind] at write ⊢
      obtain ⟨u',hset,ee⟩ := Got.bind_ok write
      cases ee
      rw [ih hget hset]

theorem list_slot_fit {S : World} {T : Objs} {l : List Val} {k room : Nat} {t : Ty} {x : Val}
    (old : Fits S false T (.list l k) (.list room t))
    (fit : Fits S false T x t) : Fits S false T (.list (l.set k x) k) (.list room t) := by
  cases old with
  | list hl hk h =>
    refine .list (by rwa [List.length_set]) (by rwa [List.length_set]) fun m v hv he => ?_
    rcases set_get he with ⟨rfl,rfl⟩ | he
    · exact fit
    · exact h m v hv he

theorem list_slot_write_typed {S : World} {T : Objs} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {t : Ty} {x : Val}
    (old : Typed S T st) (mem : Mem S T st)
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (ty : tyAt S.D (T a.o).ty a.way = some (.list room t))
    (fit : Fits S false T x t)
    (hw : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    Typed S T s := by
  have aty : tyAt S.D (T a.o).ty (a.way ++ [.idx k]) = some t := by
    rw [tyAt_app,ty]; rfl
  have mem' := mem_write mem (fun _ => aty) (fits_relax fit) hw
  refine ⟨?_,mem'.node,fun i b hb ht => (mem'.text i b hb ht).1⟩
  obtain ⟨obj,hobj,hl,hget⟩ := read_get read
  intro i b' hb'
  have hi : i < st.objs.length := by rw [← (write_objs hw).1]; exact (List.getElem?_eq_some_iff.mp hb').1
  have hb : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨obj',ho',_,he⟩ := (write_objs hw).2 i _ hb
  rw [hb'] at ho'; cases ho'
  rcases he with ⟨_,he⟩ | ⟨rfl,_,he⟩
  · rw [he]; exact old.fits i _ hb
  · have notRootNone : obj.val ≠ .none := by
      intro he
      rw [he] at hget
      cases ha : a.way with
      | nil => simp [ha,Val.get] at hget
      | cons y ys => cases y <;> simp [ha,Val.get,Val.sel,Got.bind] at hget
    have oldRoot := (old.fits _ _ hobj).resolve_left notRootNone
    have oldList := get_fits oldRoot ty hget (by intro he; cases he)
    rw [hobj] at hb
    have eq := Option.some.inj hb
    rw [← eq] at he
    exact .inr (set_list_fit oldRoot ty (list_slot_fit oldList fit) hget (list_slot_set_whole hget bound he))

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Actual put cleanup carries its source value through clean/stands;
unlike ordinary doneE, this cleanup precedes the memory write. -/
def putCleanJ (gone : List (Nat × Bool)) (G : Judge.Got) : J Unit := do
  modify fun w => {w with gone}
  modify fun w => {w with held := [G.v]}
  gone.forM fun (x,m) => clean x m
  modify fun w => {w with held := []}
  stands G

def putPrepJ (c : Cx) (r : Found) : J Unit := do
  if ← isOwned r.ty then err "R2 what was there is lost"
  if arenaTy c.D r.ty then anew

def putWritesJ (r : Found) (G : Judge.Got) : J Unit := do
  let turn ← ofD (turns · r.ty)
  bringing [G.v] (for a in r.at_ do write a (.of turn) r.by_)

def putBaseJ (c : Cx) (p : Place) (r : Found) : J Judge.Base := do
  match p.root with
  | .var z =>
    if r.nodes == 1 && r.hops == 1 then
      let ms := (← get).f.marks
      return {loc := if (c.f.params ++ c.f.caught).contains z && !views c.D (← ty z) then .out z 1 else .node, young := ms.map (fun m => (m.var,m.young.contains (.var z))), sure := ms.filterMap fun m => if m.sure.contains z then some m.var else none}
    else return {}
  | _ => return {}

def putMoreJ (p : Place) : J Unit := do
  if p.way.getLast? == some (.elem .last) then
    upd fun f => {f with more := some {p with way := p.way.dropLast}}

def putNestedJ (p : Place) (x : Nat) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let _known := (← get : W).f.nums
  let G ← hand x
  putCleanJ gone G
  let r ← find p
  putPrepJ c r
  putWritesJ r G
  let base ← putBaseJ c p r
  putStoresJ r G base
  putMoreJ p

set_option maxHeartbeats 1000000 in
theorem put_nested_judge {node : Ku.Mean.Node} {p : Place} {x : Nat}
    (h : node.what = .put p x) (nested : p.way ≠ []) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = putNestedJ p x l := by
  unfold Ku.Judge.does putNestedJ putCleanJ putPrepJ putWritesJ putBaseJ putStoresJ putMoreJ
  rw [h]
  cases p with
  | mk root way =>
    cases way with
    | nil => exact (nested rfl).elim
    | cons y ys =>
      cases root <;>
      simp only [bind_assoc,judge_bind_ite,pure_bind] <;> rfl

def putHand (c : Cx) (w : W) (x : Nat) := hand x c w

def putCleanW (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) :=
  (putCleanJ gone (putHand c w x).1 c (putHand c w x).2).2

def putFind (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) (p : Place) :=
  find p false c (putCleanW c w x gone)

def putPrepW (c : Cx) (r : Found) (w : W) := (putPrepJ c r c w).2

def putWritesW (c : Cx) (r : Found) (G : Judge.Got) (w : W) := (putWritesJ r G c w).2

def putBaseW (c : Cx) (p : Place) (r : Found) (w : W) := (putBaseJ c p r c w)

def putPost (c : Cx) (w : W) (x : Nat) (gone : List (Nat × Bool)) (p : Place) :=
  let r := (putFind c w x gone p).1
  let f := (putFind c w x gone p).2
  let G := (putHand c w x).1
  let fw := putWritesW c r G (putPrepW c r f)
  let b := putBaseW c p r fw
  (putMoreJ p c (putStoresW c r G b.1 b.2)).2

theorem put_after {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {x : Nat}
    (hj : (c.f.evs.getD i default).what = .put p x) (nested : p.way ≠ [])
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = putPost c (reset w i) x e.gone p := by
  unfold judgeAfter
  rw [gone,put_nested_judge hj nested]
  rfl

theorem put_more_fact {p : Place} {c : Cx} {w : W}
    (last : p.way.getLast? = some (.elem .last)) :
    (putMoreJ p c w).2.f = {w.f with more := some {p with way := p.way.dropLast}} := by
  simp only [putMoreJ,last,beq_self_eq_true,ite_true]
  rfl

theorem put_base_unchanged {c : Cx} {p : Place} {r : Found} {w : W} :
    (putBaseW c p r w).2 = w := by
  unfold putBaseW putBaseJ
  cases p.root <;> try rfl
  split <;> rfl

theorem put_prep_plain {c : Cx} {r : Found} {w : W}
    (arena : arenaTy c.D r.ty = false) (ok : Ok c (putPrepW c r w)) :
    putPrepW c r w = w := by
  have eq : (putPrepJ c r c w).2 =
    (if c.D.own r.ty then (err "R2 what was there is lost" c w).2 else w) := by
    unfold putPrepJ
    simp only [arena, Bool.false_eq_true, ite_false]
    change ((if c.D.own r.ty then (do err "R2 what was there is lost"; pure ()) else pure ()) c w).2 = _
    split <;> rfl
  unfold putPrepW at ok ⊢
  rw [eq] at ok ⊢
  split
  · rename_i h
    simp only [h,ite_true] at ok
    exact ((tri_err (c := c) (P := fun _ => True) (Q := fun _ _ => False)
      (s := "R2 what was there is lost")).spec w trivial ok).elim
  · rfl

theorem put_writes_relation {c : Cx} {r : Found} {G : Judge.Got} {w : W}
    (ok : Ok c (putWritesW c r G w)) :
    Acts c r.at_ (turns c.D r.ty) w.f (putWritesW c r G w).f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧ Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans := by
  have h : Tri c (fun s => s.f = w.f) (bringing [G.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_))
      (fun _ s => Acts c r.at_ (turns c.D r.ty) w.f s.f ∧
      ∀ q ∈ r.at_, Told c q (.of (turns c.D r.ty)) ∧ Free c q (turns c.D r.ty) (fitG c.D r.ty G).v.loans) := by
    apply tri_bringing
    · intro s H hs; exact hs
    · intro s H hs; exact hs
    · intro H
      exact (tri_writes (c := c) (L := r.at_) (H := H ++ [G.v]) (f := w.f)
        (es := turns c.D r.ty) (by_ := r.by_)).post fun _ _ h =>
        ⟨h.1,fun q hq => ⟨(h.2 q hq).1,((h.2 q hq).2 G.v (by simp)).fit⟩⟩
  exact h.spec w rfl ok

theorem join_last_nonempty (w : List S) (a : S) : S.join w [a] ≠ [] := by
  cases w with
  | nil => simp [S.join]
  | cons b w =>
    cases w <;> cases b <;> cases a <;> simp [S.join]

theorem last_found_nonempty {c : Cx} {r : Found} {q : Loan}
    (h : q ∈ (lastFound c r).at_) : q.way ≠ [] := by
  simp only [lastFound,Found.on,List.mem_map] at h
  obtain ⟨b,_,rfl⟩ := h
  exact join_last_nonempty _ _

theorem put_stores_weak {c : Cx} {r : Found} {G : Judge.Got}
    {base : Judge.Base} {w : W}
    (nested : ∀ a ∈ r.at_, a.way ≠ [])
    (ok : Ok c (putStoresW c r G base w)) :
    Sto c r.at_ (fitG c.D r.ty G).v false w.f (putStoresW c r G base w).f ∧
      ∀ a ∈ r.at_, Kept c a (fitG c.D r.ty G).v := by
  have eq : putStoresJ r G base =
      (for a in r.at_ do store a G r.ty false false base) := by
    unfold putStoresJ
    apply forIn_same
    intro a ha b
    have e : a.way.isEmpty = false := by cases h : a.way <;> simp_all
    simp [e]
  have h := tri_stores (c := c) (L := r.at_) (G := G) (t := r.ty)
    (sure := false) (strong := false) (b := base) (f := w.f)
  unfold putStoresW at ok ⊢
  rw [eq] at ok ⊢
  exact h.spec w rfl ok

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem put_writes_more_none {c : Cx} {r : Found} {G : Judge.Got} {w : W}
    (nonempty : r.at_ ≠ []) (ok : Ok c (putWritesW c r G w)) :
    (putWritesW c r G w).f.more = none := by
  have h : Tri c (fun _ => True)
      (bringing [G.v] (for a in r.at_ do write a (.of (turns c.D r.ty)) r.by_)) fun _ w => w.f.more = none := by
    apply tri_bringing
    · intro _ _ _; trivial
    · intro w H hw; exact hw
    · intro H
      exact (tri_put_writes_none (c := c) (L := r.at_) (es := turns c.D r.ty) (by_ := r.by_) nonempty).pre fun _ _ => trivial
  exact h.spec w trivial ok

theorem put_more_none {c : Cx} {p : Place} {w : W} (last : p.way.getLast? ≠ some (.elem .last)) :
    (putMoreJ p c w).2 = w := by
  simp only [putMoreJ,beq_eq_false_iff_ne.mpr last,Bool.false_eq_true,ite_false]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def wholePutRest (c : Cx) (y x : Nat) (G : Judge.Got) : J Unit := do
  if arenaTy c.D (← ty y) then anew
  says y (match (← get).f.lit with | some (z,n) => if z == x then some n else none | none => none)
  let turnsOf ← ofD (turns · (c.f.types.getD y .void))
  if !(← mine (.var y)) then
    tell fun s => {s with writes := un s.writes [(.var y, [], turnsOf)]}
    if ← ofD (marky · (c.f.types.getD y .void)) then tell fun s => {s with swaps := un s.swaps [.var y]}
    store {loc := .var y} G (← ty y) false false

def wholePutTail (c : Cx) (known : Num.State) (y x : Nat) (G : Judge.Got) : J Unit := do
  gets y G
  countsAs known y x
  wholePutRest c y x G

def putLit (w : W) (x : Nat) := match w.f.lit with | some (z,n) => if z == x then some n else none | none => none

theorem whole_put_rest_mine {c : Cx} {s : W} {y x : Nat} {G : Judge.Got}
    (mine : c.f.mine.getD y true = true) (arena : arenaTy c.D (handTy c y) = false) :
    (wholePutRest c y x G c s).2 = (says y (putLit s x) c s).2 := by
  unfold wholePutRest putLit
  simp only [bind,ReaderT.bind,StateT.bind,ty,Ku.Judge.mine,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure]
  simp only [handTy] at arena
  rw [arena]
  simp only [Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,Ku.Judge.mine,
    read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,StateT.get,mine,Bool.not_true]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- For a path whose last selector is not an element, the put-only
widening of list bounds never takes effect. Earlier indices may include
any/near/var; both executions make the same choice. -/
theorem at_more_same_non_elem {ρ : Env} {st : St} {a : Base.At} {w : List Step}
    (last : ∀ i, w.getLast? ≠ some (.elem i)) :
    st.at_ ρ true a w = st.at_ ρ false a w := by
  induction w generalizing st a with
  | nil => rfl
  | cons x w ih =>
    have tail : ∀ i, w.getLast? ≠ some (.elem i) := by
      intro i hi
      apply last i
      cases w <;> simp_all
    cases x with
    | part j => exact ih tail
    | in_ j k raw => exact ih tail
    | to =>
      simp only [St.at_,bind]
      cases h : st.read a <;> simp only [Got.bind]
      rename_i v
      cases v <;> try rfl
      exact ih tail
    | elem i =>
      have hn : w.isEmpty = false := by
        cases w with
        | nil => exact (last i rfl).elim
        | cons => rfl
      cases i <;> simp only [St.at_,hn,Bool.and_false,Bool.false_eq_true,ite_false,ih tail]

theorem place_more_same_non_elem {ρ : Env} {st : St} {p : Place}
    (last : ∀ i, p.way.getLast? ≠ some (.elem i)) :
    st.place ρ p true = st.place ρ p false := by
  unfold St.place
  cases p.root with
  | glob o => exact at_more_same_non_elem last
  | var x =>
    simp only [bind]
    cases e : ρ.obj x <;> simp only [Got.bind]
    exact at_more_same_non_elem last

def ordinaryPutAfterClean (c : Cx) (w : W) (p : Place) (G : Judge.Got) :=
  let (r,f) := find p false c w
  let fw := putWritesW c r G (putPrepW c r f)
  let b := putBaseW c p r fw
  (putMoreJ p c (putStoresW c r G b.1 b.2)).2

theorem ordinaryPut_after {c : Cx} {w : W} {x : Nat} {gone : List (Nat × Bool)} {p : Place} :
    putPost c w x gone p =
      ordinaryPutAfterClean c (putCleanW c w x gone) p (putHand c w x).1 := rfl

def putAfterClean (c : Cx) (w : W) (p : Place) (G : Judge.Got) :=
  let (r,f) := find (lastPlace p) false c w
  let fw := putWritesW c r G (putPrepW c r f)
  let b := putBaseW c (lastPlace p) r fw
  (putMoreJ (lastPlace p) c (putStoresW c r G b.1 b.2)).2

theorem put_post_last {c : Cx} {w : W} {x : Nat} {gone : List (Nat × Bool)} {p : Place} :
    putPost c w x gone (lastPlace p) =
      putAfterClean c (putCleanW c w x gone) p (putHand c w x).1 := rfl

theorem last_kept {pr : Prog} {st : St} {ρ : Env} {k : Nat} {p : Place} :
    st.kept pr ρ k (lastPlace p) = .ok () := by
  cases p with
  | mk root way => cases root <;> cases way <;> rfl

theorem ordinary_kept {pr : Prog} {st : St} {ρ : Env} {k : Nat} {p : Place}
    (nested : p.way ≠ []) : st.kept pr ρ k p = .ok () := by
  cases p with
  | mk root way =>
    cases way with
    | nil => exact (nested rfl).elim
    | cons => cases root <;> rfl

/-- The actual bare-variable put write (after cleanup) coincides with
the existing C/E assignment to an already live slot. -/
theorem whole_put_set_eq {st : St} {ρ : Env} {y : Nat} {v : Val} {o : Nat} {b : Obj}
    (ho : ρ.lookup y = some o) (hb : st.objs[o]? = some b) (hl : b.live = true) :
    (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) =
      (Base.set st ρ y v).bind (fun (s,_) => .ok s) := by
  have read : st.read {o := o} = .ok b.val := by
    simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
  simp only [St.place,Env.obj,ho,St.at_,bind,Got.bind,Base.set,St.var,read]
  cases he : (st.loses b.val).write {o := o} v <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A weak store only expands the knowledge of existing values. If the
machine has already written the value (e.g. captured variable put),
no second machine write is required. H/I supply mark/number facts. -/
theorem weak_store_cov {c : Cx} {g : Call} {ρ : Env} {st : St} {L : List Loan}
    {A : VF} {f f' : Fact} (h : Cov g ρ st f)
    (sto : Sto c L A false f f') (aside : Aside g ρ st f') : Cov g ρ st f' := by
  have no : ∀ l, ¬ Whole c false L l := fun _ h => by cases h.1
  have out : ∀ l u, (l,u) ∈ f.outs → ∃ u', (l,u') ∈ f'.outs ∧
      (∀ a ∈ u.loans, a ∈ u'.loans) ∧ ((∀ w, u'.has ≠ .bad w) → ∀ w, u.has ≠ .bad w) := fun l u hu =>
    (sto.outs l u hu).resolve_left (no l)
  have stale : ∀ l ∈ f.stale, l ∈ f'.stale := fun l hl => (sto.stale l hl).resolve_left (no l)
  have renew : ∀ l ∈ f'.renew, l ∈ f.renew := fun l hl => (sto.renew l hl).resolve_left (no l)
  have fresh : ∀ n ∈ f'.fresh, n ∈ f.fresh := fun n hn => (sto.fresh n hn).resolve_left (no (.glob n))
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_
    ⟩
  · intro x o ho
    rw [sto.size]
    exact h.size x o ho
  · intro x hx
    exact h.there x ((sto.vs x).1.symm.trans hx)
  · intro x o b ho hb hl
    have hv := sto.vs x
    exact val_has (by rw [hv.1]; exact has_self) hv.2.1 hv.2.2.1 (h.vars x o b ho hb hl)
  · intro x d v hot lies r hr
    obtain ⟨a,ha,ht,hgood⟩ := h.outs x d v hot lies r hr
    refine ⟨a,?_,ht,?_⟩
    · rcases ha with e | ⟨u,hu,hl⟩
      · exact .inl e
      · obtain ⟨u',hu',hlo,_⟩ := out _ _ hu
        exact .inr ⟨u',hu',hlo _ hl⟩
    · intro ns old good hot'
      apply hgood (fun hs => ns (stale _ hs)) ?_ ?_ hot'
      · intro ho hn
        exact renew _ (old (sto.old.trans ho) hn)
      · intro u w hu hb
        obtain ⟨u',hu',_,hgood'⟩ := out _ _ hu
        exact hgood' (fun w => good _ w hu') w hb
  · intro x l hx; exact h.flags x l (sto.flags ▸ hx)
  · intro l v n e hl hot ns r hr premise
    apply h.stale l v n e hl hot (fun hs => ns (stale _ hs)) r hr
    intro ho hn
    rcases premise (sto.old.trans ho) hn with h1 | h2
    · exact .inl ⟨h1.1,fresh _ h1.2⟩
    · exact .inr (renew _ h2)
  · exact sto.asked.symm ▸ h.asked

def captureStoreJ (c : Cx) (y : Nat) (G : Judge.Got) : J Unit := do
  let turnsOf := turns c.D (handTy c y)
  tell fun s => {s with writes := un s.writes [(.var y,[],turnsOf)]}
  if marky c.D (handTy c y) then tell fun s => {s with swaps := un s.swaps [.var y]}
  store {loc := .var y} G (handTy c y) false false

theorem whole_put_rest_capture {c : Cx} {s : W} {y x : Nat} {G : Judge.Got}
    (mine : c.f.mine.getD y true = false) (arena : arenaTy c.D (handTy c y) = false) :
    (wholePutRest c y x G c s).2 = (captureStoreJ c y G c (says y (putLit s x) c s).2).2 := by
  unfold wholePutRest captureStoreJ putLit
  simp only [bind,ReaderT.bind,StateT.bind,ty,Ku.Judge.mine,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure]
  simp only [handTy] at arena
  rw [arena]
  simp only [Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,Ku.Judge.mine,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,StateT.get,mine,Bool.not_false,ite_true]
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,handTy]
  generalize hs : says y (match s.f.lit with | some (z,n) => if z == x then some n else none | none => none) c s = p
  cases p with
  | mk a b =>
    dsimp only
    generalize ht : (tell fun s => {s with writes := un s.writes [(.var y,[],turns c.D (c.f.types.getD y .void))]}) c b = z
    cases z with
    | mk _ s' =>
      by_cases hm : marky c.D (c.f.types.getD y .void) = true <;>
        simp only [hm,ite_true,ite_false,Bool.false_eq_true,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] <;> rfl

theorem captureStore_relation {c : Cx} {w : W} {y : Nat} {G : Judge.Got}
    (ok : Ok c (captureStoreJ c y G c w).2) :
    Sto c [{loc := .var y}] (fitG c.D (handTy c y) G).v false w.f (captureStoreJ c y G c w).2.f ∧
      (captureStoreJ c y G c w).2.f.more = w.f.more := by
  have tellW : Tri c (fun s => s.f = w.f) (tell fun s => {s with writes := un s.writes [(.var y,[],turns c.D (handTy c y))]}) fun _ s => s.f = w.f := by
    apply tri_tell
    · intro s; exact ⟨fun _ h => h,fun _ h => h,fun _ h => mem_un.mpr (.inl h),fun _ h => h, fun _ h => h⟩
    · intro s h _; exact h
  let q : Loan := {loc := .var y}
  have hstore : Tri c (fun s => s.f = w.f) (store q G (handTy c y) false false) fun _ s =>
      Sto c [q] (fitG c.D (handTy c y) G).v false w.f s.f ∧ s.f.more = w.f.more := by
    refine ⟨(tri_store (c := c) (a := q) (f := w.f) (G := G) (t := handTy c y) (strong := false) (sure := false) (b := {})).mono,?_⟩
    intro s h he
    exact ⟨((tri_store (c := c) (a := q) (f := w.f) (G := G) (t := handTy c y) (strong := false) (sure := false) (b := {})).spec s h he).1,
      (tri_store_more (c := c) (a := q) (G := G) (t := handTy c y) (strong := false) (sure := false) (base := {}) (m := w.f.more)).spec s (congrArg Fact.more h) he⟩
  have hk : Tri c (fun s => s.f = w.f) (captureStoreJ c y G) fun _ s =>
      Sto c [q] (fitG c.D (handTy c y) G).v false w.f s.f ∧ s.f.more = w.f.more := by
    unfold captureStoreJ
    exact by_seq tellW fun _ =>
      tri_ite (fun _ => by_seq (tri_tell (fun _ => ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h⟩) fun _ h _ => h) fun _ => hstore)
        fun _ => hstore
  exact hk.spec w rfl ok

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 200000

def wholePutJ (y x : Nat) (l : List (Nat × Bool)) : J Unit := do
  let c ← read
  let known := (← get).f.nums
  let G ← hand x
  putCleanJ l G
  wholePutTail c known y x G

theorem put_whole_judge {node : Ku.Mean.Node} {y x : Nat}
    (h : node.what = .put ⟨.var y,[]⟩ x) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = wholePutJ y x l := by
  unfold Ku.Judge.does wholePutJ putCleanJ wholePutTail wholePutRest
  rw [h]
  rfl

def wholePutPost (c : Cx) (w : W) (y x : Nat) (l : List (Nat × Bool)) :=
  (wholePutTail c w.f.nums y x (putHand c w x).1 c (putCleanW c w x l)).2

theorem whole_run_generic (c : Cx) (w : W) (m : J Judge.Got)
    (clean : Judge.Got → J Unit) (tail : Cx → Num.State → Judge.Got → J Unit) :
    ((do
      let c ← read
      let known := (← get : W).f.nums
      let G ← m
      clean G
      tail c known G) c w).2 =
      (tail c w.f.nums (m c w).1 c (clean (m c w).1 c (m c w).2).2).2 := by
  rfl

theorem whole_put_run {c : Cx} {w : W} {y x : Nat} {l : List (Nat × Bool)} :
    (wholePutJ y x l c w).2 = wholePutPost c w y x l :=
  whole_run_generic c w (hand x) (putCleanJ l) (fun c n G => wholePutTail c n y x G)

theorem put_whole_after {c : Cx} {i : Nat} {w : W} {e : Ev} {y x : Nat}
    (hj : (c.f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = wholePutPost c (reset w i) y x e.gone := by
  unfold judgeAfter
  rw [gone,put_whole_judge hj]
  exact whole_put_run

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure PutWholeSide (c : Cx) (g : Call) (k : Nat) (ρ : Env)
    (st : St) (w : W) (d : List Nat) (y x : Nat) (v : Val) (G : Judge.Got) (known : Num.State) : Prop where
  mine : g.mine y = true
  dest : ExistingSlot c g ρ st y d
  world : g.S.ty k y = handTy c y
  ready : ScalarReady (g.S.ty k y) v
  aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f
  numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
    ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν
  literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z

theorem whole_mine_kept {pr : Prog} {st : St} {ρ : Env} {k y : Nat} {fn : Fun}
    (hf : pr.funs[k]? = some fn) (mine : y ∈ fn.mine) :
    st.kept pr ρ k ⟨.var y,[]⟩ = .ok () := by
  simp [St.kept,Prog.solo,hf,mine]

theorem whole_put_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : ExistingSlot c g ρ st y d) (mine : g.mine y = true)
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f)
    (numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
      ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν)
    (literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z)
    :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place live mine
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_set_core h live fit ready world said full (dest.base live mine) ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hat,hlive⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : AtCore c g r s wc.f := hn.symm ▸ at_nums_core hat (numbers s he)
  have hflag := def_says_core hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have mineC : c.f.mine.getD y true = true := (hat.typ.mine y).symm.trans mine
  have e : (wholePutTail c known y x G c w).2 = (says y (putLit wc x) c wc).2 := by
    change (wholePutRest c y x G c wc).2 = _
    exact whole_put_rest_mine mineC arena
  have ha : AtCore c g r s (wholePutTail c known y x G c w).2.f := by
    rw [e,says_fact]
    exact hflag
  exact ⟨ha,hlive⟩

def PutCarryCleanCore (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (gone : List (Nat × Bool)) (v : Val) (t : Ty) (G : Judge.Got) (d : List Nat) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Said g ρ st v t G.v →
  Fits g.S false g.T v t → G.v.has = .full →
  Ok c (putCleanJ gone G c w).2 →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ AtCore c g' ρ s (putCleanJ gone G c w).2.f ∧
      Live S g' k ρ s d ∧ Said g' ρ s v t G.v ∧ Fits g'.S false g'.T v t

theorem captured_put_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (fit : Fits g.S false g.T v (g.S.ty k y)) (ready : ScalarReady (g.S.ty k y) v)
    (world : g.S.ty k y = handTy c y)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (dest : BaseExistingSlot c g ρ st y) (mine : g.mine y = false)
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f)
    (numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
      ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν)
    (literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z)
    (okStore : Ok c (wholePutTail c known y x G c w).2)
    (storeAside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (wholePutTail c known y x G c w).2.f) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨o,b,ho,hb,hl⟩ := dest.place
  suffices hh : Safe ((Base.set st ρ y v).bind (fun (s,_) => .ok s))
      (fun s => AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d) by
    exact (whole_put_set_eq (v := v) ho hb hl).symm ▸ hh
  refine Safe.bind (existing_set_core h live fit ready world said full dest ok aside) fun (s,r) he hs => ?_
  obtain ⟨rfl,hval,hat,hlive⟩ := hs
  let wc := (countsAs known y x c (gets y G c w).2).2
  let ws := (says y (putLit wc x) c wc).2
  have hn : wc.f = {(gets y G c w).2.f with nums := wc.f.nums} := countsAs_only
  have hat' : AtCore c g r s wc.f := hn.symm ▸ at_nums_core hat (numbers s he)
  have hflag := def_says_core hat' (fun z hz => by rw [literal z hz] at hval; exact hval)
  have hsays : ws.f = sayFact c wc.f y (putLit wc x) := says_fact
  have hsayAt : AtCore c g r s ws.f := hsays.symm ▸ hflag
  have mineC : c.f.mine.getD y true = false := (hat.typ.mine y).symm.trans mine
  have eq : (wholePutTail c known y x G c w).2 = (captureStoreJ c y G c ws).2 := by
    change (wholePutRest c y x G c wc).2 = _
    exact whole_put_rest_capture mineC arena
  obtain ⟨sto,remain⟩ := captureStore_relation (c := c) (w := ws) (G := G) (y := y) (by rwa [← eq])
  have cov := weak_store_cov hsayAt.cov sto (eq ▸ storeAside s he)
  have moreEq : (wholePutTail c known y x G c w).2.f.more = (gets y G c w).2.f.more := by
    rw [eq,remain,hsays]
    cases hz : putLit wc x <;> simp only [sayFact]
    all_goals change wc.f.more = _
    all_goals rw [hn]
  exact ⟨⟨eq.symm ▸ cov,hsayAt.typ,hsayAt.tab,fun p hp => hat.more p (moreEq.symm ▸ hp)⟩,hlive⟩

structure PutCaptureCoreSide (c : Cx) (g : Call) (k : Nat) (ρ : Env)
    (st : St) (w : W) (d : List Nat) (y x : Nat) (v : Val) (G : Judge.Got) (known : Num.State) : Prop where
  mine : g.mine y = false
  dest : BaseExistingSlot c g ρ st y
  world : g.S.ty k y = handTy c y
  ready : ScalarReady (g.S.ty k y) v
  aside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (gets y G c w).2.f
  numbers : ∀ s, Base.set st ρ y v = .ok (s,ρ) →
    ∃ ν, numOf ρ s ν ∧ Num.Holds (countsAs known y x c (gets y G c w).2).2.f.nums ν
  literal : ∀ z, putLit (countsAs known y x c (gets y G c w).2).2 x = some z → v = .int z
  storeAside : ∀ s, Base.set st ρ y v = .ok (s,ρ) → Aside g ρ s (wholePutTail c known y x G c w).2.f

theorem capture_kept_core {pr : Prog} {st : St} {ρ : Env} {k y : Nat} {fn : Fun}
    {c : Cx} {g : Call} {f : Fact} (hf : pr.funs[k]? = some fn) (h : AtCore c g ρ st f)
    (full : pr.solo k y && !(fn.mine.contains y) → (f.vs.getD y {}).has = .full) :
    st.kept pr ρ k ⟨.var y,[]⟩ = .ok () := by
  unfold St.kept; rw [hf]
  show (if (pr.solo k y && !fn.mine.contains y) = true then (do if (← st.var ρ y).isNone then Got.bad Why.empty else Got.ok ()) else Got.ok ()) = Got.ok ()
  split
  · rename_i he
    have hfull := full he
    obtain ⟨o,b,ho,hb,hl⟩ := h.cov.there y hfull
    have hval := (h.cov.vars y o b ho hb hl).full hfull
    have read : st.var ρ y = .ok b.val := by simp [St.var,Env.obj,St.read,St.obj,ho,hb,hl,bind,Got.bind,Val.get]
    simp only [read,bind,Got.bind]
    cases hv : b.val <;> simp_all [Val.isNone]
  · rfl

theorem whole_put_core_side {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (fit : Fits g.S false g.T v (handTy c y))
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (r : PutWholeSide c g k ρ st w d y x v G known) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d :=
  whole_put_after_clean_core h live (r.world.symm ▸ fit) r.ready r.world said full r.dest r.mine arena ok r.aside r.numbers r.literal

theorem captured_put_core_side {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {w : W} {d : List Nat} {y x : Nat} {v : Val} {G : Judge.Got} {known : Num.State}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (said : Said g ρ st v (handTy c y) G.v) (full : G.v.has = .full)
    (fit : Fits g.S false g.T v (handTy c y))
    (arena : arenaTy c.D (handTy c y) = false)
    (ok : Ok c (gets y G c w).2)
    (okStore : Ok c (wholePutTail c known y x G c w).2)
    (r : PutCaptureCoreSide c g k ρ st w d y x v G known) :
    Safe (do
      let (a,s) ← st.place ρ ⟨.var y,[]⟩ true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (wholePutTail c known y x G c w).2.f ∧ Live S g k ρ s d :=
  captured_put_after_clean_core h live (r.world.symm ▸ fit) r.ready r.world said full r.dest r.mine arena ok r.aside r.numbers r.literal okStore r.storeAside

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 4000000

theorem put_whole_mine_event_core {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (machineMine : y ∈ fn.mine)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) y) = false)
    (okGets : Ok (M.cx k) (gets y (putHand (M.cx k) (reset w i) x).1
      (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone)).2)
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutWholeSide (M.cx k) g' k ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        (M.dead k i) y x v (putHand (M.cx k) (reset w i) x).1 w.f.nums)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  change Safe (do
    s.kept pr ρ k ⟨.var y,[]⟩
    let (_,s') ← rest (.vars e.gone ρ) s
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  rw [whole_mine_kept hf machineMine]
  change Safe ((rest (.vars e.gone ρ) s).bind fun (_,s') => do
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  have fit : Fits g'.S false g'.T v (g'.S.ty k y) := (sameTy.trans r.world.symm) ▸ hfit'
  let c := M.cx k
  let wc := putCleanW c (reset w i) x e.gone
  let G := (putHand c (reset w i) x).1
  have hSaid : Said g' ρ s' v (handTy c y) G.v := sameTy ▸ hsaid'
  have hFit : Fits g'.S false g'.T v (handTy c y) := sameTy ▸ hfit'
  have hatw : AtCore c g' ρ s' wc.f := by
    show AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f
    unfold putCleanW; exact hat'
  have suffix := whole_put_core_side (S := M.S) (c := c) (g := g') (k := k) (ρ := ρ)
    (st := s') (w := wc) (d := M.dead k i) (y := y) (x := x) (v := v)
    (G := G) (known := w.f.nums) hatw hlive' hSaid hfull hFit arena okGets r
  have eq : judgeAfter (M.cx k) i w = wholePutPost (M.cx k) (reset w i) y x e.gone := put_whole_after hj gone
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (wholePutPost (M.cx k) (reset w i) y x e.gone).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have post : wholePutPost (M.cx k) (reset w i) y x e.gone = (wholePutTail c w.f.nums y x G c wc).2 := rfl
  exact Ku.Event.Safe.bind_then_pair
    (r := s'.place ρ ⟨.var y,[]⟩ true)
    (f := fun a s => (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v)
    (g := fun s => onE rest k e s ρ)
    (P := fun s => AtCore c g' ρ s (wholePutTail c w.f.nums y x G c wc).2.f ∧ Live M.S g' k ρ s (M.dead k i))
    suffix (fun s'' ⟨ha,hl⟩ => cont s'' (by rw [post]; exact ha) hl)

theorem put_whole_capture_event_core {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put ⟨.var y,[]⟩ x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (keptFull : pr.solo k y && !(fn.mine.contains y) →
      ((putHand (M.cx k) (reset w i) x).2.f.vs.getD y {}).has = .full)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (sameTy : handTy (M.cx k) x = handTy (M.cx k) y)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) y) = false)
    (okGets : Ok (M.cx k) (gets y (putHand (M.cx k) (reset w i) x).1
      (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone)).2)
    (okStore : Ok (M.cx k) (wholePutPost (M.cx k) (reset w i) y x e.gone))
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutCaptureCoreSide (M.cx k) g' k ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        (M.dead k i) y x v (putHand (M.cx k) (reset w i) x).1 w.f.nums)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  change Safe (do
    s.kept pr ρ k ⟨.var y,[]⟩
    let (_,s') ← rest (.vars e.gone ρ) s
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  rw [capture_kept_core hf hat keptFull]
  change Safe ((rest (.vars e.gone ρ) s).bind fun (_,s') => do
    let (a,s'') ← s'.place ρ ⟨.var y,[]⟩ true
    let was := match s''.read a with | .ok u => u | _ => .none
    onE rest k e (← (s''.loses was).write a v) ρ) _
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  have fit : Fits g'.S false g'.T v (g'.S.ty k y) := (sameTy.trans r.world.symm) ▸ hfit'
  let c := M.cx k
  let wc := putCleanW c (reset w i) x e.gone
  let G := (putHand c (reset w i) x).1
  have hSaid : Said g' ρ s' v (handTy c y) G.v := sameTy ▸ hsaid'
  have hFit : Fits g'.S false g'.T v (handTy c y) := sameTy ▸ hfit'
  have hatw : AtCore c g' ρ s' wc.f := by
    show AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f
    unfold putCleanW; exact hat'
  have suffix := captured_put_core_side (S := M.S) (c := c) (g := g') (k := k) (ρ := ρ)
    (st := s') (w := wc) (d := M.dead k i) (y := y) (x := x) (v := v)
    (G := G) (known := w.f.nums) hatw hlive' hSaid hfull hFit arena okGets okStore r
  have eq : judgeAfter (M.cx k) i w = wholePutPost (M.cx k) (reset w i) y x e.gone := put_whole_after hj gone
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (wholePutPost (M.cx k) (reset w i) y x e.gone).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have post : wholePutPost (M.cx k) (reset w i) y x e.gone = (wholePutTail c w.f.nums y x G c wc).2 := rfl
  exact Ku.Event.Safe.bind_then_pair
    (r := s'.place ρ ⟨.var y,[]⟩ true)
    (f := fun a s => (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v)
    (g := fun s => onE rest k e s ρ)
    (P := fun s => AtCore c g' ρ s (wholePutTail c w.f.nums y x G c wc).2.f ∧ Live M.S g' k ρ s (M.dead k i))
    suffix (fun s'' ⟨ha,hl⟩ => cont s'' (by rw [post]; exact ha) hl)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem list_slot_write_fit_core {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {x : Val} {t : Ty}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x ∧ Fits g.S false g.T x t := by
  obtain ⟨hr,hk⟩ := list_slot_write read bound write
  obtain ⟨obj,hobj,hl,hget⟩ := read_get hr
  have notRootNone : obj.val ≠ .none := by
    intro e
    rw [e] at hget
    cases aa : a.way with
    | nil => simp [aa,Val.get] at hget
    | cons y ys => cases y <;> simp [aa,Val.get,Val.sel,Got.bind] at hget
  have hf := get_fits ((typ.typed.fits _ _ hobj).resolve_left notRootNone) ty hget (by intro e; cases e)
  cases hf with
  | list h1 h2 h3 => exact ⟨hr,hk,h3 _ _ (.inl notNone) hk⟩

theorem more_of_list_slot_write_core {c : Cx} {g : Call} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p)
    (stable : MorePlace p)
    (replay : s.place ρ p = .ok (a,s)) : More g ρ s f := by
  obtain ⟨hr,hx,hfit⟩ := list_slot_write_fit_core read bound write typ ty notNone
  intro q eq
  rw [hm] at eq; cases eq
  refine ⟨stable,fun s' hs => ⟨a,l.set n x,n,room,t,x,?_,?_,ty,?_,hx,notNone,hfit⟩⟩
  · exact (place_stable_replay (by exact ⟨stable.no_random,fun i sure hi _ => (stable.no_index (.var i sure) hi).elim⟩) hs replay).1
  · simpa only [St.read,St.obj,hs] using hr
  · simpa using bound

theorem more_of_put_last_core {c : Cx} {g : Call} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (place : st.place ρ p = .ok (a,st)) (shape : MorePlace p)
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : TypCore c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p) : More g ρ s f :=
  more_of_list_slot_write_core read bound write typ ty notNone hm shape (place_more_after shape place read write)

theorem put_last_suffix_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st : St} {a : Base.At} {p : Place} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {v : Val} {q : Loan} {L : List Loan}
    {A : VF} {f f1 f2 : Fact}
    (at_ : AtCore c g ρ st f) (live : Live S g k ρ st d)
    (place : st.place ρ p = .ok (a,st)) (shape : MorePlace p)
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (fit : Fits g.S false g.T v t) (nonnull : v ≠ .none)
    (way : Way g ρ q false a.o (a.way ++ [.idx n]))
    (apart : Apart c g ρ q (turns g.S.D t))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ L) (said : Said g ρ st v t A)
    (full : A.has = .full) (act : Acts c L (turns g.S.D t) f f1)
    (free : Free c q (turns g.S.D t) A.loans) (store : Sto c L A false f1 f2)
    (kept : Kept c q A)
    (aside : ∀ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s → Aside g ρ s f2) :
    ∃ s, st.write {a with way := a.way ++ [.idx n],s := none} v = .ok s ∧
      AtCore c g ρ s {f2 with more := some p} ∧ Live S g k ρ s d := by
  let b : Base.At := {a with way := a.way ++ [.idx n],s := none}
  have hread : st.read b = .ok l[n] := by
    have hz : (.list l n : Val).get [.idx n] = .ok l[n] := by
      simp [Val.get,Val.sel,nth,List.getElem?_eq_getElem bound,Got.bind]
    exact read_app (by simpa using read) hz
  have nested : b.way ≠ [] := by simp [b]
  have bty : tyAt g.S.D (g.T b.o).ty b.way = some t := by
    simp only [b,tyAt_app,ty]; rfl
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr hread nested live.fine.mem bty fit way at_.tab apart node
  have cov := put_cov_nested at_.cov wr rely hq (by simp) said full act free store kept (.inl nested) (aside s hw)
  have typed := list_slot_write_typed at_.typ.typed live.fine.mem read bound ty fit hw
  have typ := nested_write_typ_core wr at_.typ typed nested
  have tab := nested_write_tab wr at_.tab rely said full kept
  have live' := live.write_core at_ (live.fine.write bty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  have more := more_of_put_last_core place shape read bound hw typ ty nonnull (f := {f2 with more := some p}) rfl
  have cov' : Cov g ρ s {f2 with more := some p} := {cov with}
  exact ⟨s,hw,⟨cov',typ,tab,more⟩,live'⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem put_last_find_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {room : Nat} {t : Ty}
    (h : AtCore c g ρ st w.f)
    (shape : MorePlace p) (ty : ReadType c g ρ p (.list room t) false)
    (ready : FindReady w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (ok : Ok c (find (lastPlace p) false c w).2) :
    Safe (st.place ρ (lastPlace p) true) fun (b,s) =>
      s = st ∧ ∃ a l k, st.place ρ p = .ok (a,st) ∧
      st.read a = .ok (.list l k) ∧ k < l.length ∧
      tyAt g.S.D (g.T a.o).ty a.way = some (.list room t) ∧
      b = {a with way := a.way ++ [.idx k],s := none} ∧
      (find (lastPlace p) false c w).1.ty = t ∧
      ∃ q ∈ (find (lastPlace p) false c w).1.at_, Way g ρ q false b.o b.way := by
  have eq := find_last_eq (c := c) (w := w) shape rootFull
  have okPrefix : Ok c (find p false c w).2 := by rwa [eq] at ok
  obtain ⟨_,hfind⟩ := (tri_find_core_ready h.tab h.typ h.cov ty ready rootFull).spec w rfl okPrefix
  rw [show st.place ρ (lastPlace p) true = _ from place_last_append shape]
  rcases hfind with stop | ⟨a,s,hs,hplace,found⟩
  · simp [stop,Got.bind,Safe]
  · rcases found with hfound | ⟨bad,_⟩
    · have es := (more_place_replay shape rfl hplace).2
      subst s
      obtain ⟨v,hv,hn,hhere⟩ := hfound.here
      have hty := here_ty hfound.here
      cases ha : a.s <;> simp only [ha] at hhere
      all_goals try contradiction
      have fit := hhere.2
      cases fit with
      | list hl hk hfit =>
        simp only [hplace,Got.bind]
        rename_i l k
        simp only [St.at_,bind,hv,Got.bind,ha,count,Nat.zero_add]
        by_cases bound : k < l.length
        · rw [ite_eq_left bound]
          have actual : (find (lastPlace p) false c w).1 = lastFound c (find p false c w).1 := by rw [eq]
          have rty := hfound.ty
          have bare := hfound.bare_
          refine ⟨rfl,a,l,k,rfl,hv,bound,hty,rfl,?_,?_⟩
          · simp [actual,lastFound,Found.on,Ty.elem_,bare,rty]
          · rw [actual]
            exact lastFound_way rty bare h.typ.D hty hfound.loan
        · rw [ite_eq_right bound]
          trivial
      | _ => simp_all [Ty.int]
    · cases bad

theorem put_last_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place}
    {room : Nat} {t : Ty} {v : Val} {G : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (shape : MorePlace p) (ty : ReadType c g ρ p (.list room t) false)
    (ready : FindReady w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (fit : Fits g.S false g.T v t) (nonnull : v ≠ .none)
    (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (rely : Rely c g ρ)
    (okFind : Ok c (find (lastPlace p) false c w).2)
    (arena : arenaTy c.D t = false)
    (okPrep : let (r,fw) := find (lastPlace p) false c w; Ok c (putPrepW c r fw))
    (okWrites : let (r,fw) := find (lastPlace p) false c w; Ok c (putWritesW c r G (putPrepW c r fw)))
    (okStores : let (r,fw) := find (lastPlace p) false c w
      let bw := putBaseW c (lastPlace p) r (putWritesW c r G (putPrepW c r fw))
      Ok c (putStoresW c r G bw.1 bw.2))
    (apart : ∀ q ∈ (find (lastPlace p) false c w).1.at_, Apart c g ρ q (turns g.S.D t))
    (node : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (aside : ∀ a s s', st.place ρ (lastPlace p) true = .ok (a,s) →
      (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
      Aside g ρ s' (putAfterClean c w p G).f) :
    Safe (do
      let (a,s) ← st.place ρ (lastPlace p) true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (putAfterClean c w p G).f ∧ Live S g k ρ s d := by
  refine Safe.bind (put_last_find_core at_ shape ty ready rootFull okFind) fun (b,s) hp hs => ?_
  obtain ⟨rfl,a,l,n,place,read,bound,aty,rfl,rty,q,hq,way⟩ := hs
  let r := (find (lastPlace p) false c w).1
  let fw := (find (lastPlace p) false c w).2
  have fweq : fw.f = w.f := (find_f (c := c) (p := lastPlace p) (f := w.f)).spec w rfl okFind
  have prep : putPrepW c r fw = fw := put_prep_plain (by rwa [rty]) okPrep
  let ww := putWritesW c r G (putPrepW c r fw)
  let bw := putBaseW c (lastPlace p) r ww
  have be : bw.2 = ww := put_base_unchanged
  let sw := putStoresW c r G bw.1 bw.2
  obtain ⟨acts,free⟩ := put_writes_relation (c := c) (r := r) (G := G) (w := putPrepW c r fw) okWrites
  have he : r = lastFound c (find p false c w).1 := by
    dsimp only [r]
    rw [find_last_eq shape rootFull]
  obtain ⟨store,kept⟩ := put_stores_weak (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2)
    (fun q hq => last_found_nonempty (he ▸ hq)) okStores
  have A := rty ▸ acts
  have hf : (putPrepW c r fw).f = w.f := by rw [prep,fweq]
  rw [hf,← at_.typ.D] at A
  have E := rty ▸ store
  have E' : Sto c r.at_ (fitG c.D t G).v false ww.f sw.f := by
    change Sto c r.at_ (fitG c.D t G).v false ww.f (putStoresW c r G bw.1 bw.2).f
    have e := congrArg W.f be
    rw [← e]
    exact E
  have fr := rty ▸ (free q hq).2
  have fr' : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by simpa only [at_.typ.D] using fr
  have hkept := rty ▸ kept q hq
  let b : Base.At := {a with way := a.way ++ [.idx n],s := none}
  let was := match s.read b with | .ok u => u | _ => .none
  let s0 := s.loses was
  have same : Same s s0 := same_loses
  have placed : s0.place ρ p = .ok (a,s0) := (more_place_replay shape same.objs place).1
  have read' : s0.read a = .ok (.list l n) := same.read.trans read
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit (Ku.Event.same_said same said)
  have endFact : (putAfterClean c w p G).f = {sw.f with more := some p} := by
    change (putMoreJ (lastPlace p) c sw).2.f = _
    rw [put_more_fact (by simp [lastPlace])]
    cases p
    simp [lastPlace]
  obtain ⟨s',write,hAt,hLive⟩ := put_last_suffix_core (at_.same same) (live.same same)
    placed shape read' bound aty fit nonnull way (apart q hq)
    (fun h r hr => ⟨same.there.mpr (node b s hp h r hr).1,(node b s hp h r hr).2⟩)
    rely hq fitted (hhas.trans full) A fr' E' hkept
    (fun s' hw => by
      have ha := aside b s s' hp hw
      rw [endFact] at ha
      exact ⟨⟨ha.1.marks,ha.1.made,ha.1.classes,ha.1.last⟩,ha.2⟩)
  change Safe (s0.write b v) _
  rw [write]
  exact ⟨endFact.symm ▸ hAt,hLive⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

structure PutLastCoreSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (room : Nat) (t : Ty) (v : Val) (G : Judge.Got) : Prop where
  ty : ReadType c g ρ p (.list room t) false
  ready : FindReady w.f p
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  rely : Rely c g ρ
  apart : ∀ q ∈ (find (lastPlace p) false c w).1.at_, Apart c g ρ q (turns g.S.D t)
  node : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  aside : ∀ a s s', st.place ρ (lastPlace p) true = .ok (a,s) →
    (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
    Aside g ρ s' (putAfterClean c w p G).f

theorem put_last_event_core {pr : Prog} {rest : Rest} {fuel k i room x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put (lastPlace p) x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put (lastPlace p) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (shape : MorePlace p)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) x) = false)
    (okFind : let wc := putCleanW (M.cx k) (reset w i) x e.gone
      Ok (M.cx k) (find (lastPlace p) false (M.cx k) wc).2)
    (okPrep : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc; Ok c (putPrepW c r fw))
    (okWrites : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw)))
    (okStores : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find (lastPlace p) false c wc
      let bw := putBaseW c (lastPlace p) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2))
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutLastCoreSide (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        p room (handTy (M.cx k) x) v (putHand (M.cx k) (reset w i) x).1)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  simp only [last_kept,bind,Got.bind]
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  let suffix :=  put_last_after_clean_core hat' hlive' shape r.ty r.ready r.rootFull hfit' hnone hsaid' hfull r.rely
    okFind arena okPrep okWrites okStores r.apart r.node r.aside
  have eq : judgeAfter (M.cx k) i w = putAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1 := by
    rw [put_after hj (by simp [lastPlace]) gone,put_post_last]
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (putAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have hlocal := Safe.bind suffix (fun s'' _ ⟨hat'',hlive''⟩ => cont s'' hat'' hlive'')
  cases hp : s'.place ρ (lastPlace p) true with
  | bad why => simpa [bind,Got.bind,hp] using hlocal
  | stop => trivial
  | ok as =>
    cases as with
    | mk a s0 =>
      cases hr : s0.read a <;> simpa only [bind,Got.bind,hp,hr] using hlocal

theorem ordinary_put_after_clean_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place}
    {t : Ty} {v : Val} {G : Judge.Got}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false)
    (ready : FindReady w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (fit : Fits g.S false g.T v t)
    (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (rely : Rely c g ρ)
    (placeEq : st.place ρ p true = st.place ρ p false)
    (notLast : p.way.getLast? ≠ some (.elem .last))
    (nested : ∀ a s, st.place ρ p true = .ok (a,s) → a.way ≠ [])
    (okFind : Ok c (find p false c w).2)
    (arena : arenaTy c.D t = false)
    (okPrep : let (r,fw) := find p false c w; Ok c (putPrepW c r fw))
    (okWrites : let (r,fw) := find p false c w; Ok c (putWritesW c r G (putPrepW c r fw)))
    (okStores : let (r,fw) := find p false c w
      let bw := putBaseW c p r (putWritesW c r G (putPrepW c r fw))
      Ok c (putStoresW c r G bw.1 bw.2))
    (apart : ∀ q ∈ (find p false c w).1.at_, Apart c g ρ q (turns g.S.D t))
    (node : ∀ a s, st.place ρ p true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (aside : ∀ a s s', st.place ρ p true = .ok (a,s) →
      (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
      Aside g ρ s' (ordinaryPutAfterClean c w p G).f) :
    Safe (do
      let (a,s) ← st.place ρ p true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtCore c g ρ s (ordinaryPutAfterClean c w p G).f ∧ Live S g k ρ s d := by
  obtain ⟨fweq,hfnd⟩ := (tri_find_core_ready at_.tab at_.typ at_.cov ty ready rootFull).spec w rfl okFind
  rcases hfnd with stop | ⟨a,s,hs,hplace,found⟩
  · simp [placeEq,stop,bind,Got.bind,Safe]
  · have hp : st.place ρ p true = .ok (a,s) := placeEq.trans hplace
    simp only [hp,bind,Got.bind]
    rcases found with found | ⟨bad,_⟩
    · obtain ⟨u,hread,_,_⟩ := found.here
      have aty := here_ty found.here
      have rty := found.ty
      obtain ⟨q,hq,way⟩ := found.loan
      have nonempty : (find p false c w).1.at_ ≠ [] := by
        intro e; rw [e] at hq; cases hq
      let r := (find p false c w).1
      let fw := (find p false c w).2
      have prep : putPrepW c r fw = fw := put_prep_plain (by rwa [rty]) okPrep
      let ww := putWritesW c r G (putPrepW c r fw)
      let bw := putBaseW c p r ww
      have be : bw.2 = ww := put_base_unchanged
      let sw := putStoresW c r G bw.1 bw.2
      obtain ⟨acts,free⟩ := put_writes_relation (c := c) (r := r) (G := G) (w := putPrepW c r fw) okWrites
      obtain ⟨store,kept⟩ := put_stores_general (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
      have wrs := rty ▸ acts
      have hf : (putPrepW c r fw).f = w.f := by rw [prep]; exact fweq
      rw [hf,← at_.typ.D] at wrs
      have E := rty ▸ store
      have E' : Sto c r.at_ (fitG c.D t G).v (putStrong r) ww.f sw.f := by
        change Sto c r.at_ (fitG c.D t G).v (putStrong r) ww.f (putStoresW c r G bw.1 bw.2).f
        rw [← congrArg W.f be]; exact E
      have fr := rty ▸ (free q hq).2
      have fr' : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by simpa only [at_.typ.D] using fr
      have hkept := rty ▸ kept q hq
      have more : sw.f.more = none := by
        have sm := put_stores_more (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
        exact sm.trans ((congrArg (fun w : W => w.f.more) be).trans (put_writes_more_none (c := c) (r := r) (G := G) (w := putPrepW c r fw) nonempty okWrites))
      have endFact : (ordinaryPutAfterClean c w p G).f = sw.f :=
        congrArg W.f (put_more_none notLast)
      let s0 := s.loses u
      have same : Same st s0 := hs.trans same_loses
      have read' : s0.read a = .ok u := (same_loses (st := s) (v := u)).read.trans hread
      obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit (Ku.Event.same_said same said)
      obtain ⟨s',write,hAt,hLive⟩ := put_nested_suffix_core (at_.same same) (live.same same)
        read' (nested a s hp) aty fit way (apart q hq)
        (fun h r hr => ⟨same.there.mpr (node a s hp h r hr).1,(node a s hp h r hr).2⟩)
        rely hq fitted (hhas.trans full) wrs fr' E' hkept
        (fun s' hw => by
          have ha := aside a s s' hp (by simpa only [hread] using hw)
          rwa [endFact] at ha) more
      rw [hread]
      change Safe (s0.write a v) _
      rw [write]
      exact ⟨endFact.symm ▸ hAt,hLive⟩
    · contradiction

structure PutOrdinaryCoreSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (t : Ty) (v : Val) (G : Judge.Got) : Prop where
  ty : ReadType c g ρ p t false
  ready : FindReady w.f p
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  rely : Rely c g ρ
  apart : ∀ q ∈ (find p false c w).1.at_, Apart c g ρ q (turns g.S.D t)
  node : ∀ a s, st.place ρ p true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r
  nested : ∀ a s, st.place ρ p true = .ok (a,s) → a.way ≠ []
  aside : ∀ a s s', st.place ρ p true = .ok (a,s) →
    (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
    Aside g ρ s' (ordinaryPutAfterClean c w p G).f

theorem put_ordinary_event_core {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .put p x)
    (fresh : e.anew = false)
    (hj : ((M.cx k).f.evs.getD i default).what = .put p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (nested : p.way ≠ [])
    (last : ∀ i, p.way.getLast? ≠ some (.elem i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (putHand (M.cx k) (reset w i) x).2)
    (okClean : Ok (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone))
    (clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      PutCarryCleanCore M.S (M.cx k) k rest g ρ s (putHand (M.cx k) (reset w i) x).2
        e.gone v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1 (M.dead k i))
    (arena : arenaTy (M.cx k).D (handTy (M.cx k) x) = false)
    (okFind : let wc := putCleanW (M.cx k) (reset w i) x e.gone
      Ok (M.cx k) (find p false (M.cx k) wc).2)
    (okPrep : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc; Ok c (putPrepW c r fw))
    (okWrites : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw)))
    (okStores : let c := M.cx k; let wc := putCleanW c (reset w i) x e.gone
      let (r,fw) := find p false c wc
      let bw := putBaseW c p r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
      Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2))
    (side : ∀ g' s s' v z, Grown g g' →
      st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
      AtCore (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone).f →
      Live M.S g' k ρ s' (M.dead k i) →
      Said g' ρ s' v (handTy (M.cx k) x) (putHand (M.cx k) (reset w i) x).1.v →
      Fits g'.S false g'.T v (handTy (M.cx k) x) →
      PutOrdinaryCoreSide (M.cx k) g' ρ s' (putCleanW (M.cx k) (reset w i) x e.gone)
        p (handTy (M.cx k) x) v (putHand (M.cx k) (reset w i) x).1)
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [Ku.Event.put_machine hf he hw fresh]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh hs => ?_
  obtain ⟨hat,hlive,hsaid,hfull,hfit,hnone⟩ := hs
  simp only [ordinary_kept nested,bind,Got.bind]
  refine Safe.bind (clean v s hh hat hlive hsaid hfit hfull okClean) fun (z,s') hc ⟨g',hg,hat',hlive',hsaid',hfit'⟩ => ?_
  let r := side g' s s' v z hg hh hc hat' hlive' hsaid' hfit'
  let suffix :=  ordinary_put_after_clean_core hat' hlive' r.ty r.ready r.rootFull hfit' hsaid' hfull r.rely
    (place_more_same_non_elem last) (last .last) r.nested okFind arena okPrep okWrites okStores r.apart r.node r.aside
  have eq : judgeAfter (M.cx k) i w = ordinaryPutAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1 := by
    rw [put_after hj nested gone,ordinaryPut_after]
  have cont : ∀ s'', AtCore (M.cx k) g' ρ s'' (ordinaryPutAfterClean (M.cx k) (putCleanW (M.cx k) (reset w i) x e.gone) p (putHand (M.cx k) (reset w i) x).1).f →
      Live M.S g' k ρ s'' (M.dead k i) → Safe (onE rest k e s'' ρ) fun (v,s) => M.Ret k g v s := by
    intro s'' hat'' hlive''
    exact on_core_live_dead hg ((congrArg W.f eq).symm ▸ hat'') hlive'' dead guard selected edge
      (by intro q hbad; rw [hw] at hbad; cases hbad)
  have hlocal := Safe.bind suffix (fun s'' _ ⟨hat'',hlive''⟩ => cont s'' hat'' hlive'')
  cases hp : s'.place ρ p true with
  | bad why => simpa [bind,Got.bind,hp] using hlocal
  | stop => trivial
  | ok as =>
    cases as with
    | mk a s0 =>
      cases hr : s0.read a <;> simpa only [bind,Got.bind,hp,hr] using hlocal

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure MinePutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  machineMine : y ∈ fn.mine
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) y) = false
  okGets : Ok (B.M.cx k) (gets y (putHand (B.M.cx k) (reset w i) x).1
        (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)).2
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutWholeSide (B.M.cx k) g' k ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          (B.M.dead k i) y x v (putHand (B.M.cx k) (reset w i) x).1 w.f.nums
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem minePut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : MinePutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_whole_mine_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.machineMine site.agree site.move site.sameTy site.okHand site.okClean site.clean site.arena site.okGets site.side site.dead site.guard site.selected edge

structure CapturePutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put ⟨.var y,[]⟩ x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put ⟨.var y,[]⟩ x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  keptFull : pr.solo k y && !(fn.mine.contains y) →
        ((putHand (B.M.cx k) (reset w i) x).2.f.vs.getD y {}).has = .full
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  sameTy : handTy (B.M.cx k) x = handTy (B.M.cx k) y
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) y) = false
  okGets : Ok (B.M.cx k) (gets y (putHand (B.M.cx k) (reset w i) x).1
        (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)).2
  okStore : Ok (B.M.cx k) (wholePutPost (B.M.cx k) (reset w i) y x e.gone)
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutCaptureCoreSide (B.M.cx k) g' k ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          (B.M.dead k i) y x v (putHand (B.M.cx k) (reset w i) x).1 w.f.nums
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem capturePut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : CapturePutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_whole_capture_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.keptFull site.agree site.move site.sameTy site.okHand site.okClean site.clean site.arena site.okGets site.okStore site.side site.dead site.guard site.selected edge

structure LastPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  room : Nat
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put (lastPlace p) x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put (lastPlace p) x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  shape : MorePlace p
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
        Ok (B.M.cx k) (find (lastPlace p) false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc
        Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find (lastPlace p) false c wc
        let bw := putBaseW c (lastPlace p) r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
        Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutLastCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          p room (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lastPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LastPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_last_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.shape site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

structure OrdinaryPutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .put p x
  fresh : e.anew = false
  hj : ((B.M.cx k).f.evs.getD i default).what = .put p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  nested : p.way ≠ []
  last : ∀ i, p.way.getLast? ≠ some (.elem i)
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (putHand (B.M.cx k) (reset w i) x).2
  okClean : Ok (B.M.cx k) (putCleanW (B.M.cx k) (reset w i) x e.gone)
  clean : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        PutCarryCleanCore B.M.S (B.M.cx k) k rest g ρ s (putHand (B.M.cx k) (reset w i) x).2
          e.gone v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1 (B.M.dead k i)
  arena : arenaTy (B.M.cx k).D (handTy (B.M.cx k) x) = false
  okFind : let wc := putCleanW (B.M.cx k) (reset w i) x e.gone
        Ok (B.M.cx k) (find p false (B.M.cx k) wc).2
  okPrep : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find p false c wc; Ok c (putPrepW c r fw)
  okWrites : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find p false c wc
        Ok c (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
  okStores : let c := B.M.cx k; let wc := putCleanW c (reset w i) x e.gone
        let (r,fw) := find p false c wc
        let bw := putBaseW c p r (putWritesW c r (putHand c (reset w i) x).1 (putPrepW c r fw))
        Ok c (putStoresW c r (putHand c (reset w i) x).1 bw.1 bw.2)
  side : ∀ g' s s' v z, Grown g g' →
        st.hand ρ x (pr.solo k x) = .ok (v,s) → rest (.vars e.gone ρ) s = .ok (z,s') →
        AtCore (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone).f →
        Live B.M.S g' k ρ s' (B.M.dead k i) →
        Said g' ρ s' v (handTy (B.M.cx k) x) (putHand (B.M.cx k) (reset w i) x).1.v →
        Fits g'.S false g'.T v (handTy (B.M.cx k) x) →
        PutOrdinaryCoreSide (B.M.cx k) g' ρ s' (putCleanW (B.M.cx k) (reset w i) x e.gone)
          p (handTy (B.M.cx k) x) v (putHand (B.M.cx k) (reset w i) x).1
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem ordinaryPut_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : OrdinaryPutSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact put_ordinary_event_core site.hf site.he site.hw site.fresh site.hj site.gone ha h.2.1 site.nested site.last site.agree site.move site.okHand site.okClean site.clean site.arena site.okFind site.okPrep site.okWrites site.okStores site.side site.dead site.guard site.selected edge

inductive PutSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | minePut : MinePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | capturePut : CapturePutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | lastPut : LastPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w
  | ordinaryPut : OrdinaryPutSite B pr rest k i ρ st g w → PutSite B pr rest k i ρ st g w

theorem put_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .put (PutSite B pr)) : B.Keeps pr .put := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | minePut site => exact minePut_induction ih ent scope h site
  | capturePut site => exact capturePut_induction ih ent scope h site
  | lastPut site => exact lastPut_induction ih ent scope h site
  | ordinaryPut site => exact ordinaryPut_induction ih ent scope h site

end Ku.Event.Revised
