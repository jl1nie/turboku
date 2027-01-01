import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventLiveWrite
import Ku.EventMoreFrame
import Ku.EventMoreJudge
import Ku.EventNumCore
import Ku.EventPastChange
import Ku.EventSet
import Ku.EventSmall
import Ku.EventWrite

/-! # `size`: a list is as long as it is said -/

namespace Ku.Event.Revised
open Ku.Base Ku.Cover
set_option autoImplicit true

theorem eval_small {st s : St} {e : NumE} (h : e.eval st ρ = .ok (n,s)) : s.small = st.small :=
  (eval_same h).small

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

mutual
theorem erase_mark : ∀ v, (.mark k a s : Val) ∈ (eraseCount v).owned ↔ .mark k a s ∈ v.owned := by
  intro v
  cases v <;> try rfl
  all_goals first | simp [eraseCount,Val.owned,erase_markL] | simp [eraseCount,Val.owned]
theorem erase_markL : ∀ l, (.mark k a s : Val) ∈ ownedL (eraseCounts l) ↔ .mark k a s ∈ ownedL l := by
  intro l
  cases l <;> simp [eraseCounts,ownedL,erase_mark,erase_markL]
end

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {st st' : St}

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {st st' : St}

/-- Memory facts, loan paths, and all references reachable through nodes
survive the length edit. The H/I fields are passed separately, as in E. -/
theorem LenFrame.cov (h : LenFrame st st') {f : Fact} {ns : Num.State}
    (hc : Cov g ρ st f) (aside : Aside g ρ st' {f with nums := ns}) :
    Cov g ρ st' {f with nums := ns} := by
  refine ⟨hc.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro x hx
    obtain ⟨o,b,ho,hb,hl⟩ := hc.there x hx
    obtain ⟨b',hb',hl',_,_⟩ := h.forward o b hb
    exact ⟨o,b',ho,hb',hl'.trans hl⟩
  · intro x o b' ho hb' hl'
    obtain ⟨b,hb,hl,_,rel⟩ := h.back o b' hb'
    exact h.val rel (hc.vars x o b ho hb (hl.symm.trans hl'))
  · intro x d v' hot hv' r' hr'
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨a,hm,ht,hgood⟩ := hc.outs x d v hot hv r hr
    refine ⟨a,hm,hn.tells ht,fun hs ho hf hhot => h.there hn (hgood hs ?_ hf (hhot.imp id hn.firm.mp))⟩
    exact fun old node => ho old ((h.ofNode hn).mpr node)
  · intro x l hx
    exact h.flag (hc.flags x l hx)
  · intro l v' n he hv' hot stale r' hr' old
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    exact h.there hn (hc.stale l v n he hv hot stale r hr (fun o node => old o ((h.ofNode hn).mpr node)))
  · exact h.asked_cov hc.asked

theorem root_len_frame {o : Nat} {b : Obj} {v : Val}
    (hb : st.objs[o]? = some b)
    (hw : st.write {o := o} v = .ok st') (arena : NoArenaAt st o)
    (rel : LenValue b.val v) (node : b.arena.isSome = true → refs v = refs b.val) :
    LenFrame st st' := by
  have lasts := whole_write_lasts hw arena
  have objs := write_objs hw
  have forward : ∀ (i : Nat) (a : Obj), st.objs[i]? = some a →
      ∃ a', st'.objs[i]? = some a' ∧ a'.live = a.live ∧ a'.arena = a.arena ∧ LenValue a.val a'.val := by
    intro i a ha
    obtain ⟨a',ha',har,h⟩ := objs.2 i a ha
    refine ⟨a',ha',lasts i a a' ha ha',har,?_⟩
    rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]; exact .same _
    · rw [hb] at ha; cases ha
      simp only [Val.set,Base.Got.ok.injEq] at e
      rw [← e]; exact rel
  refine ⟨forward,?_,?_,?_,?_⟩
  · intro i a' ha'
    have hi := (List.getElem?_eq_some_iff.mp ha').1
    rw [objs.1] at hi
    obtain ⟨a,ha⟩ : ∃ a, st.objs[i]? = some a := ⟨st.objs[i],List.getElem?_eq_getElem hi⟩
    obtain ⟨a'',ha'',hl,har,hrel⟩ := forward i a ha
    rw [ha'] at ha''; cases ha''
    exact ⟨a,ha,hl,har,hrel⟩
  · intro i a a' ha ha' hnode
    obtain ⟨b',hb',har,h⟩ := objs.2 i a ha
    rw [ha'] at hb'; cases hb'
    rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]
    · rw [hb] at ha; cases ha
      simp only [Val.set,Base.Got.ok.injEq] at e
      rw [← e]; exact node (by rwa [← har])
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

variable {st st' : St}

theorem LenValue.mark_mem (h : LenValue v v') :
    (.mark k a s : Val) ∈ v'.owned ↔ .mark k a s ∈ v.owned := by
  cases h <;> try rfl
  rename_i he
  rw [← erase_mark v',← erase_mark v,he]

theorem LenFrame.of (h : LenFrame st st') (hn : Narrow r r') :
    Of st' a since r' ↔ Of st a since r := by
  unfold Of
  rw [hn.obj]
  constructor
  · rintro ⟨hi,b',hb',ha'⟩
    obtain ⟨b,hb,_,ha,_⟩ := h.back r.o b' hb'
    exact ⟨hi,b,hb,by rwa [← ha]⟩
  · rintro ⟨hi,b,hb,ha⟩
    obtain ⟨b',hb',_,ha',_⟩ := h.forward r.o b hb
    exact ⟨hi,b',hb',by rwa [ha']⟩

theorem LenFrame.mark (h : LenFrame st st') (hm : Mark' g ρ st m a since) :
    Mark' g ρ st' m a since := by
  refine ⟨?_,?_,?_⟩
  · rcases hm.arena with h0 | ⟨l,t,o,h0,hi,ha⟩
    · exact .inl h0
    · exact .inr ⟨l,t,o,h0,h.is.mpr hi,ha⟩
  · intro l v' hr ht hl r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hl
    obtain ⟨r,hr0,hn⟩ := rel.refs hr'
    exact hm.young l v hr ht hv r hr0 ((h.of hn).mp ho)
  · intro l x v' hx hl hs r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hl
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    rw [hn.obj]
    exact hm.sure l x v hx hv hs r hr ((h.ofNode hn).mp ho)

theorem LenFrame.marks (h : LenFrame st st') {f : Fact} {ns : Num.State}
    (hc : Cov g ρ st f) : MarksOk g ρ st' {f with nums := ns} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l n v' k a s hn hv' hm
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    have hm' := rel.mark_mem.mp hm
    obtain ⟨m,hm,hvar,hmark⟩ := hc.marks l n v k a s hn hv hm'
    exact ⟨m,hm,hvar,h.mark hmark⟩
  · obtain ⟨m,hm,hn,hy,hs⟩ := hc.made
    refine ⟨m,hm,hn,?_,?_⟩
    · intro l v' hr ht hv' r' hr' node hstart
      obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr0,hrel⟩ := rel.refs hr'
      exact hy l v hr ht hv r hr0 ((h.ofNode hrel).mp node) (by rwa [← hrel.obj])
    · intro l x v' hx hv' hs0 r' hr' node
      obtain ⟨v,hv,rel⟩ := h.lies hv'
      obtain ⟨r,hr,hrel⟩ := rel.refs hr'
      rw [hrel.obj]
      exact hs l x v hx hv hs0 r hr ((h.ofNode hrel).mp node)
  · intro l v' a hl ht hv' r' hr' ho
    obtain ⟨v,hv,rel⟩ := h.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨m,hm,hclass,hy,harenas⟩ := hc.classes l v a hl ht hv r hr ((h.of hn).mp ho)
    refine ⟨m,hm,hclass,hy,?_⟩
    rcases harenas with e | ⟨l,t,o,h1,h2,h3⟩
    · exact .inl e
    · exact .inr ⟨l,t,o,h1,h.is.mpr h2,h3⟩
  · rcases hc.last with e | ⟨l,t,o,h1,h2,h3⟩
    · exact .inl e
    · exact .inr ⟨l,t,o,h1,h.is.mpr h2,by rwa [h.last]⟩

end Ku.Event.Revised
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem size_machine {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .size x n) :
    step pr rest fuel (.ev k i ρ) st = (do
      let (z, s) ← n.eval st ρ
      match ← s.var ρ x with
      | .ref o w wr (some (i, len)) born node =>
        if 0 ≤ z ∧ z ≤ len then do
          doneE rest k e (← s.write { o := ← ρ.obj x } (.ref o w wr (some (i, z.toNat)) born node)) ρ
        else if s.small then doneE rest k e s ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape) := by
  rw [step_ev hf he]
  simp only [evE, hw]
  rfl

/-- A size operation does not change the target, way, birth or node bit
of the reference; its bound decreases. -/
theorem size_bound {z : Int} {k : Nat} (h : 0 ≤ z ∧ z ≤ k) :
    (z.toNat : Int) = z ∧ z.toNat ≤ k := by omega

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def sizeTail (x : Nat) (n : NumE) : J Unit := do
  usable x
  counts (← get).f.nums x n

theorem size_judge {node : Ku.Mean.Node} {x : Nat} {n : NumE}
    (h : node.what = .size x n) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do num n; sizeTail x n; cleanJ l) := by
  unfold Ku.Judge.does sizeTail cleanJ
  rw [h]
  simp only [bind_assoc]
  rfl

theorem size_tail {c : Cx} {w : W} {x : Nat} {n : NumE} {t : Ty} {b : Bool}
    (full : (w.f.vs.getD x {}).has = .full)
    (ty : c.f.types.getD x .void = .slice t b)
    (enabled : c.nums = true) :
    (sizeTail x n c w).2 =
      { w with f := { w.f with nums := Num.give (fullOf c.f.types) w.f.nums (.len x) n }} := by
  simp [sizeTail,usable,vf,counts,nums,Ku.Judge.ty,ReaderT.pure,MonadReaderOf.read,
    bind,ReaderT.bind,StateT.bind,read,readThe,get,getThe,modify,modifyGet,upd,
    MonadStateOf.get,MonadStateOf.modifyGet,liftM,monadLift,MonadLift.monadLift,StateT.get,pure]
  simp at full ty
  dsimp [StateT.pure,ReaderT.read,ReaderT.pure,ReaderT.bind,StateT.modifyGet,pure]
  simp [full,ty,ReaderT.pure,StateT.pure,pure,ReaderT.bind]
  simp [bind,StateT.bind,StateT.pure,pure,enabled,StateT.modifyGet]

theorem slice_value {S : World} {T : Objs} {v : Val} {t : Ty} {b : Bool}
    (h : Fits S false T v (.slice t b)) :
    ∃ o w wr i k born, v = .ref o w wr (some (i,k)) born false := by
  cases h
  case slice => exact ⟨_,_,_,_,_,_,rfl⟩
  case zero => exact ⟨0,[],_,0,0,_,rfl⟩
  all_goals simp_all [Ty.int]

theorem slice_fit_short {S : World} {T : Objs} {t : Ty} {b : Bool}
    (h : Fits S false T (.ref o w wr (some (i,k)) born false) (.slice t b))
    (hn : j ≤ k) : Fits S false T (.ref o w wr (some (i,j)) born false) (.slice t b) := by
  cases h with
  | slice a h1 h2 h3 => exact .slice a h1 h2 h3
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact .zero

theorem size_numOf {ρ : Env} {st s : St} {x o : Nat} {ν : Num.Key → Int} {z : Int}
    {p : Nat} {way : List Sel} {wr : Bool} {i k born : Nat}
    {b : Obj}
    (hν : numOf ρ st ν) (ha : ρ.lookup x = some o) (hb : st.objs[o]? = some b)
    (hbl : b.live = true) (_hv : b.val = .ref p way wr (some (i,k)) born false)
    (hw : st.write {o := o} (.ref p way wr (some (i,z.toNat)) born false) = .ok s)
    (arena : NoArenaAt st o) (unique : ∀ y, ρ.lookup y = some o → y = x)
    (hz : 0 ≤ z) : numOf ρ s (Num.upd ν (.len x) z) := by
  have objs := write_objs hw
  have lasts := whole_write_lasts hw arena
  have hvar : s.var ρ x = .ok (.ref p way wr (some (i,z.toNat)) born false) := by
    have hh := write_root_read hw lasts ⟨b,hb,hbl⟩
    simp [St.var,Env.obj,ha,bind,Got.bind,hh]
  have other : ∀ y, y ≠ x → ∀ v, s.var ρ y = .ok v → st.var ρ y = .ok v := by
    intro y hy v he
    obtain ⟨a,b',ha',hb',hl',rfl⟩ := var_ok ρ s he
    have hn : a ≠ o := fun eq => hy (unique y (eq ▸ ha'))
    have hi := (List.getElem?_eq_some_iff.mp hb').1
    rw [objs.1] at hi
    have hh : st.objs[a]? = some st.objs[a] := List.getElem?_eq_getElem hi
    obtain ⟨b'',hb'',_,hr⟩ := objs.2 a _ hh
    rw [hb'] at hb''; cases hb''
    have hl := lasts a _ b' hh hb'
    rcases hr with ⟨_,he'⟩ | ⟨e,_,_⟩
    · simp [St.var,Env.obj,ha',St.read,St.obj,hh,hl.symm.trans hl',Val.get,bind,Got.bind,he']
    · exact (hn e).elim
  refine ⟨?_,?_⟩
  · intro y v he
    by_cases hy : y = x
    · subst y; rw [hvar] at he; cases he
    · have hh := hν.1 y v (other y hy _ he)
      simpa [Num.upd] using hh
  · intro y p' way' wr' i' k' born' node' he
    by_cases hy : y = x
    · subst y
      rw [hvar] at he
      cases he
      simp [Num.upd,Int.toNat_of_nonneg hz]
    · have hh := hν.2 y p' way' wr' i' k' born' node' (other y hy _ he)
      simpa [Num.upd,hy] using hh

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem usable_fact (c : Cx) (w : W) (x : Nat) :
    (usable x c w).2.f = w.f := by
  unfold usable vf
  simp [bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure]
  generalize he : (w.f.vs[x]?.getD {}).has = H
  cases H <;> rfl

theorem usable_full {c : Cx} {w : W} {x : Nat}
    (ok : Ok c (usable x c w).2) : (w.f.vs.getD x {}).has = .full := by
  have hh := (tri_usable (P := fun _ => True) (x := x)).spec w trivial ok
  rw [usable_fact] at hh
  exact hh.2

def sizeMid (c : Cx) (w : W) (n : NumE) : W := (num n c w).2

def sizeW (c : Cx) (w : W) (x : Nat) (n : NumE) : W := (sizeTail x n c (sizeMid c w n)).2

/-- I conditions specific to the real (non-truncated) machine, numeric
typing and the uniqueness of the variable's object. -/
structure SizeRules (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (x : Nat) (n : NumE) : Prop where
  ty : ∃ t m, c.f.types.getD x .void = .slice t m
  numTy : NumTy c g ρ n
  fine : Num.fine n = true
  enabled : c.nums = true
  numOk : Ok c (sizeMid c w n)
  usableOk : Ok c (usable x c (sizeMid c w n)).2
  counts : ∀ ν, numOf ρ st ν → Num.Holds (sizeMid c w n).f.nums ν → Counts ρ st ν
  lenRange : ∀ o way wr i k born node, st.var ρ x = .ok (.ref o way wr (some (i,k)) born node) → k ≤ 65535
  arena : ∀ a, ρ.lookup x = some a → NoArenaAt st a
  mine : g.mine x = true

theorem size_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {n : NumE}
    (hj : (c.f.evs.getD i default).what = .size x n)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (sizeW c (reset w i) x n)).2 := by
  unfold judgeAfter reset sizeW sizeMid
  rw [gone,size_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem slice_tyAt_not_list {D : Defs} {t u : Ty} {m : Bool} {w : List Sel} {n : Nat} :
    tyAt D (.slice t m) w ≠ some (.list n u) := by
  cases w with
  | nil => simp [tyAt]
  | cons sel w => cases sel <;> simp [tyAt,tySel]

/-- The .part-only path is independent of the slice metadata in its
initial address. It can preserve or clear it, but never change its
object and physical path differently. -/
theorem at_parts_same_path {st s : St} {ρ : Env} {a a' b : Base.At} {w : List Step}
    (parts : PartSteps w) (obj : a'.o = a.o) (way : a'.way = a.way)
    (h : st.at_ ρ false a w = .ok (b,st)) :
    ∃ b', s.at_ ρ false a' w = .ok (b',s) ∧ b'.o = b.o ∧ b'.way = b.way := by
  induction w generalizing a a' with
  | nil => cases h; exact ⟨a',rfl,obj,way⟩
  | cons q w ih =>
    obtain ⟨n,rfl⟩ := parts q (List.mem_cons_self ..)
    exact ih (a := {a with way := a.way ++ [.part n],s := none})
      (a' := {a' with way := a'.way ++ [.part n],s := none})
      (fun q hq => parts q (List.mem_cons_of_mem _ hq)) obj (by simp [way]) h

/-- A slice length write preserves a pending last-slot fact even when
the slice itself is the root of that place. The address metadata may
change, but its physical object and path do not. -/
theorem More.size_write_core {g : Call} {ρ : Env} {st s : St} {f f' : Fact}
    {o p i n j born : Nat} {w : List Sel} {wr m : Bool} {t : Ty}
    (h : More g ρ st f)
    (ty : (g.T o).ty = .slice t m)
    (old : st.read {o := o} = .ok (.ref p w wr (some (i,n)) born false))
    (hw : st.write {o := o} (.ref p w wr (some (i,j)) born false) = .ok s)
    (lasts : Lasts st s)
    (keep : f'.more = f.more) :
    More g ρ s f' := by
  intro q hq
  have hm := keep.symm.trans hq
  obtain ⟨shape,slot⟩ := h q hm
  obtain ⟨a,l,k,room,u,v,hplace,hread,ht,hk,hv,hne,hfit⟩ := slot st rfl
  have ne : a.o ≠ o := by intro eq; rw [eq,ty] at ht; exact slice_tyAt_not_list ht
  have hsRead : s.read a = .ok (.list l k) := write_read_other hw lasts ne hread
  obtain ⟨root,rootEq,hpath⟩ := place_ok hplace
  have oldNew : s.read {o := o} = .ok (.ref p w wr (some (i,j)) born false) := by
    obtain ⟨b,hb,hl,_⟩ := read_get old
    exact write_root_read hw lasts ⟨b,hb,hl⟩
  have next : ∃ a', s.place ρ q = .ok (a',s) ∧ a'.o = a.o ∧ a'.way = a.way := by
    rcases shape with parts | ⟨way,hway,parts⟩
    · exact ⟨a,(place_parts_replay (s := s) parts hplace).1,rfl,rfl⟩
    · by_cases eq : root = o
      · subst root
        rw [hway] at hpath
        simp only [St.at_,bind,Got.bind,old] at hpath
        obtain ⟨b,hb,ho,hw'⟩ := at_parts_same_path (s := s) parts (a := ⟨p,w,some (i,n),if wr then Option.none else some born⟩)
          (a' := ⟨p,w,some (i,j),if wr then Option.none else some born⟩) rfl rfl hpath
        have hp' : s.at_ ρ false {o := o} q.way = .ok (b,s) := by
          rw [hway]
          simp only [St.at_,bind,Got.bind,oldNew]
          exact hb
        refine ⟨b,?_,ho,hw'⟩
        rcases rootEq with hg | ⟨x,hx,hl⟩
        · simp [St.place,hg,bind,Got.bind,hp']
        · simp [St.place,hx,Env.obj,hl,bind,Got.bind,hp']
      · rw [hway] at hpath
        have hr : ∀ v, st.read {o := root} = .ok v → s.read {o := root} = .ok v :=
          fun _ h => write_read_other hw lasts eq h
        simp only [St.at_,bind] at hpath
        obtain ⟨val,hval,hpath⟩ := Got.bind_ok hpath
        have hp' : s.at_ ρ false {o := root} q.way = .ok (a,s) := by
          rw [hway]
          simp only [St.at_,bind,Got.bind,hr _ hval]
          cases val <;> try (simp at hpath; done)
          exact (at_parts_replay (s := s) parts hpath).1
        refine ⟨a,?_,rfl,rfl⟩
        rcases rootEq with hg | ⟨x,hx,hl⟩
        · simp [St.place,hg,bind,Got.bind,hp']
        · simp [St.place,hx,Env.obj,hl,bind,Got.bind,hp']
  obtain ⟨a',hp',ho,hway⟩ := next
  have hr' : s.read a' = .ok (.list l k) := by simpa only [St.read,ho,hway] using hsRead
  have ht' : tyAt g.S.D (g.T a'.o).ty a'.way = some (.list room u) := by rwa [ho,hway]
  refine ⟨shape,fun s' same => ⟨a',l,k,room,u,v,(more_place_replay shape same hp').1,?_,ht',hk,hv,hne,hfit⟩⟩
  simpa only [St.read,St.obj,same] using hr'

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

variable {st st' : St}

theorem root_len_fit_core {c : Cx} {g : Call} {ρ : Env} {o : Nat} {v : Val}
    (ht : TypCore c g ρ st) (hw : st.write {o := o} v = .ok st')
    (hv : Fits g.S false g.T v (g.T o).ty) :
    ∀ i b', st'.objs[i]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T i).ty := by
  intro i b' hb' hn
  have objs := write_objs hw
  have hi := (List.getElem?_eq_some_iff.mp hb').1
  rw [objs.1] at hi
  have hb : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨a',ha',_,h⟩ := objs.2 i _ hb
  rw [hb'] at ha'; cases ha'
  rcases h with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · rw [e] at hn ⊢
    exact (ht.typed.fits i _ hb).resolve_left hn
  · simp only [Val.set,Base.Got.ok.injEq] at e
    rw [← e]; exact hv

theorem size_ready_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat} {t : Ty} {m : Bool}
    (h : AtCore c g ρ st f) (full : (f.vs.getD x {}).has = .full)
    (ty : c.f.types.getD x .void = .slice t m) :
    ∃ a b o w wr i k born, ρ.lookup x = some a ∧ st.objs[a]? = some b ∧ b.live = true ∧
      b.val = .ref o w wr (some (i,k)) born false ∧
      Fits g.S false g.T b.val (g.T a).ty := by
  obtain ⟨a,b,ha,hb,hl⟩ := h.cov.there x full
  have hne := (h.cov.vars x a b ha hb hl).full full
  have hf := (h.typ.typed.fits a b hb).resolve_left hne
  have hf' := hf
  rw [(h.typ.vars x a ha).1,ty] at hf'
  obtain ⟨o,w,wr,i,k,born,hv⟩ := slice_value hf'
  exact ⟨a,b,o,w,wr,i,k,born,ha,hb,hl,hv,hf⟩

theorem size_write_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {x a p : Nat} {b : Obj} {way : List Sel} {wr : Bool} {i k born : Nat}
    {n : NumE} {z : Int} {ν : Num.Key → Int} {t : Ty} {m : Bool}
    (h : AtCore c g ρ st f) (ha : ρ.lookup x = some a)
    (hb : st.objs[a]? = some b) (hl : b.live = true)
    (hv : b.val = .ref p way wr (some (i,k)) born false)
    (ty : c.f.types.getD x .void = .slice t m)
    (hf : Fits g.S false g.T b.val (g.T a).ty)
    (arena : NoArenaAt st a) (unique : ∀ y, ρ.lookup y = some a → y = x)
    (hν : numOf ρ st ν) (holds : Num.Holds f.nums ν) (hn : Num.Ev ν n z)
    (fine : Num.fine n = true) (range : z ≤ 65535) (bound : 0 ≤ z ∧ z ≤ k) :
    Safe (st.write {o := a} (.ref p way wr (some (i,z.toNat)) born false)) fun s =>
      AtCore c g ρ s {f with nums := Num.give (fullOf c.f.types) f.nums (.len x) n} := by
  have read : st.read {o := a} = .ok b.val := by simp [St.read,St.obj,hb,hl,bind,Got.bind,Val.get]
  obtain ⟨s,hw⟩ := read_write_exists read (.ref p way wr (some (i,z.toNat)) born false)
  rw [hw]
  have hlen := (size_bound bound).2
  have fit : Fits g.S false g.T (.ref p way wr (some (i,z.toNat)) born false) (g.T a).ty := by
    rw [(h.typ.vars x a ha).1,ty] at hf ⊢
    rw [hv] at hf
    exact slice_fit_short hf hlen
  have hnode : b.arena.isSome = true → False := by
    intro hn
    have hh := (h.typ.typed.node a b hb).mpr hn
    rw [(h.typ.vars x a ha).2] at hh; cases hh
  have rel : LenValue b.val (.ref p way wr (some (i,z.toNat)) born false) := by
    rw [hv]; exact .slice hlen
  have frame := root_len_frame hb hw arena rel (fun hn => (hnode hn).elim)
  have nums := size_numOf hν ha hb hl hv hw arena unique bound.1
  have hholds := Num.give_right (full := fullOf c.f.types) (k := .len x) holds fine hn (by
    intro f' h'
    simp [fullOf,ty] at h'
    subst f'
    exact ⟨bound.1,range⟩)
  refine ⟨frame.cov h.cov ⟨frame.marks h.cov,_,nums,hholds⟩,
    frame.typ_core h.typ (root_len_fit_core h.typ hw fit),frame.tab h.tab,?_⟩
  have ts : (g.T a).ty = .slice t m := (h.typ.vars x a ha).1.trans ty
  exact h.more.size_write_core ts (read.trans (congrArg Got.ok hv)) hw (whole_write_lasts hw arena) rfl

theorem event_size_core {P : Place → Prop} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .size x n) (hj : ((M.cx k).f.evs.getD i default).what = .size x n)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor (M.cx k) g ρ P) (hP : NumPlaces P n)
    (rules : SizeRules (M.cx k) g ρ st (reset w i) x n)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (sizeW (M.cx k) (reset w i) x n)).2)
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s (sizeW (M.cx k) (reset w i) x n) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [size_machine hf he hw]
  have num := (tri_num_core_of hT h.tab h.typ live.settled rules.numTy hP).spec (reset w i) h.cov rules.numOk
  rcases num.2 with stop | ⟨z,s,hs,hz,hev⟩
  · simp [stop,bind,Got.bind,Safe]
  · simp only [hz,bind,Got.bind]
    have hm := (tri_num_more (c := M.cx k) (m := w.f.more) (e := n)).spec (reset w i) rfl rules.numOk
    have sa : AtCore (M.cx k) g ρ s (sizeMid (M.cx k) (reset w i) n).f :=
      ⟨hs.cov num.1,h.typ.same hs,hs.tab h.tab, fun p hp => (h.more.same hs) p (hm.symm.trans hp)⟩
    have full := usable_full rules.usableOk
    obtain ⟨t,m,ty⟩ := rules.ty
    obtain ⟨a,b,o,way,wr,j,len,born,ha,hb,hl,hv,hfit⟩ := size_ready_core sa full ty
    have hvar : s.var ρ x = .ok (.ref o way wr (some (j,len)) born false) := by
      simp [St.var,Env.obj,ha,St.read,St.obj,hb,hl,hv,bind,Got.bind,Val.get]
    simp only [hvar]
    by_cases bound : 0 ≤ z ∧ z ≤ len
    · rw [ite_eq_left bound]
      have hlen : len ≤ 65535 := rules.lenRange o way wr j len born false (hs.var ▸ hvar)
      have harena : NoArenaAt s a := by
        intro o b hb
        rw [hs.objs] at hb
        exact rules.arena a ha o b hb
      obtain ⟨ν,hν,hholds⟩ := num.1.nums
      have ev := hev ν hν (rules.counts ν hν hholds)
      have hn : numOf ρ s ν := by simpa only [numOf,hs.var] using hν
      have unique : ∀ y, ρ.lookup y = some a → y = x := by
        intro y hy
        have my : g.mine y = true := by
          cases em : g.mine y
          · have above := live.mine_after ha rules.mine
            have below := live.locals y a hy
            simp [em] at below
            omega
          · rfl
        exact live.inj y x a my rules.mine hy ha
      have hwrite := size_write_core sa ha hb hl hv ty hfit harena unique hn hholds ev rules.fine (by omega) bound
      have fitShort : Fits g.S false g.T (.ref o way wr (some (j,z.toNat)) born false) (g.T a).ty := by
        rw [(sa.typ.vars x a ha).1,ty] at hfit ⊢
        rw [hv] at hfit
        exact slice_fit_short hfit (size_bound bound).2
      have hfact : (sizeW (M.cx k) (reset w i) x n).f =
          {(sizeMid (M.cx k) (reset w i) n).f with nums := (Num.give (fullOf (M.cx k).f.types)
            (sizeMid (M.cx k) (reset w i) n).f.nums (.len x) n)} := by
        unfold sizeW
        rw [size_tail full ty rules.enabled]
      simp only [Env.obj,ha]
      refine Safe.bind hwrite fun s' hw' hat => ?_
      have fine' := (live.same hs).fine.write (by rfl) (fits_relax fitShort) hw'
      have live' := (live.same hs).grown_same_env (Grown.refl _) fine' (write_asked hw') (write_small hw') (Settled.write (live.same hs).settled hw' (fun _ _ _ => scalar_ready_ref _)) (whole_write_lasts hw' harena) ((live.same hs).arenas.write hw')
      exact done_core_live_dead (w := w) (i := i) (Grown.refl _) (hfact.symm ▸ hat) live' okClean (clean s')
        (congrArg W.f (size_after hj gone).symm) dead guard selected edge
        (by intro p hp; rw [hw] at hp; cases hp)
    · rw [ite_eq_right bound]
      simp [(eval_small hz).trans live.real,Safe]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure SizeSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  x : Nat
  n : NumE
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .size x n
  hj : ((B.M.cx k).f.evs.getD i default).what = .size x n
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : NumPlaces P n
  rules : SizeRules (B.M.cx k) g ρ st (reset w i) x n
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (sizeW (B.M.cx k) (reset w i) x n)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (sizeW (B.M.cx k) (reset w i) x n) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem size_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .size (SizeSite B pr)) : B.Keeps pr .size := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_size_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hT site.hP site.rules site.okClean site.clean site.dead site.guard site.selected edge

end Ku.Event.Revised
