import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventLiveWrite
import Ku.EventMoreJudge
import Ku.EventMorePlace
import Ku.EventNumCore
import Ku.EventPastChange
import Ku.EventRead
import Ku.EventSet
import Ku.EventSmall
import Ku.EventWrite

/-! # `change`: the length of a list changes -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem erase_set_list {l : List Val} {v u : Val} {i : Nat}
    (he : eraseCount v = eraseCount u) (h : l[i]? = some v) :
    eraseCounts (l.set i u) = eraseCounts l := by
  induction l generalizing i with
  | nil => simp at h
  | cons v' l ih =>
    cases i
    · simp at h; subst v'; simp [eraseCounts,he]
    · simp only [List.getElem?_cons_succ] at h
      simp [eraseCounts,ih h]

theorem list_count_set {v v' : Val} {w : List Sel} {l : List Val} {old new : Nat}
    (h : v.get w = .ok (.list l old)) (hs : v.set w (.list l new) = .ok v') :
    eraseCount v' = eraseCount v := by
  induction w generalizing v v' with
  | nil => cases h; cases hs; rfl
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok h
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    all_goals try
      (simp only [Val.set,hu,bind,Got.bind] at hs
       obtain ⟨u',hset,ee⟩ := Got.bind_ok hs
       cases ee
       simp only [eraseCount]
       rw [erase_set_list (ih hget hset).symm (nth_ok hu)]
       done)
    all_goals
      rename_i t l0 tag j raw
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at hs
        obtain ⟨u',hset,ee⟩ := Got.bind_ok hs
        cases ee
        simp only [eraseCount]
        rw [erase_set_list (ih hget hset).symm (nth_ok hu),he]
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

variable {S : World} {T : Objs} {v v' : Val} {t u : Ty} {w : List Sel} {l : List Val} {old new : Nat}

theorem set_count_fit (h : Fits S false T v t) (hs : tyAt S.D t w = some u) (hx : Fits S false T (.list l new) u) (read : v.get w = .ok (.list l old)) (he : v.set w (.list l new) = .ok v') : Fits S false T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w (.list l new)).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fits S false T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w (.list l new) with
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
      | raw => cases s <;> simp [Val.set] at he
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

/-- Changing the count at any actual nested list location preserves the
shape-erased contents, including all loans, codes and marks. The only
possible destruction is the machine's whole-object arena invalidation. -/
theorem count_write_lasts {st s : St} {a : Base.At} {l : List Val} {n : Nat}
    (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) : Lasts st s := by
  by_cases h : a.way = []
  · have hw0 : st.write {o := a.o} (.list l n) = .ok s := by
      simpa only [St.write,h] using hw
    exact whole_write_lasts hw0 (arena h)
  · exact nested_write_lasts hw h

theorem count_write_frame {st s : St} {a : Base.At} {l : List Val} {old n : Nat}
    (hr : st.read a = .ok (.list l old)) (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) : LenFrame st s := by
  obtain ⟨b,hb,_,hg⟩ := read_get hr
  have lasts := count_write_lasts hw arena
  have objs := write_objs hw
  have forward : ∀ (i : Nat) (obj : Obj), st.objs[i]? = some obj →
      ∃ obj' : Obj, s.objs[i]? = some obj' ∧ obj'.live = obj.live ∧
        obj'.arena = obj.arena ∧ eraseCount obj.val = eraseCount obj'.val := by
    intro i obj ho
    obtain ⟨obj',ho',ha,he⟩ := objs.2 i obj ho
    refine ⟨obj',ho',lasts i obj obj' ho ho',ha,?_⟩
    rcases he with ⟨_,e⟩ | ⟨rfl,_,e⟩
    · rw [e]
    · rw [hb] at ho; cases ho
      exact (list_count_set hg e).symm
  refine ⟨?_,?_,?_,write_asked hw,?_⟩
  · intro i obj ho
    obtain ⟨obj',ho',hl,ha,he⟩ := forward i obj ho
    exact ⟨obj',ho',hl,ha,.count he⟩
  · intro i obj' ho'
    have hi := (List.getElem?_eq_some_iff.mp ho').1
    rw [objs.1] at hi
    obtain ⟨obj,ho⟩ : ∃ obj, st.objs[i]? = some obj := ⟨st.objs[i],List.getElem?_eq_getElem hi⟩
    obtain ⟨obj'',ho'',hl,ha,he⟩ := forward i obj ho
    rw [ho'] at ho''; cases ho''
    exact ⟨obj,ho,hl,ha,.count he⟩
  · intro i obj obj' ho ho' _
    obtain ⟨obj'',ho'',_,_,he⟩ := forward i obj ho
    rw [ho'] at ho''; cases ho''
    rw [← erase_refs obj'.val,← he,erase_refs]
  · unfold St.write at hw
    simp only [bind] at hw
    obtain ⟨b0,hb0,hw⟩ := Got.bind_ok hw
    obtain ⟨v0,hv0,hw⟩ := Got.bind_ok hw
    cases hw; rfl

/-- The list count edit itself preserves Live, rather than assuming a Live
poststate. Types of newly active slots are established separately. -/
theorem Live.count_write {S : World} {g : Call} {k : Nat} {ρ : Env} {st s : St}
    {d : List Nat} {a : Base.At} {l : List Val} {n : Nat} {t : Ty}
    (live : Live S g k ρ st d) (hw : st.write a (.list l n) = .ok s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T (.list l n) t)
    (arena : a.way = [] → NoArenaAt st a.o) : Live S g k ρ s d := by
  have fine := live.fine.write ty (fits_relax fit) hw
  exact live.grown_same_env (Grown.refl _) fine (write_asked hw) (write_small hw)
    (Settled.write live.settled hw (fun _ _ _ _ eq => by cases eq)) (count_write_lasts hw arena) (live.arenas.write hw)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Only newly active slots need an extra witness. Shrinking or numeric
element types need none: the original Fits contains the needed facts. -/
theorem list_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t))
    (bound : n ≤ l.length)
    (newly : ∀ j, old ≤ j → j < n → S.D.numbers Defs.deep t = false → l[j]? ≠ some .none) :
    Fits S false T (.list l n) (.list room t) := by
  cases fit with
  | list hl hk hf =>
    refine .list hl bound fun i v hv hi => ?_
    apply hf i v _ hi
    rcases hv with h | h | h
    · exact .inl h
    · by_cases h0 : i < old
      · exact .inr (.inl h0)
      · cases en : S.D.numbers Defs.deep t
        · exact .inl (fun e => newly i (by omega) h en (e ▸ hi))
        · exact .inr (.inr rfl)
    · exact .inr (.inr h)

theorem count_write_past {st s : St} {a : Base.At} {l : List Val} {old n : Nat} {q : Loan}
    (hr : st.read a = .ok (.list l old)) (hw : st.write a (.list l n) = .ok s) (hit : Hit g ρ q) (way : Way g ρ q false a.o a.way) : CountPast g st s := by
  obtain ⟨b0,hb0,_,hg⟩ := read_get hr
  intro o b b' lt hk _ hb hb'
  obtain ⟨b1,h1,_,h2⟩ := (write_objs hw).2 o b hb
  rw [hb'] at h1; cases h1
  rcases h2 with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · exact .inl e
  · rw [hb0] at hb; cases hb
    exact .inr ⟨(list_count_set hg e).symm,_,hit a way lt hk⟩

/-- Judge act does not add a value or a point-to edge. Its effect on the
length-only write is exactly weakening variable/outer facts, flags and
asked. Aside supplies only the mark/arena and numeric fields. -/
theorem LenFrame.acts_cov {st s : St} {c : Cx} {L : List Loan} {es : List Nat} {f f' : Fact}
    (frame : LenFrame st s) (act : Acts c L es f f') (hc : Cov g ρ st f)
    (aside : Aside g ρ s f') (past : CountPast g st s) : Cov g ρ s f' := by
  obtain ⟨r1,r2,r3,r4⟩ := act.rest
  refine ⟨by rw [act.size]; exact hc.size,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_,frame.since_ hc.since past fun l u hu => have ⟨u',h1,h2,_⟩ := act.outs l u hu; ⟨u',h1,h2⟩⟩
  · intro x hx
    have hx0 := (has_of_less (act.vs x).1 (.inl hx)).symm.trans hx
    obtain ⟨o,b,ho,hb,hl⟩ := hc.there x hx0
    obtain ⟨b',hb',hl',_,_⟩ := frame.forward o b hb
    exact ⟨o,b',ho,hb',hl'.trans hl⟩
  · intro x o b' ho hb' hl'
    obtain ⟨b,hb,hl,_,rel⟩ := frame.back o b' hb'
    exact (act.vs x).1.val (frame.val rel (hc.vars x o b ho hb (hl.symm.trans hl')))
  · intro x d v' hot hv' r' hr'
    obtain ⟨v,hv,rel⟩ := frame.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    obtain ⟨a,hm,ht,hgood⟩ := hc.outs x d v hot hv r hr
    have hm' : a = loan (.out x (min (d+1) 3)) true ∨ ∃ u, (Loc.out x d,u) ∈ f'.outs ∧ a ∈ u.loans := by
      rcases hm with h | ⟨u,hu,hh⟩
      · exact .inl h
      · obtain ⟨u',hu',hless,_⟩ := act.outs _ _ hu
        exact .inr ⟨u',hu',by rwa [hless.1]⟩
    refine ⟨a,hm',hn.tells ht,fun hs ho hhot => frame.there hn (hgood (by rwa [← r1]) ?_ (hhot.imp (fun ⟨hf,hq⟩ => ⟨?_,hq⟩) hn.firm.mp))⟩
    · intro old node
      rw [← r3]
      exact ho (by rwa [r2]) ((frame.ofNode hn).mpr node)
    · intro u w hu hw
      obtain ⟨u',hu',hless,_⟩ := act.outs _ _ hu
      rcases hless.2.2 with h | ⟨w',h⟩
      · exact hf u' w hu' (h.trans hw)
      · exact hf u' w' hu' h
  · intro x l hx
    exact frame.flag (hc.flags x l (act.flags _ hx).1)
  · intro l v' n he hv' hot stale r' hr' old
    obtain ⟨v,hv,rel⟩ := frame.lies hv'
    obtain ⟨r,hr,hn⟩ := rel.refs hr'
    exact frame.there hn (hc.stale l v n (by rw [← r4]; exact he) hv hot (by rwa [← r1]) r hr (fun o node => by rw [← r3,← r4]; exact old (by rwa [r2]) ((frame.ofNode hn).mpr node)))
  · rcases act.asked with he | ⟨he,_⟩
    · rw [he]; trivial
    · rw [he]; exact frame.asked_cov hc.asked

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def changeAllowed (c : Cx) (p : Place) (n : NumE) (r : Found) (w : W) : Bool :=
  (match r.ty with | .list _ t => c.D.numbers Defs.deep t | _ => false) ||
  match n with
  | .lit 0 => true
  | .bin 1 (.len q) (.lit k) => q == p && k ≥ 0
  | .bin 0 (.len q) (.lit 1) => q == p && w.f.more == some p
  | _ => false

def changeGuard (c : Cx) (p : Place) (n : NumE) (r : Found) : J Unit := do
  let w ← get
  if !changeAllowed c p n r w then err "R1 more in the list than were put there"

def changeWrites (r : Found) : J PUnit :=
  forIn r.at_ PUnit.unit fun a _ => do
    act a (.of []) r.by_
    pure (.yield PUnit.unit)

def changeJ (p : Place) (n : NumE) : J Unit := do
  let c ← read
  let r ← there p
  num n
  changeGuard c p n r
  for a in r.at_ do write a .value r.by_

theorem change_judge {node : Ku.Mean.Node} {p : Place} {n : NumE}
    (h : node.what = .change p n) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do changeJ p n; cleanJ l) := by
  unfold Ku.Judge.does changeJ changeGuard changeAllowed cleanJ
  rw [h]
  funext c w
  simp only [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,StateT.pure,ReaderT.pure,pure,get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get]
  generalize h1 : there p false c w = r
  cases r with
  | mk r mid =>
    generalize h2 : num n c mid = z
    cases z with
    | mk u mid2 =>
      dsimp only
      rw [h2]
      dsimp only
      clear h h1 h2
      generalize hb : ((match r.ty with | .list _ t => c.D.numbers Defs.deep t | _ => false) ||
          (match n with
          | .lit 0 => true
          | .bin 1 (.len q) (.lit k) => q == p && k ≥ 0
          | .bin 0 (.len q) (.lit 1) => q == p && mid2.f.more == some p
          | _ => false)) = test
      cases test <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> rfl

def changeFind (c : Cx) (w : W) (p : Place) := (there p false c w)

def changeNum (c : Cx) (w : W) (p : Place) (n : NumE) := (num n c (changeFind c w p).2).2

def changeMid (c : Cx) (w : W) (p : Place) (n : NumE) :=
  (changeGuard c p n (changeFind c w p).1 c (changeNum c w p n)).2

def changeW (c : Cx) (w : W) (p : Place) (n : NumE) :=
  (changeWrites (changeFind c w p).1 c (changeMid c w p n)).2

theorem change_guard_run (p : Place) (n : NumE) (r : Found) (c : Cx) (w : W) :
    (changeGuard c p n r c w).2 =
      (if !changeAllowed c p n r w then err "R1 more in the list than were put there" c w else ((),w)).2 := by
  simp only [changeGuard,bind,ReaderT.bind,StateT.bind,get,getThe,
    MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure]
  cases h : changeAllowed c p n r w <;> rfl

theorem change_guard_fact (p : Place) (n : NumE) (r : Found) (c : Cx) (w : W) :
    (changeGuard c p n r c w).2.f = w.f := by
  rw [change_guard_run]
  cases h : changeAllowed c p n r w <;> rfl

theorem change_acts {c : Cx} {w : W} {p : Place} {n : NumE}
    (ok : Ok c (changeW c w p n)) :
    Acts c (changeFind c w p).1.at_ [] (changeNum c w p n).f (changeW c w p n).f := by
  have h := (tri_writes (f := (changeMid c w p n).f)
    (H := (changeMid c w p n).held) (es := []) (L := (changeFind c w p).1.at_)
    (by_ := (changeFind c w p).1.by_) (c := c)).spec (changeMid c w p n) ⟨rfl,rfl⟩ ok
  rw [show (changeMid c w p n).f = (changeNum c w p n).f from change_guard_fact _ _ _ _ _] at h
  exact h.1

theorem change_after {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place} {n : NumE}
    (hj : (c.f.evs.getD i default).what = .change p n)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (changeW c (reset w i) p n)).2 := by
  unfold judgeAfter
  rw [gone,change_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The fourth R1 case: the recorded place has a concrete nonempty slot
at the count, so len(p)+1 really selects one more typed element.
Neither the new count nor the new active slot is assumed. -/
theorem More.inc_fit {p : Place} {a : Base.At} {st s s' : St} {l : List Val}
    {old room : Nat} {t : Ty} {z : Int}
    (h : More g ρ st f) (hm : f.more = some p)
    (eval : (NumE.bin 0 (.len p) (.lit 1)).eval st ρ = .ok (z,s))
    (place : s.place ρ p = .ok (a,s')) (read : s'.read a = .ok (.list l old))
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (fit : Fits g.S false g.T (.list l old) (.list room t)) :
    z = (old : Int) + 1 ∧ Fits g.S false g.T (.list l z.toNat) (.list room t) := by
  obtain ⟨_,witness⟩ := h p hm
  obtain ⟨a0,l0,k0,r0,t0,v,hp,hr,ht,hb,hv,hn,hvfit⟩ := witness st rfl
  have eval0 : (NumE.bin 0 (.len p) (.lit 1)).eval st ρ = .ok ((k0 : Int)+1,st) := by
    simp [NumE.eval,hp,hr,bind,Got.bind,count,ops]
  rw [eval0] at eval
  have ez := (Prod.mk.inj (Got.ok.inj eval)).1
  have es := (Prod.mk.inj (Got.ok.inj eval)).2
  subst s
  rw [hp] at place
  have ea := (Prod.mk.inj (Got.ok.inj place)).1
  have es' := (Prod.mk.inj (Got.ok.inj place)).2
  subst a
  subst s'
  rw [hr] at read
  have eq := Val.list.inj (Got.ok.inj read)
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨ez.symm,?_⟩
  apply list_count_fit fit
  · omega
  · intro j hj hnew _
    have e : j = k0 := by omega
    subst j
    intro bad
    rw [hv] at bad
    exact hn (Option.some.inj bad)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem numeric_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) (bound : n ≤ l.length)
    (num : S.D.numbers Defs.deep t = true) :
    Fits S false T (.list l n) (.list room t) :=
  list_count_fit fit bound (by intro _ _ _ h; simp [num] at h)

theorem zero_count_fit {S : World} {T : Objs} {l : List Val} {old room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) :
    Fits S false T (.list l 0) (.list room t) :=
  list_count_fit fit (Nat.zero_le _) (by intro _ _ h; omega)

theorem shrink_count_fit {S : World} {T : Objs} {l : List Val} {old n room : Nat} {t : Ty}
    (fit : Fits S false T (.list l old) (.list room t)) (hn : n ≤ old) :
    Fits S false T (.list l n) (.list room t) := by
  have ho : old ≤ l.length := by cases fit; assumption
  exact list_count_fit fit (Nat.le_trans hn ho) (by intro _ _ h; omega)

/-- The third R1 case: replay of the same exact place returns the very
same list count. Deriving such replay from stable index variables and
no nondeterministic selectors is a separate place lemma, not a fact
about the resulting state. -/
def ListPlaceExact (ρ : Env) (st : St) (p : Place) : Prop :=
  ∃ a l k, ∀ (s : St), s.objs = st.objs →
    s.place ρ p = .ok (a,s) ∧ s.read a = .ok (.list l k)

theorem exact_sub_fit {g : Call} {p : Place} {a : Base.At} {st s s' : St} {l : List Val}
    {old room : Nat} {t : Ty} {z k : Int}
    (h : ListPlaceExact ρ st p) (nonneg : k ≥ 0)
    (eval : (NumE.bin 1 (.len p) (.lit k)).eval st ρ = .ok (z,s))
    (place : s.place ρ p = .ok (a,s')) (read : s'.read a = .ok (.list l old))
    (fit : Fits g.S false g.T (.list l old) (.list room t)) :
    z ≤ old ∧ Fits g.S false g.T (.list l z.toNat) (.list room t) := by
  obtain ⟨a0,l0,k0,hw⟩ := h
  obtain ⟨hp,hr⟩ := hw st rfl
  have eval0 : (NumE.bin 1 (.len p) (.lit k)).eval st ρ = .ok ((k0 : Int)-k,st) := by
    simp [NumE.eval,hp,hr,bind,Got.bind,count,ops]
  rw [eval0] at eval
  have ez := (Prod.mk.inj (Got.ok.inj eval)).1
  have es := (Prod.mk.inj (Got.ok.inj eval)).2
  subst s
  rw [hp] at place
  have ea := (Prod.mk.inj (Got.ok.inj place)).1
  have es' := (Prod.mk.inj (Got.ok.inj place)).2
  subst a
  subst s'
  rw [hr] at read
  obtain ⟨rfl,rfl⟩ := Val.list.inj (Got.ok.inj read)
  exact ⟨by omega,shrink_count_fit fit (by omega)⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The ListPlaceExact obligation of a shrinking change follows from an
actual successful read and I's selector condition, not from the new
length or a poststate hypothesis. -/
theorem exact_list_of_read {st end_ : St} {ρ : Env} {p : Place} {a : Base.At}
    {l : List Val} {k : Nat} (stable : StableSteps ρ st p.way)
    (place : st.place ρ p = .ok (a,end_)) (read : end_.read a = .ok (.list l k)) :
    ListPlaceExact ρ st p := by
  have eq := (place_stable_replay stable rfl place).2
  subst end_
  refine ⟨a,l,k,fun s same => ⟨(place_stable_replay stable same place).1,?_⟩⟩
  simpa only [St.read,St.obj,same] using read

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem exact_list_more_shape {st end_ : St} {ρ : Env} {a : Base.At} {p : Place}
    {l : List Val} {k : Nat} (more : MorePlace p)
    (place : st.place ρ p = .ok (a,end_)) (read : end_.read a = .ok (.list l k)) :
    ListPlaceExact ρ st p :=
  exact_list_of_read ⟨more.no_random,fun x sure h => (more.no_index (.var x sure) h).elim⟩ place read

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Writes at one or more judge loans clear the recorded pending slot.
The loop is precisely the one used for change. -/
theorem tri_write_more_none {c : Cx} {q : Loan} {by_ : List Nat} {P : W → Prop} :
    Tri c P (act q .value by_) fun _ w => w.f.more = none := by
  have h : Tri c (fun _ => True) (act q .value by_) fun _ w => w.f.more = none :=
    tri_act (c := c) (a := q) (how := .value) (by_ := by_) (F := fun _ => True) (G := fun f => f.more = none) fun _ _ _ => by simp [Cx.actOn]
  exact h.pre fun _ _ => trivial

theorem change_read_more {c : Cx} {w : W} {p : Place} {n : NumE}
    (okFind : Ok c (changeFind c w p).2) (okNum : Ok c (changeNum c w p n)) :
    (changeNum c w p n).f.more = w.f.more := by
  have hf := (tri_there_more (m := w.f.more) (c := c) (p := p)).spec w rfl okFind
  exact (tri_num_more (m := w.f.more) (c := c) (e := n)).spec (changeFind c w p).2 hf okNum

theorem change_allowed {c : Cx} {p : Place} {n : NumE} {r : Found} {w : W}
    (ok : Ok c (changeGuard c p n r c w).2) : changeAllowed c p n r w = true := by
  cases h : changeAllowed c p n r w
  · rw [change_guard_run,h] at ok
    simp only [Bool.not_false,ite_true] at ok
    exact ((tri_err (c := c) (P := fun _ => True) (Q := fun _ _ => False)
      (s := "R1 more in the list than were put there")).spec w trivial ok).elim
  · rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tri_writes_more_none {c : Cx} {r : Found} (nonempty : r.at_ ≠ []) :
    Tri c (fun _ => True) (changeWrites r) fun _ w => w.f.more = none := by
  unfold changeWrites
  generalize h : r.at_ = L at nonempty ⊢
  cases L with
  | nil => contradiction
  | cons q tail =>
    simp only [List.forIn_cons]
    refine tri_bind (Q := fun v w => w.f.more = none ∧ v = .yield PUnit.unit)
      (tri_bind (tri_write_more_none (c := c) (q := q) (by_ := r.by_) (P := fun _ => True))
        fun _ => tri_pure fun _ h => ⟨h,rfl⟩) fun v => ?_
    cases v with
    | done a => exact tri_pure fun _ h => h.1
    | yield a =>
      have t : Tri c (fun w => w.f.more = none)
        (forIn tail a fun q _ => do act q (.of []) r.by_; pure (.yield PUnit.unit))
        fun _ w => w.f.more = none := by
        apply (tri_for (I := fun (_ : PUnit) w => w.f.more = none))
        intro q _ u
        exact tri_bind (tri_write_more_none (c := c) (q := q) (by_ := r.by_) (P := fun w => w.f.more = none)) fun _ =>
          tri_pure fun _ h => h
      exact t.pre fun _ h => h.1

theorem change_writes_none {c : Cx} {w : W} {p : Place} {n : NumE}
    (nonempty : (changeFind c w p).1.at_ ≠ [])
    (ok : Ok c (changeW c w p n)) : (changeW c w p n).f.more = none :=
  (tri_writes_more_none (c := c) nonempty).spec (changeMid c w p n) trivial ok

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem change_allowed_cases {c : Cx} {p : Place} {n : NumE} {r : Found} {w : W}
    (ty : r.ty = .list room t) (ok : changeAllowed c p n r w = true) :
    c.D.numbers Defs.deep t = true ∨ n = .lit 0 ∨
    (∃ k : Int, 0 ≤ k ∧ n = .bin 1 (.len p) (.lit k)) ∨
      n = .bin 0 (.len p) (.lit 1) ∧ w.f.more = some p := by
  unfold changeAllowed at ok
  rw [ty] at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with h | h
  · exact .inl h
  · right
    split at h
    · exact .inl rfl
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨rfl,hk⟩ := h
      exact .inr (.inl ⟨_,hk,rfl⟩)
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,hm⟩ := h
      exact .inr (.inr ⟨rfl,hm⟩)
    · cases h

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def changeZ (n : NumE) (z : Int) (len : Nat) : Int := match n with
  | .any => z % (len + 1)
  | _ => z

theorem change_machine_exact {pr : Prog} {rest : Rest} {fuel k i : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .change p n) :
    step pr rest fuel (.ev k i ρ) st = (do
      let (z, s) ← n.eval st ρ
      let (a, s) ← s.place ρ p
      match ← s.read a with
      | .list l _ =>
        let z' := changeZ n z l.length
        if 0 ≤ z' ∧ z' ≤ l.length then doneE rest k e (← s.write a (.list l z'.toNat)) ρ else .stop
      | .none => .bad .empty
      | _ => .bad .shape) := by
  rw [step_ev hf he]
  simp only [evE,hw]
  cases n <;> rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

variable {st st' : St}

theorem count_write_fit_core {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {old n : Nat} {t : Ty}
    (ht : TypCore c g ρ st) (hr : st.read a = .ok (.list l old))
    (hw : st.write a (.list l n) = .ok s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some t)
    (fit : Fits g.S false g.T (.list l n) t) :
    ∀ i b', s.objs[i]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T i).ty := by
  obtain ⟨b,hb,_,hg⟩ := read_get hr
  intro i b' hb' hn
  have objs := write_objs hw
  have hi := (List.getElem?_eq_some_iff.mp hb').1
  rw [objs.1] at hi
  have ho : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨obj',ho',_,he⟩ := objs.2 i _ ho
  rw [hb'] at ho'; cases ho'
  rcases he with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · rw [e] at hn ⊢
    exact (ht.typed.fits i _ ho).resolve_left hn
  · have hne : b.val ≠ .none := by
      intro eq
      rw [eq] at hg
      cases hway : a.way with
      | nil => simp [hway,Val.get] at hg
      | cons w ws => cases w <;> simp [hway,Val.get,Val.sel,Got.bind] at hg
    rw [hb] at ho
    have eq := Option.some.inj ho
    rw [← eq] at e
    exact set_count_fit ((ht.typed.fits _ _ hb).resolve_left hne) ty fit hg e

theorem change_event_core {pr : Prog} {rest : Rest} {fuel k i room : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place} {n : NumE} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .change p n) (hj : ((M.cx k).f.evs.getD i default).what = .change p n)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hp : FindReady (M.cx k) g ρ st (reset w i).f p) (hn : NumPlaces (FindReady (M.cx k) g ρ st (reset w i).f) n)
    (ty : ReadType (M.cx k) g ρ p (.list room t) false)
    (numTy : NumTy (M.cx k) g ρ n)
    (okFind : Ok (M.cx k) (changeFind (M.cx k) (reset w i) p).2)
    (okNum : Ok (M.cx k) (changeNum (M.cx k) (reset w i) p n))
    (okWrites : Ok (M.cx k) (changeW (M.cx k) (reset w i) p n))
    (hits : ∀ q ∈ (changeFind (M.cx k) (reset w i) p).1.at_, Hit g ρ q)
    (shapeSub : ∀ k, n = .bin 1 (.len p) (.lit k) → MorePlace p)
    (arena : ∀ z s a s', n.eval st ρ = .ok (z,s) → s.place ρ p = .ok (a,s') →
      a.way = [] → NoArenaAt s' a.o)
    (aside : ∀ z s a s' l old s'', n.eval st ρ = .ok (z,s) →
      s.place ρ p = .ok (a,s') → s'.read a = .ok (.list l old) →
      let z' := changeZ n z l.length
      s'.write a (.list l z'.toNat) = .ok s'' →
      Aside g ρ s'' (changeW (M.cx k) (reset w i) p n).f)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (changeW (M.cx k) (reset w i) p n)).2)
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s (changeW (M.cx k) (reset w i) p n) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [change_machine_exact hf he hw]
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,_⟩ := there_ready h.tab h.typ hr hty hi hp h.cov okFind
  obtain ⟨hnum,out⟩ := num_ready h.tab h.typ live.settled numTy
    (hn.imp fun _ h => h.less (there_less okFind)) hc okNum
  rcases out with stop | ⟨z,s,hs,hz,hev⟩
  · simp [stop,bind,Got.bind,Safe]
  · simp only [hz,bind,Got.bind]
    have hfnd := (there_ready (hs.tab h.tab) (h.typ.same hs) hr hty hi (hp.same hs) (hs.cov h.cov) okFind).2
    rcases hfnd with stop | ⟨a,s',hss,hplace,hfound⟩
    · simp [stop,Safe,bind,Got.bind]
    · simp only [hplace,Got.bind]
      rcases hfound with found | ⟨impossible,_⟩
      · obtain ⟨v,hv,hn,hhere⟩ := found.here
        have aty := here_ty found.here
        cases ha : a.s <;> simp only [ha] at hhere
        all_goals try contradiction
        have fit := hhere.2
        cases fit with
        | list hl hk hfit =>
          simp only [hv,Got.bind]
          rename_i l old
          let z' := changeZ n z l.length
          change Safe (if 0 ≤ z' ∧ z' ≤ l.length then
            (s'.write a (.list l z'.toNat)).bind (fun s'' => doneE rest k e s'' ρ) else .stop) _
          by_cases bd : 0 ≤ z' ∧ z' ≤ l.length
          · rw [ite_eq_left bd]
            have oldfit : Fits g.S false g.T (.list l old) (.list room t) := .list hl hk hfit
            have okMid := (tri_writes (c := M.cx k)
              (f := (changeMid (M.cx k) (reset w i) p n).f)
              (H := (changeMid (M.cx k) (reset w i) p n).held)
              (L := (changeFind (M.cx k) (reset w i) p).1.at_)
              (es := []) (by_ := (changeFind (M.cx k) (reset w i) p).1.by_)).mono
                (changeMid (M.cx k) (reset w i) p n) okWrites
            have allowed := change_allowed_cases found.ty (change_allowed okMid)
            have newfit : Fits g.S false g.T (.list l z'.toNat) (.list room t) := by
              rcases allowed with hnum | hzero | ⟨sub,hsub,hn⟩ | ⟨hn,hm⟩
              · exact numeric_count_fit oldfit (by omega) (by rwa [h.typ.D])
              · subst n
                simp only [NumE.eval,Got.ok.injEq,Prod.mk.injEq] at hz
                have ez : z = 0 := hz.1.symm
                simpa [z',changeZ,ez] using zero_count_fit oldfit
              · have shape := shapeSub sub hn
                have hp0 := (more_place_replay shape hs.objs.symm hplace).1
                have hr0 : st.read a = .ok (.list l old) := by rw [← (hs.trans hss).read]; exact hv
                have exactP := exact_list_more_shape shape hp0 hr0
                have fit0 := (exact_sub_fit exactP hsub (hn ▸ hz) hplace hv oldfit).2
                simpa [z',changeZ,hn] using fit0
              · have keepMore := change_read_more okFind okNum
                have hm0 : w.f.more = some p := keepMore.symm.trans hm
                have hfit0 := (More.inc_fit h.more hm0 (hn ▸ hz) hplace hv aty oldfit).2
                simpa [z',changeZ,hn] using hfit0
            obtain ⟨s'',hw'⟩ := read_write_exists hv (.list l z'.toNat)
            have harena := arena z s a s' hz hplace
            have frame := count_write_frame hv hw' harena
            have cov : Cov g ρ s'' (changeW (M.cx k) (reset w i) p n).f :=
              frame.acts_cov (change_acts okWrites) (hss.cov (hs.cov hnum))
                  (aside z s a s' l old s'' hz hplace hv hw')
                  (by obtain ⟨q,hq,way⟩ := found.loan; exact count_write_past hv hw' (hits q hq) way)
            have typ := frame.typ_core ((h.typ.same hs).same hss) (count_write_fit_core ((h.typ.same hs).same hss) hv hw' aty newfit)
            have tab := frame.tab (hss.tab (hs.tab h.tab))
            have hlive := ((live.same hs).same hss).count_write hw' aty newfit harena
            simp only [hw',Got.bind]
            have nonempty : (changeFind (M.cx k) (reset w i) p).1.at_ ≠ [] := by
              obtain ⟨q,hq,_⟩ := found.loan
              intro eq
              change q ∈ (changeFind (M.cx k) (reset w i) p).1.at_ at hq
              rw [eq] at hq
              cases hq
            have hat : AtCore (M.cx k) g ρ s'' (changeW (M.cx k) (reset w i) p n).f := ⟨cov,typ,tab,More.none (change_writes_none nonempty okWrites)⟩
            exact done_core_live_dead (w := w) (i := i) (Grown.refl _) hat hlive okClean (clean s'')
              (congrArg W.f (change_after hj gone).symm) dead guard selected edge
              (by intro p hp; rw [hw] at hp; cases hp)
          · rw [ite_eq_right bd]
            trivial
        | _ => simp_all [Ty.int]
      · contradiction

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure ChangeSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteOn B pr k i ρ w where
  room : Nat
  p : Place
  n : NumE
  t : Ty
  hw : e.what = .change p n
  hj : ((B.M.cx k).f.evs.getD i default).what = .change p n
  hp : FindReady (B.M.cx k) g ρ st (reset w i).f p
  hn : NumPlaces (FindReady (B.M.cx k) g ρ st (reset w i).f) n
  ty : ReadType (B.M.cx k) g ρ p (.list room t) false
  numTy : NumTy (B.M.cx k) g ρ n
  okFind : Ok (B.M.cx k) (changeFind (B.M.cx k) (reset w i) p).2
  okNum : Ok (B.M.cx k) (changeNum (B.M.cx k) (reset w i) p n)
  okWrites : Ok (B.M.cx k) (changeW (B.M.cx k) (reset w i) p n)
  /-- what it changes for the caller is told -/
  hits : ∀ q ∈ (changeFind (B.M.cx k) (reset w i) p).1.at_, Hit g ρ q
  shapeSub : ∀ k, n = .bin 1 (.len p) (.lit k) → MorePlace p
  arena : ∀ z s a s', n.eval st ρ = .ok (z,s) → s.place ρ p = .ok (a,s') →
        a.way = [] → NoArenaAt s' a.o
  aside : ∀ z s a s' l old s'', n.eval st ρ = .ok (z,s) →
        s.place ρ p = .ok (a,s') → s'.read a = .ok (.list l old) →
        let z' := changeZ n z l.length
        s'.write a (.list l z'.toNat) = .ok s'' →
        Aside g ρ s'' (changeW (B.M.cx k) (reset w i) p n).f
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (changeW (B.M.cx k) (reset w i) p n)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (changeW (B.M.cx k) (reset w i) p n) e.gone (B.M.dead k i)

theorem change_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .change (ChangeSite B pr)) : B.Keeps pr .change := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha := site.at_ h
  have edge := site.edge ih ent scope (g := g) (ρ := ρ)
  exact change_event_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hp site.hn site.ty site.numTy site.okFind site.okNum site.okWrites site.hits site.shapeSub site.arena site.aside site.okClean site.clean site.dead site.guard site.selected edge

end Ku.Event.Revised
