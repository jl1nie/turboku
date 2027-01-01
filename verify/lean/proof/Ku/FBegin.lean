import Ku.EventBegin
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventPastSet

/-! # `begin_`: a name begins with nothing in it -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def beginJ (x : Nat) (v : Val) : J Unit := do
  setV x {}
  unsay x
  write { loc := .var x } .gone
  setV x { has := match v with | .none => .none | _ => .full }

/-- The event supplied to the judge and its cleanup suffix. -/
theorem begin_judge {node : Ku.Mean.Node} {x : Nat} {v : Val}
    (h : node.what = .begin_ x v) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do beginJ x v; cleanJ l) := by
  unfold Ku.Judge.does beginJ cleanJ
  rw [h]
  rfl

theorem begin_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {f : Fun} {e : Ev} {x : Nat} {v : Val} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some f) (he : f.evs[i]? = some e)
    (hw : e.what = .begin_ x v) :
    step pr rest n (.ev k i ρ) st =
      doneE rest k e (new st ρ x v).1 (new st ρ x v).2 := by
  rw [step_ev hf he]
  simp only [evE, hw]

def initialVF (v : Val) : VF := { has := match v with | .none => .none | _ => .full }

def Begun (x : Nat) (v : Val) (f f' : Fact) : Prop :=
  ∃ mid, Went x f mid ∧
    f' = { mid with vs := mid.vs.setIfInBounds x (initialVF v) }

/-- The E lemma tri_leaves gives the judge-side invalidation on begin; the
last assignment records precisely the presence/absence of the new value. -/
theorem tri_begin {c : Cx} {f : Fact} {H : List VF} {x : Nat} {v : Val} :
    Tri c (fun w => w.f = f ∧ w.held = H) (beginJ x v)
      fun _ w => Begun x v f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans := by
  let tail : Unit → J Unit := fun _ => do
    act { loc := .var x } .gone
    setV x { has := match v with | .none => .none | _ => .full }
  have h := congrArg (fun m : J Unit => m >>= tail) (begin_reorder x)
  have h' : beginJ x v = (do
      unsay x
      setV x { has := .none }
      act { loc := .var x } .gone
      setV x { has := match v with | .none => .none | _ => .full }) := by
    simpa only [beginJ, write, tail, bind_assoc] using h
  rw [h']
  have h3 := tri_bind (tri_leaves (y := x) (f := f) (H := H) (c := c)) fun _ =>
    (tri_upd (c := c) (g := fun a => { a with vs := a.vs.setIfInBounds x (initialVF v) })
      (P := fun w => Went x f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans)
      (Q := fun _ w => Begun x v f w.f ∧ w.held = H ∧ ∀ a ∈ H, Off x a.loans)
      fun w hw => ⟨⟨w.f, hw.1, rfl⟩, hw.2⟩)
  simpa only [bind_assoc, setV, initialVF] using h3

theorem initial_val {g : Call} {ρ : Env} {st : St} {v : Val}
    (hr : refs v = []) (hc : codesOf v = []) :
    Val' g ρ st v (initialVF v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases v <;> simp [initialVF]
  · cases v <;> simp [initialVF]
  · simp [hr]
  · simp [hc]
  · simp [hr]

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_is_other {g : Call} {ρ : Env} {st : St} {v : Val} {x : Nat} {l : Loc} {o : Nat}
    (off : l ≠ .var x) (h : Is g ρ st l o) : Is g (newEnv ρ st x) (newSt st v) l o := by
  cases l <;> try exact h
  · change (newEnv ρ st x).lookup _ = some o
    rw [new_lookup_other (fun e => off (congrArg Loc.var e))]
    exact h
  · obtain ⟨b,hb,hn⟩ := h
    exact ⟨b,new_obj_forward hb,hn⟩

theorem live_or_bad {g : Call} {ρ : Env} {st : St} {v : Val} {A : VF}
    (h : Val' g ρ st v A) (hn : v ≠ .none) (nb : ∀ w, A.has ≠ .bad w) :
    A.has = .full ∨ A.has = .maybe := by
  cases he : A.has
  · exact (hn (h.empty he)).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (nb _ he).elim

/-- The weakened Val' is crucial: a bad value needs neither a Tells
witness nor a captured-variable witness. For live/maybe values Went
gives Off. A none value has no reference and no code. -/
theorem new_val_off {g : Call} {ρ : Env} {st : St} {v u : Val} {x : Nat} {A : VF}
    (h : Val' g ρ st u A)
    (off : A.has = .full ∨ A.has = .maybe → Off x A.loans) :
    Val' g (newEnv ρ st x) (newSt st v) u A := by
  refine ⟨h.empty,h.full,?_,?_,?_⟩
  · intro nb r hr
    have hn : u ≠ .none := by intro e; simp [e,refs] at hr
    obtain ⟨l,hl,ht⟩ := h.loans nb r hr
    exact ⟨l,hl,new_tells_other (off (live_or_bad h hn nb) l hl) ht⟩
  · intro k hk
    obtain ⟨h1,h2⟩ := h.codes k hk
    refine ⟨h1,fun nb p hp => ?_⟩
    have hn : u ≠ .none := by intro e; simp [e,codesOf] at hk
    obtain ⟨l,hl,hi⟩ := h2 nb p hp
    exact ⟨l,hl,new_is_other (off (live_or_bad h hn nb) l hl) hi⟩
  · intro e r hr
    obtain ⟨l,hl,ht,hg⟩ := h.good e r hr
    exact ⟨l,hl,new_tells_other (off e l hl) ht,fun h0 => new_there (hg h0)⟩

/-- G: no caller-owned outgoing fact uses the callee's rebinding name.
Unlike variable Val', Cov.outs still requires structural Tells for bad
out facts, so this lifetime boundary is stated explicitly. -/
def OutOff (x : Nat) (f : Fact) : Prop := ∀ l u, (l,u) ∈ f.outs → Off x u.loans

theorem new_begin_rebind {g : Call} {ρ : Env} {st : St} {x : Nat} {v : Val}
    {f f' : Fact} (hc : Cov g ρ st f) (hx : x < f.vs.size) (bound : NewBoundary g ρ st)
    (hr : refs v = []) (hcode : codesOf v = []) (begun : Begun x v f f')
    (outOff : OutOff x f)
    (aside : Aside g (newEnv ρ st x) (newSt st v) f') :
    Cov g (newEnv ρ st x) (newSt st v) f' := by
  obtain ⟨mid,hw,rfl⟩ := begun
  obtain ⟨r1,r2,r3,r4⟩ := hw.rest
  have hx' : x < mid.vs.size := by rwa [hw.size]
  have other : ∀ y, y ≠ x → ((mid.vs.setIfInBounds x (initialVF v)).getD y {}) = mid.vs.getD y {} :=
    fun y hy => by rw [getD_set, ite_eq_right (fun h => hy h.1.symm)]
  refine ⟨?_,?_,?_,?_,aside.1.marks,aside.1.made,aside.1.classes,?_,?_,aside.2,aside.1.last,?_⟩
  · intro y o hy
    simp only [Array.size_setIfInBounds, hw.size]
    by_cases h : y = x
    · simpa [h] using hx
    · rw [new_lookup_other h] at hy
      exact hc.size y o hy
  · intro y hy
    by_cases h : y = x
    · subst y
      exact ⟨st.objs.length,{val := v},new_lookup_self ρ st x,new_obj_self st v,rfl⟩
    · rw [other y h] at hy
      obtain ⟨o,b,ho,hb,hl⟩ := hc.there y (by rw [← has_of_less (hw.vs y h).1 (.inl hy)]; exact hy)
      exact ⟨o,b,by rwa [new_lookup_other h],new_obj_forward hb,hl⟩
  · intro y o b hy hb hl
    by_cases h : y = x
    · subst y
      rw [new_lookup_self] at hy; cases hy
      rw [new_obj_self] at hb; cases hb
      rw [getD_none, ite_eq_left hx']
      exact initial_val hr hcode
    · rw [new_lookup_other h] at hy
      rw [new_obj_old (bound.vars y o hy)] at hb
      rw [other y h]
      refine new_val_off ((hw.vs y h).1.val (hc.vars y o b hy hb hl)) ?_
      intro hv l hl'
      exact (hw.vs y h).2 hv l (by rwa [← (hw.vs y h).1.1])
  · intro y d u hot hlu r hur
    obtain ⟨l,hlo,ht,hg⟩ := hc.outs y d u hot (new_out_back bound hlu) r hur
    have off : l.loc ≠ .var x := by
      rcases hlo with rfl | ⟨A,hA,hL⟩
      · simp [loan]
      · exact outOff _ A hA l hL
    refine ⟨l,?_,new_tells_other off ht,?_⟩
    · rcases hlo with h | ⟨A,hA,hL⟩
      · exact .inl h
      · obtain ⟨B,hB,hLess,_⟩ := hw.outs _ _ hA
        exact .inr ⟨B,hB,by rw [hLess.1]; exact hL⟩
    · intro stale old hg'
      apply new_there
      refine hg (by rw [← r1]; exact stale) ?_ (hg'.imp (fun ⟨safe,hq⟩ => ⟨?_,hq⟩) id)
      · intro hOld hNode
        rw [← r3]
        exact old (by rw [r2]; exact hOld) (by obtain ⟨b,hb,hn⟩ := hNode; exact ⟨b,new_obj_forward hb,hn⟩)
      · intro A w hA hn
        obtain ⟨B,hB,hLess,_⟩ := hw.outs _ _ hA
        rcases hLess.2.2 with h | ⟨w',h⟩
        · exact safe B w hB (h.trans hn)
        · exact safe B w' hB h
  · intro y l h
    obtain ⟨hy,l',hl',he⟩ := hw.flags y l h
    have hf := hc.flags y l' hl'
    rcases he with ⟨rfl,rfl⟩ | ⟨k,k',rfl,rfl,hk⟩
    · simp only [Flag, new_var_eq bound hy]
      exact hf
    · intro n hn hn0 z hz
      rw [new_var_eq bound hy] at hn
      obtain ⟨hz',hzx⟩ := hk z hz
      rw [new_var_eq bound hzx]
      exact hf n hn hn0 z hz'
  · intro l u n h hlu hot stale r hur renew
    apply new_there
    refine hc.stale l u n (by rw [← r4]; exact h) (new_glob_back bound hlu) hot (by rw [← r1]; exact stale) r hur ?_
    intro old node
    have hN : OfNode (newSt st v) r := by obtain ⟨b,hb,hn⟩ := node; exact ⟨b,new_obj_forward hb,hn⟩
    rw [← r3, ← r4]
    exact renew (by rw [r2]; exact old) hN
  · rcases hw.asked with e | ⟨e,off⟩
    · rw [e]; trivial
    · rw [e]
      have h := hc.asked
      cases hq : f.asked with
      | none => trivial
      | some item =>
        obtain ⟨p,t,L⟩ := item
        rw [hq] at h
        obtain ⟨a,ha,⟨l,hl,hot,way⟩,htags⟩ := h
        have hl' : l.loc ≠ .var x := by intro eq; rw [eq] at hl; exact off p t L hq hl
        exact ⟨a,ha,⟨l,hl,hot,new_way_other hl' way⟩,fun ht => by
          obtain ⟨u,ls,hu,hm⟩ := htags ht
          exact ⟨u,ls,new_read hu,hm⟩⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem begin_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {v : Val}
    (hj : (c.f.evs.getD i default).what = .begin_ x v)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c ((beginJ x v c) (reset w i)).2).2 := by
  unfold judgeAfter reset
  rw [gone,begin_judge hj]
  rfl

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def NoVarLoan (a : Loan) : Prop := ∀ x, a.loc ≠ .var x

def NoVarVF (v : VF) : Prop := ∀ a ∈ v.loans, NoVarLoan a

def NoVarOuts (f : Fact) : Prop := ∀ l v, (l,v) ∈ f.outs → NoVarVF v

theorem noVar_off {f : Fact} (h : NoVarOuts f) : OutOff x f :=
  fun l v hv a ha => h l v hv a ha x

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- An executable condition on the type and the same fuel used by Mean.zero.
Only storage that is actually initialized needs an inhabitable zero. An empty
non-numeric list deliberately retains .none in its inactive slots. -/
def zeroReady (D : Defs) : Nat → Ty → Bool
  | 0, _ => false
  | d+1, .arr n t => n == 0 || zeroReady D d t
  | d+1, .list n t => n == 0 || !D.numbers Defs.deep t || zeroReady D d t
  | d+1, .struct i a => (D.fields i a).all (zeroReady D d)
  | d+1, .enum i a =>
    match (D.variants i a).head? with
    | some ts => ts.all (zeroReady D d)
    | none => false
  | _, .slice .. => true
  | _, t => isNum t

/-- All actually present slots of an initialized value have the declared
type. This includes the inactive slots of numeric lists, but not vacant
slots of non-numeric lists. The property is independent of the object table. -/
theorem zero_fits {S : World} {H : Bool} {T : Objs} (d : Nat) (t : Ty)
    (h : zeroReady S.D d t = true) :
    Fits S H T (Mean.zero S.D d t) t := by
  induction d generalizing t with
  | zero => simp [zeroReady] at h
  | succ d ih =>
    cases t <;> simp [zeroReady, isNum, Ty.int] at h
    all_goals try (first | exact .junk (by simp [Ty.int]) | exact .int (by simp [Ty.int]) | exact .zero)
    case arr n t =>
      rw [Mean.zero]
      refine .arr (by simp) ?_
      intro v hv
      obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hv
      exact ih t (h.resolve_left (by omega))
    case list n t =>
      rw [Mean.zero]
      refine .list (by simp) (by simp) ?_
      intro i v hv hi
      have hm := List.mem_replicate.mp (List.mem_of_getElem? hi)
      by_cases hn : S.D.numbers Defs.deep t = true
      · rw [ite_eq_left hn] at hm
        rw [hm.2]
        exact ih t (by rcases h with (e|e)|e <;> simp_all)
      · rw [ite_eq_right hn] at hm
        rw [hm.2] at hv
        simp [hn] at hv
    case struct i a =>
      rw [Mean.zero]
      refine .tup (by simp) ?_
      intro n v t hv ht
      rw [List.getElem?_map, ht] at hv
      simp at hv
      subst v
      exact ih t (h t (List.mem_of_getElem? ht))
    case enum i a =>
      cases he : (S.D.variants i a).head? with
      | none => simp [he] at h
      | some ts =>
        simp [he] at h
        have ht0 : (S.D.variants i a)[0]? = some ts := by simpa only [List.head?_eq_getElem?] using he
        have hd : (S.D.variants i a).headD [] = ts := by
          cases hl : S.D.variants i a with
          | nil => simp [hl] at he
          | cons t l => simp [hl] at he; subst t; simp
        rw [Mean.zero,hd]
        refine .alt ht0 (by simp) ?_
        intro n v t hv ht
        rw [List.getElem?_map, ht] at hv
        simp at hv
        subst v
        exact ih t (h t (List.mem_of_getElem? ht))

end Ku.Cover
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

theorem zero_fits_deep {S : World} {H : Bool} {T : Objs} {t : Ty}
    (h : zeroReady S.D Defs.deep t = true) :
    Fits S H T (Mean.zero S.D Defs.deep t) t :=
  zero_fits Defs.deep t h

/-- Zero never invents a reference or a closure. The special empty slice
does not count as a reference. This holds even if the type is not zeroReady. -/
theorem zero_refs_codes (D : Defs) (d : Nat) (t : Ty) :
    refs (Mean.zero D d t) = [] ∧ codesOf (Mean.zero D d t) = [] := by
  have listEmpty : ∀ l : List Val, (∀ v ∈ l, refs v = [] ∧ codesOf v = []) →
      refsL l = [] ∧ codesL l = [] := by
    intro l
    induction l with
    | nil => simp [refsL,codesL]
    | cons v l ih =>
      intro h
      have hh := h v (by simp)
      have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp [refsL,codesL,hh.1,hh.2,ht.1,ht.2]
  induction d generalizing t with
  | zero => simp [Mean.zero,refs,codesOf]
  | succ d ih =>
    cases t <;> simp only [Mean.zero,refs,codesOf]
    all_goals try (exact ⟨True.intro,True.intro⟩)
    case arr n t =>
      apply listEmpty
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact ih t
    case list n t =>
      apply listEmpty
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      split
      · exact ih t
      · exact ⟨rfl,rfl⟩
    case struct i a =>
      apply listEmpty
      intro v hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      exact ih t
    case enum i a =>
      apply listEmpty
      intro v hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      exact ih t

end Ku.Cover
namespace Ku.Cover
open Ku.Base
set_option autoImplicit true

/-- The exact initial value emitted by Mean.begin_. -/
def beginValue (D : Defs) (t : Ty) : Val :=
  if Mean.hasArray D t && !Mean.unmade D Defs.deep t then Mean.zero D Defs.deep t else .none

theorem begin_value_fits {S : World} {T : Objs} {t : Ty}
    (h : (Mean.hasArray S.D t && !Mean.unmade S.D Defs.deep t) = true → zeroReady S.D Defs.deep t = true) :
    Fits S true T (beginValue S.D t) t ∧
    (beginValue S.D t ≠ .none → Fits S false T (beginValue S.D t) t) := by
  unfold beginValue
  by_cases ha : (Mean.hasArray S.D t && !Mean.unmade S.D Defs.deep t) = true
  · rw [ite_eq_left ha]
    exact ⟨zero_fits_deep (h ha), fun _ => zero_fits_deep (h ha)⟩
  · rw [ite_eq_right ha]
    exact ⟨.none rfl, fun e => False.elim (e rfl)⟩

theorem begin_value_refs_codes (D : Defs) (t : Ty) :
    refs (beginValue D t) = [] ∧ codesOf (beginValue D t) = [] := by
  unfold beginValue
  split
  · exact zero_refs_codes D Defs.deep t
  · exact ⟨rfl,rfl⟩

theorem begin_value_scalar (D : Defs) (t : Ty) :
    (t.int = true ∨ t = .bool) → beginValue D t ≠ .junk := by
  cases t <;> intro ht <;> try (rcases ht with ht | ht <;> contradiction)
  all_goals intro he; cases he

end Ku.Cover
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem new_fine_push {g : Call} {k x : Nat} {ρ : Env} {st : St} {v : Val}
    (h : Fine g.S g.T k ρ st) (fit : Fits g.S true g.T v (g.S.ty k x)) :
    Fine g.S (g.T.push ⟨g.S.ty k x,false,false⟩) k (newEnv ρ st x) (newSt st v) := by
  obtain ⟨U,le,keep⟩ := new_keeps h fit (show new st ρ x v = (newSt st v,newEnv ρ st x) from rfl)
  let V := g.T.push ⟨g.S.ty k x,false,false⟩
  have size : U.n = V.n := by
    rw [← keep.mem.size]
    simp [V,Objs.push,h.mem.size]
  have slotBound : g.T.n < U.n := by simp [size,V,Objs.push]
  have he := keep.env x st.objs.length (new_lookup_self ρ st x)
  have hb := keep.mem.node st.objs.length {val := v} (new_obj_self st v)
  have slot : U g.T.n = ⟨g.S.ty k x,false,false⟩ := by
    rw [h.mem.size] at he hb
    have nn : (U g.T.n).node = false := by cases e : (U g.T.n).node <;> simp_all
    cases eq : U g.T.n with
    | mk t node text =>
      simp only [eq] at he nn
      rw [he.2.1,nn,he.2.2]
  have ul : Objs.le U V := by
    refine ⟨Nat.le_of_eq size,fun o ho => ?_⟩
    by_cases e : o = g.T.n
    · subst o; simp [V,Objs.push,slot]
    · have hlt : o < g.T.n := by simp [V,Objs.push] at size; omega
      simp [V,Objs.push,e,le.2 o hlt]
  exact fine_le_same_size keep ul size

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem begin_more_none {c : Cx} {x : Nat} {v : Val} :
    Tri c (fun _ => True) (beginJ x v) fun _ w => w.f.more = none := by
  unfold beginJ
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  refine by_seq (tri_upd (fun _ _ => trivial)) fun _ => ?_
  have h : Tri c (fun _ => True) (act {loc := .var x} .gone) fun _ w => w.f.more = none :=
    tri_act (F := fun _ => True) (G := fun f => f.more = none)
      (fun _ _ _ => by simp [Cx.actOn])
  exact tri_bind h fun _ => tri_upd fun _ h => h

theorem event_begin_core {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {v : Val} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .begin_ x v) (hj : ((M.cx k).f.evs.getD i default).what = .begin_ x v)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (init : v = beginValue g.S.D (g.S.ty k x))
    (zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true)
    (world : g.S.ty k x = handTy (M.cx k) x)
    (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (outs : NoVarOuts w.f)
    (oldAside : Aside (newVarG g k x) ρ st w.f)
    (ok : Ok (M.cx k) ((beginJ x v (M.cx k)) (reset w i)).2)
    (aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (M.cx k)) (reset w i)).2.f)
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) ((beginJ x v (M.cx k)) (reset w i)).2).2)
    (clean : CoreCleanRule M.S (M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
      ((beginJ x v (M.cx k)) (reset w i)).2 e.gone ((M.dead k i).filter (· != x)))
    (dead : DeadEdges M k e ((M.dead k i).filter (· != x)))
    (guard : CoreGuardRule (M.cx k) (newEnv ρ st x) e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w (newEnv ρ st x) e)
    (edge : CoreEdgeRule M rest k i w g (newEnv ρ st x)) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨fitWeak,fit⟩ := begin_value_fits (T := g.T) zeroCheck
  rw [← init] at fitWeak fit
  have ready : ScalarReady (g.S.ty k x) v := by
    rw [init]
    exact begin_value_scalar _ _
  obtain ⟨hr,hcode⟩ := begin_value_refs_codes g.S.D (g.S.ty k x)
  rw [← init] at hr hcode
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have oldCov := grown_cov le live.fine.mem h.cov (fun p a h => live.asked_bound h) oldAside
  have oldTyp := h.typ.grow (U := U) le live.fine.mem (fun x o h => (live.fine.env x o h).1)
    (fun x d r h => Nat.lt_of_lt_of_le (live.outs_before x d r h) live.base_le)
    (Nat.le_trans live.globals_le live.base_le) (push_kinds_core h.typ _ (by simp))
  have oldTab := grown_tab le live.fine.mem h.tab
  have bound' : NewBoundary (newVarG g k x) ρ st :=
    ⟨live.toLiveBase.boundary.vars,live.toLiveBase.boundary.outs,live.toLiveBase.boundary.globs⟩
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by rw [live.fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot (M.cx k) (newVarG g k x) st x v := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy (M.cx k) x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro hn; change Fits g.S false U v (U st.objs.length).ty; rw [kind]; exact fits_le le (fit hn)
  have grow : Grown g (newVarG g k x) := ⟨U,rfl,le⟩
  have hl := live.new_env grow (new_fine_push live.fine fitWeak) mine ready
  have begun := (tri_begin (c := M.cx k) (f := w.f) (H := w.held) (x := x) (v := v)).spec (reset w i) ⟨rfl,rfl⟩ ok
  rw [begin_machine hf he hw]
  exact done_core_live_dead (w := w) (i := i) grow
    ⟨new_begin_rebind oldCov hx bound' hr hcode begun.1 (noVar_off outs) aside,
      new_typ_core oldTyp slot,new_tab oldTab bound',More.none (begin_more_none.spec (reset w i) trivial ok)⟩ hl okClean clean
    (congrArg W.f (begin_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

structure BeginSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  v : Val
  x : Nat
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .begin_ x v
  hj : ((B.M.cx k).f.evs.getD i default).what = .begin_ x v
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  init : v = beginValue g.S.D (g.S.ty k x)
  zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true
  world : g.S.ty k x = handTy (B.M.cx k) x
  mine : g.mine x = true
  hx : x < w.f.vs.size
  outs : NoVarOuts w.f
  oldAside : Aside (newVarG g k x) ρ st w.f
  ok : Ok (B.M.cx k) ((beginJ x v (B.M.cx k)) (reset w i)).2
  aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (B.M.cx k)) (reset w i)).2.f
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((beginJ x v (B.M.cx k)) (reset w i)).2).2
  clean : CoreCleanRule B.M.S (B.M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
        ((beginJ x v (B.M.cx k)) (reset w i)).2 e.gone ((B.M.dead k i).filter (· != x))
  dead : DeadEdges B.M.toForm k e ((B.M.dead k i).filter (· != x))
  guard : CoreGuardRule (B.M.cx k) (newEnv ρ st x) e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w (newEnv ρ st x) e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem begin_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .begin_ (BeginSite B pr)) : B.Keeps pr .begin_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := newEnv ρ st site.x)
  exact event_begin_core site.hf site.he site.hw site.hj site.gone ha h.2.1
    site.init site.zeroCheck site.world site.mine site.hx site.outs site.oldAside site.ok site.aside
    site.okClean site.clean site.dead site.guard site.selected edge

end Ku.Event.Revised
