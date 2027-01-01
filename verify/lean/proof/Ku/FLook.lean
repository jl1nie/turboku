import Ku.EventDeep
import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventMoreJudge
import Ku.EventNumCore
import Ku.EventPastLook

/-! # `look`: a place is looked at -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem look_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .look p false) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do discard (there p); cleanJ l) := by
  unfold Ku.Judge.does cleanJ
  rw [h]
  rfl

end Ku.Event
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Values reachable by the deep read. Unlike Cover.Reach, this follows
ordinary lent references and all counted elements, not shared nodes.
It is a semantic memory relation, not a statement about St.whole. -/
inductive DeepFrom (st : St) (roots : List Val) : Val → Prop
  | root : v ∈ roots → DeepFrom st roots v
  | tup : DeepFrom st roots (.tup l) → v ∈ l → DeepFrom st roots v
  | alt : DeepFrom st roots (.alt t l) → v ∈ l → DeepFrom st roots v
  | own : DeepFrom st roots (.own k l) → v ∈ l → DeepFrom st roots v
  | list : DeepFrom st roots (.list l k) → v ∈ l.take k → DeepFrom st roots v
  | lent : DeepFrom st roots (.ref o w wr none b false) →
      st.read {o := o, way := w} = .ok v → DeepFrom st roots v
  | slice : DeepFrom st roots (.ref o w wr (some (i,k)) b false) →
      j < k → st.read {o := o, way := w ++ [.idx (i+j)]} = .ok v →
      DeepFrom st roots v

/-- All values reached by the deep read are present; ordinary reference
targets are readable. G/I still have to provide this from Judge.deep
and the typed memory relation. Shared references are not followed. -/
structure DeepReady (st : St) (roots : List Val) : Prop where
  present : ∀ v, DeepFrom st roots v → v ≠ .none
  lent : ∀ o w wr b, DeepFrom st roots (.ref o w wr none b false) →
    ∃ v, st.read {o := o, way := w} = .ok v
  slice : ∀ o w wr b i k, DeepFrom st roots (.ref o w wr (some (i,k)) b false) →
    ∀ j < k, ∃ v, st.read {o := o, way := w ++ [.idx (i+j)]} = .ok v

local instance : LawfulMonad Base.Got :=
  LawfulMonad.mk' Base.Got (by intro α x; cases x <;> rfl) (by intros; rfl)
    (by intro α β γ x f g; cases x <;> rfl)

theorem mapM_ok_deep {α β : Type} {l : List α} {m : α → Base.Got β}
    {P : α → β → Prop}
    (h : ∀ a ∈ l, ∃ b, m a = .ok b ∧ P a b) :
    ∃ bs, l.mapM m = .ok bs ∧ ∀ b ∈ bs, ∃ a ∈ l, P a b := by
  induction l with
  | nil => exact ⟨[],rfl,by intro y hy; cases hy⟩
  | cons a l ih =>
    obtain ⟨b,hb,hP⟩ := h a (by simp)
    obtain ⟨bs,hbs,hPs⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨b::bs,?_,?_⟩
    · rw [List.mapM_cons,hb,hbs]; rfl
    ·
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a,by simp,hP⟩
      · obtain ⟨a,ha,hP⟩ := hPs y hy
        exact ⟨a,List.mem_cons_of_mem _ ha,hP⟩

theorem whole_safe_of_ready {st : St} {roots : List Val} (h : DeepReady st roots) :
    ∀ (n : Nat) (l : List Val), (∀ v ∈ l, DeepFrom st roots v) →
      Safe (st.whole n l) (fun _ => True) := by
  intro n
  induction n with
  | zero => intro l hl; trivial
  | succ n ih =>
    intro l hl
    cases l with
    | nil => trivial
    | cons v rest =>
      have hv := hl v (by simp)
      have hrest : ∀ v ∈ rest, DeepFrom st roots v := fun v hv => hl v (List.mem_cons_of_mem _ hv)
      cases v with
      | none => exact (h.present _ hv rfl).elim
      | junk | int | code | mark => exact ih rest hrest
      | tup l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .tup hv hm; exact hrest v hm)
      | alt t l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .alt hv hm; exact hrest v hm)
      | own k l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .own hv hm; exact hrest v hm)
      | list l k =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .list hv hm; exact hrest v hm)
      | ref o w wr ss b node =>
        cases node with
        | true => exact ih rest hrest
        | false =>
          cases ss with
          | none =>
            obtain ⟨v,hv'⟩ := h.lent o w wr b hv
            simp only [St.whole,bind,Base.Got.bind,hv']
            exact ih _ (fun u hu => by rcases List.mem_cons.mp hu with rfl|hu; exact .lent hv hv'; exact hrest u hu)
          | some z =>
            obtain ⟨i,k⟩ := z
            obtain ⟨vs,hvs,hall⟩ := mapM_ok_deep
              (l := List.range k) (m := fun j => st.read {o := o,way := w ++ [.idx (i+j)]})
              (P := fun j v => j < k ∧ st.read {o := o,way := w ++ [.idx (i+j)]} = .ok v)
              (fun j hj => by
                have hj' := List.mem_range.mp hj
                obtain ⟨v,hv'⟩ := h.slice o w wr b i k hv j hj'
                exact ⟨v,hv',hj',hv'⟩)
            simp only [St.whole,bind,Base.Got.bind,hvs]
            refine ih _ fun v hv' => ?_
            rcases List.mem_append.mp hv' with hm | hm
            · obtain ⟨j,_,hj,hr⟩ := hall v hm
              exact .slice hv hj hr
            · exact hrest v hm

theorem whole_ready {st : St} {v : Val} (h : DeepReady st [v]) (n : Nat) :
    Safe (st.whole n [v]) (fun _ => True) :=
  whole_safe_of_ready h n [v] fun _ h => .root h

theorem tri_deep_f {c : Cx} {f : Fact} {l : List Loan} :
    Tri c (fun w => w.f = f) (deep l) fun _ w => w.f = f := by
  unfold deep
  refine by_seq (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
  refine tri_onward_f (fun a => ?_) n _
  cases a
  · exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun v => tri_pure fun _ h => h.2
  all_goals exact tri_pure fun _ h => h

def deepTail (r : Found) : J Unit := do
  for a in r.at_ do
    if ← ofD fun D => views D r.ty then
      let (l,_) ← inLoc a.loc
      for l in ← deep l do match l with | .var _ => pure () | _ => touch l; looks l
      if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) l

def deepLookJ (p : Place) : J Unit := do
  let r ← there p
  deepTail r

/-- aheadAll performs further inLoc reads, which do not change Fact;
the recorded touch/past summary is deliberately not equated. -/
theorem tri_ahead_f {c : Cx} {f : Fact} {l : List Loan} :
    Tri c (fun w => w.f = f) (ahead l) fun _ w => w.f = f := by
  unfold ahead
  refine tri_bind (tri_mapM (Z := fun _ _ => True) fun a _ => ?_) fun _ => tri_pure fun _ h => h.1
  exact tri_ite (fun _ => tri_pure fun _ h => ⟨h,trivial⟩) fun _ =>
    tri_bind (tri_inLoc_f.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h,trivial⟩

theorem tri_aheadAll_f {c : Cx} {f : Fact} : ∀ {n l},
    Tri c (fun w => w.f = f) (aheadAll n l) fun _ w => w.f = f
  | 0, _ => tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | _ + 1, _ => tri_bind tri_ahead_f fun _ => tri_ite (fun _ => tri_pure fun _ h => h) fun _ => tri_aheadAll_f

theorem tri_deepTail_f {c : Cx} {f : Fact} {r : Found} :
    Tri c (fun w => w.f = f) (deepTail r) fun _ w => w.f = f := by
  unfold deepTail
  refine tri_bind (tri_for (I := fun _ w => w.f = f) fun a _ _ => ?_) fun _ => tri_pure fun _ h => h
  refine by_look ⟨_,fun _ => rfl⟩ fun b => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
  refine tri_bind (tri_inLoc_f.post fun _ _ h => h.1) fun (lo,_) => ?_
  refine tri_bind tri_deep_f fun ls => ?_
  -- The forIn expression in the judge is the same traversal.
  refine by_seq ?_ fun _ => ?_
  · refine tri_for (I := fun _ w => w.f = f) fun l _ _ => ?_
    cases l
    · exact tri_pure fun _ h => h
    all_goals
      exact by_seq ((tri_touch (· = f)).post fun _ _ h => h.1) (fun _ =>
        by_seq (tri_looks_recorded.post fun _ _ h => h.1) (fun _ => tri_pure fun _ h => h))
  · refine by_look ⟨_,fun _ => rfl⟩ fun b => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
    have hplaces : Tri c (fun w => w.f = f) places (fun _ w => w.f = f) :=
      ⟨fun _ h => h,fun _ h _ => h⟩
    refine tri_bind hplaces fun n => ?_
    change Tri c (fun w => w.f = f) (do let _ ← aheadAll n lo; pure (ForInStep.yield PUnit.unit)) _
    exact by_seq tri_aheadAll_f fun _ => tri_pure fun _ h => h

theorem deepLook_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .look p true) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do deepLookJ p; cleanJ l) := by
  unfold Ku.Judge.does deepLookJ deepTail cleanJ
  rw [h]
  simp only [bind_assoc]
  rfl

/-- G/I: the judge's successful deep walk has a matching memory witness.
The structural witness DeepReady is sufficient for every fuel value;
whole_ready proves the actual recursive machine check. -/
def DeepRule (st : St) (ρ : Env) (p : Place) : Prop :=
    ∀ a s v, readP st ρ p = .ok (a,s,v) → DeepReady s [v]

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem look_prefix_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a, s, _) =>
      AtCore c g ρ (s.saw a) ((there p false c) w).2.f ∧ Same st (s.saw a) := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (hT h.tab h.typ hr hp hi hP).spec w h.cov ok
  have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok
  exact (readP_safe_core h.typ hfind).map fun (a, s, v) hs => by
    have same : Same st (s.saw a) := hs.trans same_saw
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun p hp => (h.more.same same) p (hm.symm.trans hp)⟩,same⟩

theorem look_shallow_core {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool}
    
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p false)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i)) (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((there p false c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St), CoreCleanRule M.S c k rest g ρ (s.saw a) ((there p false c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have hstep : evE pr rest n k e ρ st =
      (readP st ρ p).bind fun (a, s, _) => doneE rest k e (s.saw a) ρ := by
    simp only [evE, hw, readP, Bool.false_eq_true, ite_false]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
    | stop => rfl
    | bad z => rfl
  rw [hstep]
  exact Safe.bind (look_prefix_core h hT hP ty ok) fun (a, s, v) _ ⟨hc,hs⟩ =>
    done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s) (by
        unfold judgeAfter
        rw [gone,look_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

theorem deepLook_read_core {P : Place → Prop} {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : AtCore c g ρ st w.f)
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) => AtCore c g ρ (s.sees a v) ((deepLookJ p c) w).2.f ∧ Same st (s.sees a v) := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  have fact : ((deepLookJ p c) w).2.f = w'.f := ht.spec w' rfl ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (hT h.tab h.typ hr hty hi hP).spec w h.cov ok'
  exact (readP_safe_core h.typ hfind).map fun (a,s,v) hs => by
    rw [fact]
    have same : Same st (s.sees a v) := hs.trans same_sees
    have hm := (tri_there_more (c := c) (m := w.f.more) (p := p)).spec w rfl ok'
    exact ⟨⟨same.cov hc,h.typ.same same,same.tab h.tab,
      fun p hp => (h.more.same same) p (hm.symm.trans hp)⟩,same⟩

theorem event_look_deep_core {P : Place → Prop} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor c g ρ P) (hP : P p) (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w0).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CoreCleanRule M.S c k rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have eq : evE pr rest n k e ρ st =
    (readP st ρ p).bind fun (a,s,v) => (s.whole n [v]).bind fun _ =>
      doneE rest k e (s.sees a v) ρ := by
    simp only [evE,hw,readP,ite_true]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a,s⟩ := a; cases hs : s.read a <;> simp [bind,Base.Got.bind,hs,pure]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind (deepLook_read_core h hT hP ty ok) fun (a,s,v) he ⟨hc,hs⟩ =>
    Safe.bind (whole_ready (ready a s v he) n) fun _ _ _ =>
      done_core_live_dead (w := w) (i := i) (Grown.refl _) hc (live.same hs) okClean (clean a s v) (by
        unfold judgeAfter
        rw [gone,deepLook_judge hj]
        rfl) dead guard selected edge (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure LookShallowSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .look p false
  hj : ((B.M.cx k).f.evs.getD i default).what = .look p false
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  ty : ReadType (B.M.cx k) g ρ p t b
  ok : Ok (B.M.cx k) ((there p false (B.M.cx k)) (reset w i)).2
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((there p false (B.M.cx k)) (reset w i)).2).2
  clean : ∀ (a : Base.At) (s : St), CoreCleanRule B.M.S (B.M.cx k) k rest g ρ (s.saw a) ((there p false (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lookShallow_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LookShallowSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact look_shallow_core (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.hT site.hP site.ty site.ok site.okClean site.clean site.dead site.guard site.selected edge

structure LookDeepSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  P : Place → Prop
  p : Place
  t : Ty
  b : Bool
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .look p true
  hj : ((B.M.cx k).f.evs.getD i default).what = .look p true
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  hT : ThereCoreFor (B.M.cx k) g ρ P
  hP : P p
  ty : ReadType (B.M.cx k) g ρ p t b
  ok : Ok (B.M.cx k) ((deepLookJ p (B.M.cx k)) (reset w i)).2
  ready : DeepRule st ρ p
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k)) ((deepLookJ p (B.M.cx k)) (reset w i)).2).2
  clean : ∀ (a : Base.At) (s : St) (v : Val),
        CoreCleanRule B.M.S (B.M.cx k) k rest g ρ (s.sees a v) ((deepLookJ p (B.M.cx k)) (reset w i)).2 e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem lookDeep_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : LookDeepSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_look_deep_core (w := w) (w0 := reset w i) site.hf site.he site.hw rfl rfl site.hj site.gone ha h.2.1 site.hT site.hP site.ty site.ok site.ready site.okClean site.clean site.dead site.guard site.selected edge

inductive LookSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | lookShallow : LookShallowSite B pr rest k i ρ st g w → LookSite B pr rest k i ρ st g w
  | lookDeep : LookDeepSite B pr rest k i ρ st g w → LookSite B pr rest k i ρ st g w

theorem look_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .look (LookSite B pr)) : B.Keeps pr .look := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | lookShallow site => exact lookShallow_induction ih ent scope h site
  | lookDeep site => exact lookDeep_induction ih ent scope h site

end Ku.Event.Revised
