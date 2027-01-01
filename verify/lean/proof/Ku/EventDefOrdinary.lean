import Ku.EventDefMeta
import Ku.EventLiveAssign
import Ku.EventLiveControl
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- I's shape information for the actual aggregate, without a claim about
its execution. Each constructor is discharged by the Make lemmas. -/
inductive MakeReady (g : Call) : Make → Ty → List Ty → List Val → Prop
  | same : MakeReady g .same t [t] [v]
  | struct {args : List Ty} : MakeReady g .tup (.struct i args) (g.S.D.fields i args) vs
  | array : MakeReady g .tup (.arr n u) (List.replicate n u) vs
  | alt {args : List Ty} : (g.S.D.variants i args)[tag]? = some ts → MakeReady g (.alt tag) (.enum i args) ts vs
  | own {args : List Ty} : g.S.params j = [.struct i args] ∧ g.S.D.isOwn (.struct i args) = true →
      MakeReady g (.own j) (.struct i args) (g.S.D.fields i args) vs
  | empty : EmptyRoomRule g.S u slot vs → MakeReady g (.empty n slot) (.list n u) ts vs
  | wrap {args : List Ty} : (g.S.D.variants i args)[tag]? = some [u] → (g.S.D.variants i args)[1-tag]? = some [] →
      MakeReady g (.wrap tag) (.enum i args) [u] [v]

theorem make_ready {g : Call} {ρ : Env} {st : St} {how : Make} {t : Ty} {vs : List Val} {ts : List Ty}
    {gs : List Judge.Got} {all : List Nat} (ready : MakeReady g how t ts vs)
    (lenT : vs.length = ts.length) (lenG : vs.length = gs.length) (carry : Carried g ρ st (linked vs ts gs)) :
    Safe (built st ρ how vs) fun v => Fits g.S false g.T v t ∧
      Said g ρ st v t (mergedGot gs all).v ∧ (mergedGot gs all).v.has = .full := by
  cases ready with
  | same =>
    cases gs with
    | nil => simp at lenG
    | cons G gs =>
      cases gs with
      | nil => exact same_built carry
      | cons => simp at lenG
  | struct => exact struct_built lenT lenG carry
  | array => exact array_built (by simpa using lenT) lenG carry
  | alt h => exact alt_built h lenT lenG carry
  | own h => exact own_built h lenT lenG carry
  | empty h => exact (empty_built lenT lenG carry h).2
  | wrap h₁ h₂ =>
    cases gs with
    | nil => simp at lenG
    | cons G gs =>
      cases gs with
      | nil => exact wrap_built h₁ h₂ carry
      | cons => simp at lenG

theorem make_ready_scalar {g : Call} {how : Make} {t : Ty} {ts : List Ty} {vs : List Val} {v : Val}
    (h : MakeReady g how t ts vs) (ns : how ≠ .same) : ScalarReady t v := by
  cases h <;> simp [ScalarReady,Ty.int] at *

/-- Ordinary, non-numeric aggregate def: exact actual part list, Make,
metadata, gets/assignment and tail. All continuation premises refer to
actual intermediate judge states, not the whole event's safety. -/
theorem event_def_aggregate_live {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {how : Make} {ps : List Part} {ts : List Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .def_ x how ps) (hj : ((M.cx k).f.evs.getD i default).what = .def_ x how ps)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (ordinary : defOrdinary how) (ns : how ≠ .same)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (noPtr : deref ((M.cx k).f.types.getD x .void) = none)
    (rules : DeadPartsRules M.S (M.cx k) k ((M.cx k).f.evs.getD i default).extra
      (defPtr (M.cx k) x) ρ (M.dead k i) ps ts (reset w i) [])
    (okParts : PartsOk (M.cx k) ((M.cx k).f.evs.getD i default).extra (defPtr (M.cx k) x) ps (reset w i))
    (prepare : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) p.2)
    (ready : ∀ g' vs s, makes st ρ ps = .ok (vs,s) → Grown g g' → MakeReady g' how (g'.S.ty k x) ts vs)
    (assign : ∀ g' v s, Grown g g' →
      let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      AssignDeadRule (M.cx k) g' k ρ s p.2 x v p.1 (M.dead k i))
    (okGets : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      Ok (M.cx k) (gets x p.1 (M.cx k) p.2).2)
    (okClean : let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      Ok (M.cx k) (cleanJ e.gone (M.cx k) tail).2)
    (clean : ∀ g' s ρ', let p := defPrepare (M.cx k) x ((M.cx k).f.evs.getD i default).extra ps (M.cx k) (reset w i)
      let tail := (defTail (M.cx k) x how ps w.f.nums (M.cx k) (gets x p.1 (M.cx k) p.2).2).2
      CleanRule M.S (M.cx k) k rest g' ρ' s tail e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', EdgeRule M rest k i w g ρ') :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  let c := M.cx k
  let extra := (c.f.evs.getD i default).extra
  let mid := defPartsJ extra (defPtr c x) ps c (reset w i)
  let p := defPrepare c x extra ps c (reset w i)
  have prep : p.2.f = mid.2.f ∧ p.1 = mergedGot mid.1 (mid.2.f.marks.map (·.var)) :=
    defPrepare_merge noPtr prepare
  rw [step_ev hf he]
  simp only [evE,hw]
  refine Safe.bind (def_parts_dead rules (l := []) rfl h live (by simp [Carried]) okParts) fun (vs,s) actual ⟨g',gr,ha,hl,lt,lg,hc⟩ => ?_
  have hc' : Carried g' ρ s (linked vs ts mid.1) := by
    change Carried g' ρ s ([] ++ linked vs ts mid.1) at hc
    simpa only [List.nil_append] using hc
  have ha' : At c g' ρ s p.2.f := by rw [prep.1]; exact ha
  have world' : g'.S.ty k x = handTy c x := by obtain ⟨U,rfl,_⟩ := gr; exact world
  have build := make_ready (all := mid.2.f.marks.map (·.var)) (ready g' vs s actual gr) lt lg hc'
  refine Safe.bind build fun v _ ⟨fit,said,full⟩ => ?_
  rw [← prep.2] at said full
  refine Safe.bind (assign_dead ha' hl fit (make_ready_scalar (ready g' vs s actual gr) ns) world' (world' ▸ said) full (assign g' v s gr) okGets) fun (s',ρ') _ ⟨g'',gr',_,ha'',hl'⟩ => ?_
  have tail := defTail_at (x := x) (ps := ps) ns (known := w.f.nums) ha''
  exact done_live_dead (w := w) (i := i) (mid := (defTail c x how ps w.f.nums c (gets x p.1 c p.2).2).2) (gr.trans gr') tail hl' okClean (clean g'' s' ρ')
    (congrArg W.f (def_ordinary_after hj ordinary gone).symm) dead (guard ρ') (selected ρ') (edge ρ')
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms make_ready
#print axioms event_def_aggregate_live
end Ku.Event.Revised
