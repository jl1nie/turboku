import Ku.EventLiveAssign
import Ku.EventLiveControl
import Ku.EventOutOff
import Ku.EventZeroFit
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


/-- begin alone removes its name from the static may-dead set, even when
rebinding an old slot left in Env. The new object is actually allocated. -/
theorem event_begin_live {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {v : Val} {ρ : Env} {st : St} {M : Form} {g : Call} {w : W}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .begin_ x v) (hj : ((M.cx k).f.evs.getD i default).what = .begin_ x v)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (init : v = beginValue g.S.D (g.S.ty k x))
    (zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true)
    (world : g.S.ty k x = handTy (M.cx k) x)
    (mine : g.mine x = true) (hx : x < w.f.vs.size)
    (outs : NoVarOuts w.f)
    (oldAside : Aside (newVarG g k x) ρ st w.f)
    (ok : Ok (M.cx k) ((beginJ x v (M.cx k)) (reset w i)).2)
    (aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) ((beginJ x v (M.cx k)) (reset w i)).2.f)
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k)) ((beginJ x v (M.cx k)) (reset w i)).2).2)
    (clean : CleanRule M.S (M.cx k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v)
      ((beginJ x v (M.cx k)) (reset w i)).2 e.gone ((M.dead k i).filter (· != x)))
    (dead : DeadEdges M k e ((M.dead k i).filter (· != x)))
    (guard : GuardRule (M.cx k) (newEnv ρ st x) e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w (newEnv ρ st x) e)
    (edge : EdgeRule M rest k i w g (newEnv ρ st x)) :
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
  have old := grown_at le live.fine.mem h live.toLiveBase.boundary (fun p a h => live.toLiveBase.asked_bound h)
    (push_kinds h.typ _ (by simp)) oldAside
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
  exact done_live_dead (w := w) (i := i) grow
    ⟨new_begin_rebind old.cov hx bound' hr hcode begun.1 (noVar_off outs) aside,
      new_typ old.typ bound' slot,new_tab old.tab bound'⟩ hl okClean clean
    (congrArg W.f (begin_after hj gone).symm) dead guard selected edge
    (by intro p hp; rw [hw] at hp; cases hp)

#print axioms new_fine_push
#print axioms event_begin_live
end Ku.Event.Revised
