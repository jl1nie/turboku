import Ku.EventMoreControl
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

theorem change_event_more_live {pr : Prog} {rest : Rest} {fuel k i room : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place} {n : NumE} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .change p n) (hj : ((M.cx k).f.evs.getD i default).what = .change p n)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : ReadType (M.cx k) g ρ p (.list room t) false)
    (numTy : NumTy (M.cx k) g ρ n)
    (okFind : Ok (M.cx k) (changeFind (M.cx k) (reset w i) p).2)
    (okNum : Ok (M.cx k) (changeNum (M.cx k) (reset w i) p n))
    (okWrites : Ok (M.cx k) (changeW (M.cx k) (reset w i) p n))
    (shapeSub : ∀ k, n = .bin 1 (.len p) (.lit k) → MorePlace p)
    (arena : ∀ z s a s', n.eval st ρ = .ok (z,s) → s.place ρ p = .ok (a,s') →
      a.way = [] → NoArenaAt s' a.o)
    (aside : ∀ z s a s' l old s'', n.eval st ρ = .ok (z,s) →
      s.place ρ p = .ok (a,s') → s'.read a = .ok (.list l old) →
      let z' := changeZ n z l.length
      s'.write a (.list l z'.toNat) = .ok s'' →
      Aside g ρ s'' (changeW (M.cx k) (reset w i) p n).f)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (changeW (M.cx k) (reset w i) p n)).2)
    (clean : ∀ s, MoreCleanRule M.S (M.cx k) k rest g ρ s (changeW (M.cx k) (reset w i) p n) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : MoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [change_machine_exact hf he hw]
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,_⟩ := (tri_there h.toAt.tab h.toAt.typ hr hp hi).spec (reset w i) h.toAt.cov okFind
  obtain ⟨hnum,out⟩ := (tri_num h.toAt.tab h.toAt.typ live.settled numTy).spec
    (changeFind (M.cx k) (reset w i) p).2 hc okNum
  rcases out with stop | ⟨z,s,hs,hz,hev⟩
  · simp [stop,bind,Got.bind,Safe]
  · simp only [hz,bind,Got.bind]
    have hfnd := ((tri_there (hs.tab h.toAt.tab) (hs.typ h.toAt.typ) hr hp hi).spec
      (reset w i) (hs.cov h.toAt.cov) okFind).2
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
              · exact numeric_count_fit oldfit (by omega) (by rwa [h.toAt.typ.D])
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
            have hat : At (M.cx k) g ρ s'' (changeW (M.cx k) (reset w i) p n).f :=
              ⟨frame.acts_cov (change_acts okWrites) (hss.cov (hs.cov hnum))
                  (aside z s a s' l old s'' hz hplace hv hw'),
                frame.typ (hss.typ (hs.typ h.toAt.typ)) (count_write_fit (hss.typ (hs.typ h.toAt.typ)) hv hw' aty newfit),
                frame.tab (hss.tab (hs.tab h.toAt.tab))⟩
            have hlive := ((live.same hs).same hss).count_write hw' aty newfit harena
            simp only [hw',Got.bind]
            have nonempty : (changeFind (M.cx k) (reset w i) p).1.at_ ≠ [] := by
              obtain ⟨q,hq,_⟩ := found.loan
              intro eq
              change q ∈ (changeFind (M.cx k) (reset w i) p).1.at_ at hq
              rw [eq] at hq
              cases hq
            have hatMore := AtMore.no_more hat (change_writes_none nonempty okWrites)
            exact done_more_live_dead (w := w) (i := i) (Grown.refl _) hatMore hlive okClean (clean s'')
              (congrArg W.f (change_after hj gone).symm) dead guard selected edge
              (by intro p hp; rw [hw] at hp; cases hp)
          · rw [ite_eq_right bd]
            trivial
        | _ => simp_all [Ty.int]
      · contradiction


#print axioms change_machine_exact
#print axioms change_event_more_live
end Ku.Event.Revised
