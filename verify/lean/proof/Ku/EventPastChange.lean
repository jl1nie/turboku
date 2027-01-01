import Ku.EventPastLook
import Ku.EventChangeMoreLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000
variable {st st' : St}

theorem LenFrame.typ_core (h : LenFrame st st') (ht : TypCore c g ρ st)
    (fit : ∀ o b', st'.objs[o]? = some b' → b'.val ≠ .none → Fits g.S false g.T b'.val (g.T o).ty) :
    TypCore c g ρ st' := by
  refine ⟨ht.mine,ht.inner,ht.hot,ht.D,?_,ht.vars,?_,?_,ht.globTy,ht.text,ht.globs,ht.entry⟩
  · refine ⟨fun o b hb => by by_cases hn : b.val = .none; exact .inl hn; exact .inr (fit o b hb hn),?_,?_⟩
    · intro o b' hb'
      obtain ⟨b,hb,_,ha,_⟩ := h.back o b' hb'
      rw [ha]; exact ht.typed.node o b hb
    · intro o b' hb' hh
      obtain ⟨b,hb,_,_,_⟩ := h.back o b' hb'
      exact ht.typed.text o b hb hh
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := ht.full n hn
    obtain ⟨b',hb',hl',_,rel⟩ := h.forward n b hb
    exact ⟨b',hb',hl'.trans hl,fun he => hv (rel.none.mp he)⟩
  · obtain ⟨b,hb,hl⟩ := ht.first
    obtain ⟨b',hb',hl',_,_⟩ := h.forward 0 b hb
    exact ⟨b',hb',hl'.trans hl⟩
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

theorem change_event_core {P : Place → Prop} {pr : Prog} {rest : Rest} {fuel k i room : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {p : Place} {n : NumE} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .change p n) (hj : ((M.cx k).f.evs.getD i default).what = .change p n)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (hT : ThereCoreFor (M.cx k) g ρ P) (hp : P p) (hn : NumPlaces P n)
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
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s (changeW (M.cx k) (reset w i) p n) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [change_machine_exact hf he hw]
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,_⟩ := (hT h.tab h.typ hr hty hi hp).spec (reset w i) h.cov okFind
  obtain ⟨hnum,out⟩ := (tri_num_core_of hT h.tab h.typ live.settled numTy hn).spec
    (changeFind (M.cx k) (reset w i) p).2 hc okNum
  rcases out with stop | ⟨z,s,hs,hz,hev⟩
  · simp [stop,bind,Got.bind,Safe]
  · simp only [hz,bind,Got.bind]
    have hfnd := ((hT (hs.tab h.tab) (h.typ.same hs) hr hty hi hp).spec
      (reset w i) (hs.cov h.cov) okFind).2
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


#print axioms LenFrame.typ_core
#print axioms count_write_fit_core
#print axioms change_event_core
end Ku.Event.Revised
