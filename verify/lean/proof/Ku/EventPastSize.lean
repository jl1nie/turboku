import Ku.EventPastSizeMore
import Ku.EventNumCore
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

#print axioms root_len_fit_core
#print axioms size_ready_core
#print axioms size_write_core
#print axioms event_size_core
end Ku.Event.Revised
