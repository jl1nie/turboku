import Ku.EventLiveWrite
import Ku.EventLiveControl
import Ku.EventSize
import Ku.EventLengthFrame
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

theorem size_ready {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat} {t : Ty} {m : Bool}
    (h : At c g ρ st f) (full : (f.vs.getD x {}).has = .full)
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

/-- Actual size write, including the numerical transfer. No new Cov, Typ,
Tab or marks assumption: the root length frame supplies those. -/
theorem size_write {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact}
    {x a p : Nat} {b : Obj} {way : List Sel} {wr : Bool} {i k born : Nat}
    {n : NumE} {z : Int} {ν : Num.Key → Int} {t : Ty} {m : Bool}
    (h : At c g ρ st f) (ha : ρ.lookup x = some a)
    (hb : st.objs[a]? = some b) (hl : b.live = true)
    (hv : b.val = .ref p way wr (some (i,k)) born false)
    (ty : c.f.types.getD x .void = .slice t m)
    (hf : Fits g.S false g.T b.val (g.T a).ty)
    (arena : NoArenaAt st a) (unique : ∀ y, ρ.lookup y = some a → y = x)
    (hν : numOf ρ st ν) (holds : Num.Holds f.nums ν) (hn : Num.Ev ν n z)
    (fine : Num.fine n = true) (range : z ≤ 65535) (bound : 0 ≤ z ∧ z ≤ k) :
    Safe (st.write {o := a} (.ref p way wr (some (i,z.toNat)) born false)) fun s =>
      At c g ρ s {f with nums := Num.give (fullOf c.f.types) f.nums (.len x) n} := by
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
  exact ⟨frame.cov h.cov ⟨frame.marks h.cov,_,nums,hholds⟩,
    frame.typ h.typ (root_len_fit h.typ hw fit),frame.tab h.tab⟩

#print axioms size_judge
#print axioms size_tail
#print axioms size_ready
#print axioms slice_fit_short
#print axioms size_numOf
#print axioms size_write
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

theorem event_size {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {M : Form} {g : Call}
    {w : W} {n : NumE}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .size x n) (hj : ((M.cx k).f.evs.getD i default).what = .size x n)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : At (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (rules : SizeRules (M.cx k) g ρ st (reset w i) x n)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (sizeW (M.cx k) (reset w i) x n)).2)
    (clean : ∀ s, CleanRule M.S (M.cx k) k rest g ρ s (sizeW (M.cx k) (reset w i) x n) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : GuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : SelectedRule (M.cx k) i w ρ e)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [size_machine hf he hw]
  have num := (tri_num h.tab h.typ live.settled rules.numTy).spec (reset w i) h.cov rules.numOk
  rcases num.2 with stop | ⟨z,s,hs,hz,hev⟩
  · simp [stop,bind,Got.bind,Safe]
  · simp only [hz,bind,Got.bind]
    have sa : At (M.cx k) g ρ s (sizeMid (M.cx k) (reset w i) n).f :=
      ⟨hs.cov num.1,hs.typ h.typ,hs.tab h.tab⟩
    have full := usable_full rules.usableOk
    obtain ⟨t,m,ty⟩ := rules.ty
    obtain ⟨a,b,o,way,wr,j,len,born,ha,hb,hl,hv,hfit⟩ := size_ready sa full ty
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
      have hwrite := size_write sa ha hb hl hv ty hfit harena unique hn hholds ev rules.fine (by omega) bound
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
      exact done_live_dead (w := w) (i := i) (Grown.refl _) (hfact.symm ▸ hat) live' okClean (clean s')
        (congrArg W.f (size_after hj gone).symm) dead guard selected edge
        (by intro p hp; rw [hw] at hp; cases hp)
    · rw [ite_eq_right bound]
      simp [(eval_small hz).trans live.real,Safe]

#print axioms usable_fact
#print axioms usable_full
#print axioms size_after
#print axioms event_size
end Ku.Event.Revised
