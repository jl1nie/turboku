import Ku.EventMoreStore
import Ku.EventPutElemJudge
import Ku.FPut

/-! # Not used yet by `f_scoped_right`: what G, H and I need to give it what it asks for -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Put's resolved address is the first empty slot of the ordinary list
location. The caller supplies the non-bare type/shape fact for the
prefix, not an assumed write or new invariant. -/
theorem put_last_address {st s : St} {ρ : Env} {p : Place} {b : Base.At}
    (stable : MorePlace p)
    (nonbare : ∀ a t, st.place ρ p = .ok (a,t) → a.s = none)
    (h : st.place ρ {p with way := p.way ++ [.elem .last]} true = .ok (b,s)) :
    ∃ a t l k, st.place ρ p = .ok (a,t) ∧ t.read a = .ok (.list l k) ∧
      k < l.length ∧ b = {a with way := a.way ++ [.idx k],s := none} ∧ s = t := by
  rw [place_last_append stable] at h
  obtain ⟨⟨a,t⟩,hp,hl⟩ := Got.bind_ok h
  obtain ⟨l,k,hr,hb,he,hs⟩ := last_slot (nonbare a t hp) hl
  exact ⟨a,t,l,k,hp,hr,hb,he,hs⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem list_slot_write_fit {c : Cx} {g : Call} {ρ : Env} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {x : Val} {t : Ty}
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (write : st.write {a with way := a.way ++ [.idx k], s := none} x = .ok s)
    (typ : Typ c g ρ s)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) :
    s.read a = .ok (.list (l.set k x) k) ∧ (l.set k x)[k]? = some x ∧ Fits g.S false g.T x t := by
  obtain ⟨hr,hk⟩ := list_slot_write read bound write
  obtain ⟨obj,hobj,hl,hget⟩ := read_get hr
  have notRootNone : obj.val ≠ .none := by
    intro e
    rw [e] at hget
    cases aa : a.way with
    | nil => simp [aa,Val.get] at hget
    | cons y ys => cases y <;> simp [aa,Val.get,Val.sel,Got.bind] at hget
  have hf := get_fits ((typ.typed.fits _ _ hobj).resolve_left notRootNone) ty hget (by intro e; cases e)
  cases hf with
  | list h1 h2 h3 => exact ⟨hr,hk,h3 _ _ (.inl notNone) hk⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The common lowering of l.push(x) through a temporary reference:
a single dereference from a variable or global, with no other selector.
The written slot is in a different object from the reference root,
therefore evaluating the list place after the write gives the same
address. -/
theorem place_one_deref_after {ρ : Env} {st s : St} {p : Place} {a : Base.At} {x : Val}
    {l : List Val} {k : Nat}
    (way : p.way = [.to]) (hp : st.place ρ p = .ok (a,st))
    (hr : st.read a = .ok (.list l k))
    (write : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    s.place ρ p = .ok (a,s) := by
  obtain ⟨o,root,h0⟩ := place_ok hp
  rw [way] at h0
  simp only [St.at_,bind] at h0
  obtain ⟨v,hv,h0⟩ := Got.bind_ok h0
  cases v <;> try (simp at h0; done)
  rename_i z w wr sl born nd
  have other : o ≠ a.o := root_ref_not_list hv hr
  have he := nested_write_other_root write (by simp) (show o ≠ a.o from other)
  have hv' : s.read {o := o} = .ok (.ref z w wr sl born nd) := he.trans hv
  rcases root with ho | ⟨r,ho,hx⟩
  · simp only [St.place,ho,way,bind,Got.bind,St.at_,hv']
    have eq := (Prod.mk.inj (Got.ok.inj h0)).1
    simp [eq]
  · simp only [St.place,ho,way,Env.obj,hx,bind,Got.bind,St.at_,hv']
    have eq := (Prod.mk.inj (Got.ok.inj h0)).1
    simp [eq]

/-- Establish More for the result of the actual last-slot write,
given the place-replay lemma. Root and one-dereference places discharge
replay above; longer paths still require the frame argument. -/
theorem more_of_list_slot_write {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : Typ c g ρ s) (live : Live S g k ρ s d)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p)
    (stable : MorePlace p) (idx : ∀ i, .elem i ∈ p.way → okIdx c i)
    (replay : s.place ρ p = .ok (a,s)) : More g ρ s f := by
  obtain ⟨hr,hx,hfit⟩ := list_slot_write_fit read bound write typ ty notNone
  intro q eq
  rw [hm] at eq; cases eq
  refine ⟨stable,fun s' hs => ⟨a,l.set n x,n,room,t,x,?_,?_,ty,?_,hx,notNone,hfit⟩⟩
  · exact (place_stable_replay (stable_steps_of_live live typ stable.no_random idx) hs replay).1
  · simpa only [St.read,St.obj,hs] using hr
  · simpa using bound

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- For a root list or a temporary reference to a list, actual put
constructs More with no assumption about post-write address replay. -/
theorem more_of_simple_put {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env}
    {st s : St} {a : Base.At} {p : Place} {f : Fact} {d : List Nat}
    {l : List Val} {n room : Nat} {t : Ty} {x : Val}
    (place : st.place ρ p = .ok (a,st)) (simple : p.way = [] ∨ p.way = [.to])
    (read : st.read a = .ok (.list l n)) (bound : n < l.length)
    (write : st.write {a with way := a.way ++ [.idx n],s := none} x = .ok s)
    (typ : Typ c g ρ s) (live : Live S g k ρ s d)
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (notNone : x ≠ .none) (hm : f.more = some p) : More g ρ s f := by
  have stable : MorePlace p := by
    rcases simple with h | h
    · left; simp [PartSteps,h]
    · exact .inr ⟨[],h,by simp [PartSteps]⟩
  have idx : ∀ i, .elem i ∈ p.way → okIdx c i := by
    rcases simple with h | h <;> intro i hi <;> simp [h] at hi
  refine more_of_list_slot_write read bound write typ live ty notNone hm stable idx ?_
  rcases simple with h | h
  · exact place_root_after h place
  · exact place_one_deref_after h place read write

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem lastFound_locs (c : Cx) (r : Found) :
    (lastFound c r).at_.map (·.loc) = r.at_.map (·.loc) := by
  simp [lastFound,Found.on,List.map_map,Function.comp_def]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- For names=false, only the root is relevant to stepOn. -/
theorem stepOn_root_false {p q : Place} {k : Nat} {r : Found} {s : Step}
    (root : p.root = q.root) : stepOn p false k r s = stepOn q false k r s := by
  cases s with
  | part n => rfl
  | elem i => cases i <;> rfl
  | to => exact stepOn_root root (.inr rfl)
  | in_ j n raw => simp [stepOn]

theorem stepsOn_elem_prefix {c : Cx} {p q : Place} {w : List Step} {k : Nat}
    {r : Found} {i : Idx} (root : p.root = q.root) (notNear : i ≠ .near) :
    stepsOn p false k r (w ++ [.elem i]) c =
      (do let rr ← stepsOn q false k r w
          idx i
          pure (lastFound c rr)) c := by
  induction w generalizing k r with
  | nil =>
    cases i
    all_goals try contradiction
    all_goals funext st
    all_goals simp only [List.nil_append,stepsOn,stepOn,lastFound,bind,ReaderT.bind,StateT.bind,
      read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
    all_goals rfl
  | cons s w ih =>
    simp only [List.cons_append,stepsOn,bind,ReaderT.bind,StateT.bind]
    rw [stepOn_root_false root]
    funext st
    simp only [StateT.bind,bind]
    generalize he : stepOn q false k r s c st = z
    cases z with
    | mk r' st' =>
      try dsimp only
      exact congrFun (ih (k := k+1) (r := r')) st'

theorem idx_ready_noop {c : Cx} {w : W} {i : Idx} (h : IdxReady w.f i) :
    idx i c w = ((),w) := by
  cases i with
  | any => rfl
  | last => rfl
  | near => rfl
  | lit n s => have hs : s = false := h; subst s; rfl
  | var x s =>
    obtain ⟨rfl,hfull⟩ := h
    unfold idx
    change ((usable x >>= fun _ => pure ()) c w) = _
    rw [show ((usable x >>= fun _ => pure ()) c w) = ((),(usable x c w).2) from rfl,usable_noop hfull]

/-- No complaint about the index: its check was not left out, and its variable has a value. So no one has to show this. -/
theorem tri_idx_ready {c : Cx} {i : Idx} {f : Fact} : Tri c (fun w => w.f = f) (idx i) fun _ w => w.f = f ∧ IdxReady f i := by
  unfold idx
  cases i with
  | var x s => exact tri_bind tri_usable fun _ => tri_ite (fun _ => tri_err) fun hs => tri_pure fun w hw => ⟨hw.1, by simpa using hs, hw.1 ▸ hw.2⟩
  | lit n s => cases s with
    | true => exact tri_err
    | false => exact tri_pure fun w hw => ⟨hw, rfl⟩
  | _ => exact tri_pure fun w hw => ⟨hw, trivial⟩

theorem begun_elem_noop {c : Cx} {w : W} {p : Place} {i : Idx}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    begun (elemPlace p i) c w = ((),w) ∧ begun p c w = ((),w) := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => exact ⟨rfl,rfl⟩
    | var x =>
      cases way with
      | nil => exact ⟨usable_noop (full x rfl),rfl⟩
      | cons q l => exact ⟨usable_noop (full x rfl),usable_noop (full x rfl)⟩

theorem find_elem_eq {c : Cx} {w : W} {p : Place} {i : Idx}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (ready : IdxReady w.f i) (notNear : i ≠ .near)
    (okPrefix : Ok c (find p false c w).2) :
    find (elemPlace p i) false c w =
      (lastFound c (find p false c w).1,(find p false c w).2) := by
  have hb := begun_elem_noop (c := c) (w := w) (p := p) (i := i) full
  unfold find at okPrefix ⊢
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read,hb.1,hb.2] at okPrefix ⊢
  have eq := stepsOn_elem_prefix (c := c) (p := elemPlace p i) (q := p)
    (w := p.way) (k := 0) (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]})
    (i := i) rfl notNear
  simp only [elemPlace] at eq
  simp only [elemPlace]
  rw [eq]
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  generalize he : stepsOn p false 0 {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]} p.way c w = z at okPrefix ⊢
  cases z with
  | mk r s' =>
    have hOk : Ok c s' := (forM_touch (c := c) (l := r.at_) (f := w.f)).mono s' okPrefix
    have hFact := (steps_f (c := c) (f := w.f) (p := p) (names := false) (k := 0)
      (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]}) (l := p.way)).spec w rfl (he.symm ▸ hOk)
    rw [he] at hFact
    have hidx : idx i c s' = ((),s') := idx_ready_noop (hFact.symm ▸ ready)
    dsimp only
    rw [hidx]
    simp only [touch_lastFound]
    generalize ht : (r.at_.forM fun a => touch a.loc) c s' = z
    cases z
    rfl

/-- No complaint up to an element: none up to what it is one of, and its index is ready. -/
theorem find_elem_ok {c : Cx} {w : W} {p : Place} {i : Idx}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) (notNear : i ≠ .near)
    (ok : Ok c (find (elemPlace p i) false c w).2) : Ok c (find p false c w).2 ∧ IdxReady w.f i := by
  have hb := begun_elem_noop (c := c) (w := w) (p := p) (i := i) full
  unfold find at ok ⊢
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read,hb.1,hb.2] at ok ⊢
  have eq := stepsOn_elem_prefix (c := c) (p := elemPlace p i) (q := p)
    (w := p.way) (k := 0) (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]})
    (i := i) rfl notNear
  simp only [elemPlace] at eq
  simp only [elemPlace] at ok
  rw [eq] at ok
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at ok
  generalize he : stepsOn p false 0 {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]} p.way c w = z at ok ⊢
  cases z with
  | mk r s' =>
    dsimp only at ok ⊢
    have ok2 : Ok c (idx i c s').2 := (forM_touch (c := c) (l := (lastFound c r).at_) (f := s'.f)).mono _ ok
    have ready := ((tri_idx_ready (c := c) (i := i) (f := s'.f)).spec s' rfl ok2).2
    have hOk : Ok c s' := (tri_idx_ready (c := c) (i := i) (f := s'.f)).mono s' ok2
    have hFact := (steps_f (c := c) (f := w.f) (p := p) (names := false) (k := 0)
      (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]}) (l := p.way)).spec w rfl (he.symm ▸ hOk)
    rw [he] at hFact
    rw [idx_ready_noop ready] at ok
    simp only [touch_lastFound] at ok
    exact ⟨ok, hFact ▸ ready⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem last_found_elem_way {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {r : Found} {t u : Ty} {bare : Bool} {i : Idx} {k : Nat}
    (h : Found' g ρ st a r t bare)
    (hs : stepTy g.S.D (t,bare) (.elem i) = some (u,false))
    (D : g.S.D = c.D) :
    (lastFound c r).ty = u ∧ ∃ q ∈ (lastFound c r).at_, Way g ρ q false a.o (a.way ++ [.idx k]) := by
  obtain ⟨q,hq,way⟩ := h.loan
  have one : ∀ {v : Ty} {step : Ku.Judge.S}, tyAt g.S.D (g.T a.o).ty a.way = some v →
      OneStep g.S.D bare v step (.idx k) → tySel g.S.D v (.idx k) = some u →
      step = (Ty.elem_ c.D r.bare r.ty).1 → ∃ q ∈ (lastFound c r).at_, Way g ρ q false a.o (a.way ++ [.idx k]) := by
    intro v step ht hstep hu he
    refine ⟨{q with way := Ku.Judge.S.join q.way [step]},?_,way_step way ht hstep hu⟩
    simp only [lastFound,Found.on,he]
    exact List.mem_map_of_mem hq
  cases bare with
  | true =>
    have hu : u = t := by cases i <;> simp_all [stepTy]
    subst u
    obtain ⟨v, n, hv, hv'⟩ := here_bare h.here
    refine ⟨by simp [lastFound,Found.on,h.bare_,h.ty,Ty.elem_],?_⟩
    refine one hv ⟨rfl,⟨k,rfl⟩,n,t,hv'⟩ (by rcases hv' with rfl | rfl <;> rfl) ?_
    simp [h.bare_,Ty.elem_]
  | false =>
    have hu : ∃ n, t = .arr n u ∨ t = .list n u := by cases t <;> cases i <;> simp_all [stepTy]
    obtain ⟨n,rfl | rfl⟩ := hu
    · refine ⟨by simp [lastFound,Found.on,h.bare_,h.ty,Ty.elem_],?_⟩
      exact one (step := .elem) (here_ty h.here) (by simp [OneStep,Stp]) rfl (by simp [h.bare_,h.ty,Ty.elem_])
    · refine ⟨by simp [lastFound,Found.on,h.bare_,h.ty,Ty.elem_],?_⟩
      exact one (step := cellOf g.S.D u) (here_ty h.here) (by simp [OneStep,Stp,cellOf]) rfl (by simp [h.bare_,h.ty,Ty.elem_,← D,cellOf])

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

/-- G/H: pre-write cleanup carries the actual hand value. This contract
concerns only the .vars continuation, not the enclosing put or its edge. -/
def PutCarryClean (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call) (ρ : Env)
    (st : St) (w : W) (gone : List (Nat × Bool)) (v : Val) (t : Ty) (G : Judge.Got) (d : List Nat) : Prop :=
  At c g ρ st w.f → Live S g k ρ st d → Said g ρ st v t G.v →
  Fits g.S false g.T v t → G.v.has = .full →
  Ok c (putCleanJ gone G c w).2 →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ At c g' ρ s (putCleanJ gone G c w).2.f ∧
      Live S g' k ρ s d ∧ Said g' ρ s v t G.v ∧ Fits g'.S false g'.T v t

end Ku.Event.Revised
