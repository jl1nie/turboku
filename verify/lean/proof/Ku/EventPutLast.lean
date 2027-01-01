import Ku.EventLiveHand
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def lastPlace (p : Place) : Place := {p with way := p.way ++ [.elem .last]}

def lastFound (c : Cx) (r : Found) : Found :=
  r.on (Ty.elem_ c.D r.bare r.ty).1 (Ty.elem_ c.D r.bare r.ty).2

/-- In the strengthened place syntax, the stepOn prefix does not use the
rest of the place: a field does not inspect it, and a dereference
inspects only the root for cares. -/
theorem stepOn_root {p q : Place} {names : Bool} {k : Nat} {r : Found} {s : Step}
    (root : p.root = q.root) (shape : (∃ n, s = .part n) ∨ s = .to) :
    stepOn p names k r s = stepOn q names k r s := by
  rcases shape with ⟨n,rfl⟩ | rfl
  · rfl
  · unfold stepOn cares
    rw [root]

theorem stepsOn_last_prefix {c : Cx} {p q : Place} {w : List Step} {k : Nat}
    {r : Found} {names : Bool}
    (root : p.root = q.root) (shape : ∀ s ∈ w, (∃ n, s = .part n) ∨ s = .to) :
    stepsOn p names k r (w ++ [.elem .last]) c =
      (do let rr ← stepsOn q names k r w
          pure (lastFound c rr)) c := by
  induction w generalizing k r with
  | nil => rfl
  | cons s w ih =>
    simp only [List.cons_append,stepsOn,bind,ReaderT.bind,StateT.bind]
    rw [stepOn_root root (shape s (List.mem_cons_self ..))]
    funext st
    simp only [StateT.bind,bind]
    generalize he : stepOn q names k r s c st = z
    cases z with
    | mk r' st' =>
      try dsimp only
      exact congrFun (ih (k := k+1) (r := r') (fun s hs => shape s (List.mem_cons_of_mem _ hs))) st'

theorem lastFound_locs (c : Cx) (r : Found) :
    (lastFound c r).at_.map (·.loc) = r.at_.map (·.loc) := by
  simp [lastFound,Found.on,List.map_map,Function.comp_def]

theorem lastFound_way {c : Cx} {g : Call} {ρ : Env} {a : Base.At} {r : Found}
    {room k : Nat} {t : Ty}
    (ty : r.ty = .list room t) (bare : r.bare = false)
    (D : g.S.D = c.D) (addrTy : tyAt g.S.D (g.T a.o).ty a.way = some (.list room t))
    (loan : ∃ q ∈ r.at_, Way g ρ q false a.o a.way) :
    ∃ q ∈ (lastFound c r).at_, Way g ρ q false a.o (a.way ++ [.idx k]) := by
  obtain ⟨q,hq,hway⟩ := loan
  let s := (Ty.elem_ c.D false (.list room t)).1
  have hs : OneStep g.S.D false (.list room t) s (.idx k) := by
    simp [s,Ty.elem_,OneStep,Stp,cellOf,D]
  have hty : tySel g.S.D (.list room t) (.idx k) = some t := rfl
  have h' := way_step hway addrTy hs hty
  refine ⟨{q with way := Ku.Judge.S.join q.way [s]},?_,h'⟩
  simp only [lastFound,Found.on,bare,ty]
  exact List.mem_map_of_mem hq

#print axioms stepOn_root
#print axioms stepsOn_last_prefix
#print axioms lastFound_locs
#print axioms lastFound_way
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem usable_noop {c : Cx} {w : W} {x : Nat}
    (full : (w.f.vs.getD x {}).has = .full) : usable x c w = ((),w) := by
  have full' : (w.f.vs[x]?.getD {}).has = .full := by simpa only [Array.getD_eq_getD_getElem?] using full
  simp [usable,vf,bind,ReaderT.bind,StateT.bind,get,getThe,MonadStateOf.get,
    liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure,full']

theorem begun_last_eq {c : Cx} {w : W} {p : Place}
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    begun (lastPlace p) c w = begun p c w := by
  cases p with
  | mk root way =>
    cases root with
    | glob o => rfl
    | var x =>
      cases way with
      | nil =>
        simp only [lastPlace,List.nil_append,begun,List.isEmpty_cons,List.isEmpty_nil,Bool.false_eq_true,ite_false,ite_true]
        exact usable_noop (full x rfl)
      | cons q w => rfl

theorem touch_lastFound (c : Cx) (r : Found) :
    (lastFound c r).at_.forM (fun a => touch a.loc) = r.at_.forM (fun a => touch a.loc) := by
  simp [lastFound,Found.on,List.forM_map]

theorem find_last_eq {c : Cx} {w : W} {p : Place} (shape : MorePlace p)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full) :
    find (lastPlace p) false c w =
      (lastFound c (find p false c w).1,(find p false c w).2) := by
  have hs : ∀ s ∈ p.way, (∃ n, s = .part n) ∨ s = .to := by
    intro s h
    rcases shape with parts | ⟨l,hl,parts⟩
    · exact .inl (parts s h)
    · rw [hl] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (parts s h)
  unfold find
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read]
  rw [begun_last_eq full]
  generalize hb : begun p c w = z
  cases z with
  | mk u s =>
    simp only [lastPlace]
    have eq := stepsOn_last_prefix (c := c) (p := lastPlace p) (q := p)
      (w := p.way) (k := 0) (r := {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]}) (names := false) rfl hs
    simp only [lastPlace] at eq
    rw [eq]
    simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    generalize he : stepsOn p false 0 {at_ := [{loc := rootLoc p.root,w := true}],ty := rootTy c p.root,via := [rootLoc p.root]} p.way c s = z
    cases z with
    | mk r s' =>
      try dsimp only
      rw [touch_lastFound]
      generalize he' : (r.at_.forM fun a => touch a.loc) c s' = zz
      cases zz
      rfl

#print axioms usable_noop
#print axioms begun_last_eq
#print axioms touch_lastFound
#print axioms find_last_eq
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- E finds the list, not the uninitialised slot. Last is then derived
from the *actual* machine count test and from Judge.stepOn .last.
Thus an uninitialised .none slot is not incorrectly required to
satisfy Found'.here. -/
theorem put_last_find {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {room : Nat} {t : Ty}
    (h : At c g ρ st w.f)
    (shape : MorePlace p) (ty : ReadType c g ρ p (.list room t) false)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (ok : Ok c (find (lastPlace p) false c w).2) :
    Safe (st.place ρ (lastPlace p) true) fun (b,s) =>
      s = st ∧ ∃ a l k, st.place ρ p = .ok (a,st) ∧
      st.read a = .ok (.list l k) ∧ k < l.length ∧
      tyAt g.S.D (g.T a.o).ty a.way = some (.list room t) ∧
      b = {a with way := a.way ++ [.idx k],s := none} ∧
      (find (lastPlace p) false c w).1.ty = t ∧
      ∃ q ∈ (find (lastPlace p) false c w).1.at_, Way g ρ q false b.o b.way := by
  have eq := find_last_eq (c := c) (w := w) shape rootFull
  have okPrefix : Ok c (find p false c w).2 := by rwa [eq] at ok
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,hfind⟩ := (tri_find h.tab h.typ h.cov hr hp hi rootFull).spec w rfl okPrefix
  rw [show st.place ρ (lastPlace p) true = _ from place_last_append shape]
  rcases hfind with stop | ⟨a,s,hs,hplace,found⟩
  · simp [stop,Got.bind,Safe]
  · rcases found with hfound | ⟨bad,_⟩
    · have es := (more_place_replay shape rfl hplace).2
      subst s
      obtain ⟨v,hv,hn,hhere⟩ := hfound.here
      have hty := here_ty hfound.here
      cases ha : a.s <;> simp only [ha] at hhere
      all_goals try contradiction
      have fit := hhere.2
      cases fit with
      | list hl hk hfit =>
        simp only [hplace,Got.bind]
        rename_i l k
        simp only [St.at_,bind,hv,Got.bind,ha,count,Nat.zero_add]
        by_cases bound : k < l.length
        · rw [ite_eq_left bound]
          have actual : (find (lastPlace p) false c w).1 = lastFound c (find p false c w).1 := by rw [eq]
          have rty := hfound.ty
          have bare := hfound.bare_
          refine ⟨rfl,a,l,k,rfl,hv,bound,hty,rfl,?_,?_⟩
          · simp [actual,lastFound,Found.on,Ty.elem_,bare,rty]
          · rw [actual]
            exact lastFound_way rty bare h.typ.D hty hfound.loan
        · rw [ite_eq_right bound]
          trivial
      | _ => simp_all [Ty.int]
    · cases bad

#print axioms put_last_find
end Ku.Event.Revised
