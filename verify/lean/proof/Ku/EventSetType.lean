import Ku.EventGrowAt
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A variable write is neither a global write nor a node write.
The existing E Apart witness rules out hot aliases; I must also exclude
cold/non-node out witnesses from the destination or account for them. -/
def VarOutDisjoint (c : Cx) (g : Call) (o : Nat) : Prop :=
  ∀ x d k, g.outs x d k → k.o = o → toNode c.D 20 (c.f.types.getD x .void) = false → False

theorem var_root_typ {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o x : Nat} {v : Val} {t : Ty}
    (h : Typ c g ρ st) (wr : Wr c g ρ st {o := o} v st' {loc := .var x} t)
    (local_ : g.globs ≤ o) (disjoint : VarOutDisjoint c g o) : Typ c g ρ st' := by
  have ty : (g.T o).ty = t := by simpa [tyAt] using wr.ty
  have typed : Typed g.S g.T st' := root_write_typed h.typed wr.mem (ty.symm ▸ wr.new) wr.ok
  refine {h with typed := typed,full := ?_,first := ?_,outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨e,_,_⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · change n = o at e; omega
  · obtain ⟨b,hb,hl⟩ := h.first
    obtain ⟨b',hb',_,_⟩ := (write_objs wr.ok).2 0 b hb
    exact ⟨b',hb',(wr.lasts 0 b b' hb hb').trans hl⟩
  · intro x d u hu ht r hr hn
    have old : Lies' g ρ st (.out x d) u := by
      rcases hu with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
      · obtain ⟨b0,hb0,_,hbl,h⟩ := wr.back hb
        rcases h with ⟨_,eq⟩ | ⟨e,_,_⟩
        · exact .inl ⟨k,b0,hk,hb0,hbl ▸ hl,eq ▸ hv⟩
        · exact (disjoint x d k hk e ht).elim
      · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
        obtain ⟨b0,hb0,_,hbl,h⟩ := wr.back hb
        rcases h with ⟨_,eq⟩ | ⟨e0,_,_⟩
        · exact .inr ⟨x',d',n,e,hf,⟨j,b0,hi,hb0,hbl ▸ hl,hv.trans eq⟩⟩
        · obtain ⟨rfl,hj⟩ := hi
          change j = o at e0; omega
    exact h.outs x d u old ht r hr (wr.ofNode.mp hn)

theorem var_root_tab {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o x : Nat} {v : Val} {t : Ty}
    (wr : Wr c g ρ st {o := o} v st' {loc := .var x} t)
    (h : Tab c g ρ st) (local_ : g.globs ≤ o) (notNode : (g.T o).node = false) :
    Tab c g ρ st' := by
  refine {h with globs := ?_,nodes := ?_}
  · intro n u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨e,_,_⟩
    · rw [eq] at hr
      exact h.globs n b0.val ⟨k,b0,hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨rfl,hn⟩ := hi
      change k = o at e; omega
  · intro u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,har,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨rfl,_,he⟩
    · rw [eq] at hr
      exact h.nodes b0.val ⟨k,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨bb,hbb,hna⟩ := wr.is.mp hi
      rw [hb0] at hbb; cases hbb
      have hn := (wr.mem.node _ _ hb0).mpr (by simpa using hna)
      rw [notNode] at hn; cases hn

theorem mem_le_same_size {S : World} {T U : Objs} {st : St}
    (h : Mem S T st) (le : Objs.le T U) (size : T.n = U.n) : Mem S U st := by
  refine ⟨h.size.trans size,by rw [← size]; exact h.first,?_,?_,?_,?_⟩
  · rw [le.2 0 h.first]; exact h.plain
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact fits_le le (h.fits o b hb)
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact h.node o b hb
  · intro o b hb
    have ho := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.size] at ho
    rw [le.2 o ho]; exact h.text o b hb

theorem fine_le_same_size {S : World} {T U : Objs} {k : Nat} {ρ : Env} {st : St}
    (h : Fine S T k ρ st) (le : Objs.le T U) (size : T.n = U.n) : Fine S U k ρ st :=
  ⟨mem_le_same_size h.mem le size,h.env.le le,h.glob.le le,h.ask.le le⟩

/-- C set_keeps chooses a grown table. Since unused entries have no
meaning, choose its canonical representative T.push for a fresh name. -/
theorem fresh_set_fine_push {g : Call} {k x : Nat} {ρ : Env} {st : St} {v : Val}
    (h : Fine g.S g.T k ρ st) (fit : Fits g.S false g.T v (g.S.ty k x))
    (fresh : ρ.lookup x = none) :
    Fine g.S (g.T.push ⟨g.S.ty k x,false,false⟩) k (newEnv ρ st x) (newSt st v) := by
  have he : Base.set st ρ x v = .ok (newSt st v,newEnv ρ st x) := by simp [Base.set,fresh,new]
  obtain ⟨U,le,keep⟩ := set_keeps h (fits_relax fit) he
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

theorem fresh_set_pending_at {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : At c g ρ st w.f) (fine : Fine g.S g.T k ρ st)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (fresh : ρ.lookup x = none) (hx : x < w.f.vs.size) (bound : NewBoundary g ρ st)
    (asked : ∀ p a, st.asked = some (p,a) → a.o < g.T.n)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (asideOld : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩} ρ st w.f)
    (asideSet : Aside {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
      (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (mask x (gets x G c w).2.f)) :
    let g' := {g with T := g.T.push ⟨g.S.ty k x,false,false⟩}
    Grown g g' ∧ Fine g'.S g'.T k (newEnv ρ st x) (newSt st (.ref o [] true none born true)) ∧
      PendingAt c g' (newEnv ρ st x) (newSt st (.ref o [] true none born true)) (gets x G c w).2.f x := by
  let U := g.T.push ⟨g.S.ty k x,false,false⟩
  have le : Objs.le g.T U := Objs.le_push
  have old := grown_at le fine.mem h bound asked (push_kinds h.typ _ (by simp)) asideOld
  have bound' : NewBoundary {g with T := U} ρ st := ⟨bound.vars,bound.outs,bound.globs⟩
  have cov := set_fresh_pending_cov old.cov fresh hx bound' rfl ok asideSet
  have kind : U st.objs.length = ⟨g.S.ty k x,false,false⟩ := by rw [fine.mem.size]; simp [U,Objs.push]
  have slot : NewSlot c {g with T := U} st x (.ref o [] true none born true) := by
    refine ⟨?_,?_,?_,?_⟩
    · change (U st.objs.length).ty = handTy c x; rw [kind,world]
    · change (U st.objs.length).node = false; rw [kind]
    · change (U st.objs.length).text = false; rw [kind]
    · intro _
      change Fits g.S false U _ (U st.objs.length).ty
      rw [kind]; exact fits_le le fit
  have typ := new_typ old.typ bound' slot
  have tab := new_tab (x := x) (v := .ref o [] true none born true) old.tab bound'
  have handle : (newSt st (.ref o [] true none born true)).var (newEnv ρ st x) x =
      .ok (.ref o [] true none born true) := by
    simp [St.var,Env.obj,St.read,St.obj,bind,Got.bind,Val.get]
  obtain ⟨b,hb,hl,hv,ha⟩ := pending
  have hp : Pending (newEnv ρ st x) (newSt st (.ref o [] true none born true)) x :=
    ⟨⟨o,b,born,handle,new_obj_forward hb,hl,hv,ha⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) hx
  exact ⟨⟨U,rfl,le⟩,fresh_set_fine_push fine fit fresh,⟨⟨cov,typ,tab⟩,hp,full⟩⟩

theorem existing_set_pending_at {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {x o born : Nat} {G : Judge.Got}
    (h : At c g ρ st w.f) (fine : Fine g.S g.T k ρ st)
    (fit : Fits g.S false g.T (.ref o [] true none born true) (g.S.ty k x))
    (world : g.S.ty k x = handTy c x)
    (dest : SetDestination c g ρ st x)
    (local_ : ∀ o, ρ.lookup x = some o → g.globs ≤ o)
    (disjoint : ∀ o, ρ.lookup x = some o → VarOutDisjoint c g o)
    (pending : ∃ b, st.objs[o]? = some b ∧ b.live = true ∧ b.val = .none ∧ b.arena.isSome = true)
    (ok : Ok c (gets x G c w).2)
    (aside : ∀ s, Base.set st ρ x (.ref o [] true none born true) = .ok (s,ρ) →
      Aside g ρ s (mask x (gets x G c w).2.f)) :
    Safe (Base.set st ρ x (.ref o [] true none born true)) fun (s,r) =>
      r = ρ ∧ s.var r x = .ok (.ref o [] true none born true) ∧ Fine g.S g.T k r s ∧ PendingAt c g r s (gets x G c w).2.f x := by
  obtain ⟨d,b,hl,hb,hbl⟩ := dest.place
  let v := Val.ref o [] true none born true
  have hr : st.var ρ x = .ok b.val := by
    simp [St.var,Env.obj,hl,St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  have hr0 : st.read {o := d} = .ok b.val := by
    simp [St.read,St.obj,hb,hbl,bind,Got.bind,Val.get]
  let s0 := st.loses b.val
  have same : Same st s0 := same_loses
  have hr' : s0.read {o := d} = .ok b.val := by rw [same.read]; exact hr0
  obtain ⟨s,hs⟩ := read_write_exists hr' v
  have hn : NoArenaAt s0 d := by
    intro i b' hb'
    rw [same.objs] at hb'
    exact dest.arena d hl i b' hb'
  have wr : Wr c g ρ s0 {o := d} v s {loc := .var x} (handTy c x) :=
    ⟨same.mem dest.mem,hs,whole_write_lasts hs hn,
     by simpa [tyAt,handTy] using (dest.typ.vars x d hl).1,
     world ▸ fit,variable_way hl,same.tab dest.tab,dest.apart,
     by intro hn; rw [(dest.typ.vars x d hl).2] at hn; cases hn⟩
  have hset : Base.set st ρ x v = .ok (s,ρ) := by
    simp [Base.set,hl,hr,bind,Got.bind,show (st.loses b.val).write {o := d} v = .ok s from hs]
  change Safe (Base.set st ρ x v) _
  rw [hset]
  have hwread := write_root_read hs wr.lasts ⟨b,by rw [same.objs]; exact hb,hbl⟩
  have hvar : s.var ρ x = .ok v := by simp [St.var,Env.obj,hl,bind,Got.bind,hwread]
  obtain ⟨mid,got,hmid⟩ := (tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok |>.mid
  have cov := existing_gets_cov_mask dest.typ.D (same.cov h.cov) hl rfl wr
    (mask_got1 got) (mask_val_bad rfl (show codesOf v = [] from rfl)) hmid (aside s hset)
  have typ := var_root_typ (same.typ h.typ) wr (local_ d hl) (disjoint d hl)
  have tab := var_root_tab wr (same.tab h.tab) (local_ d hl) (h.typ.vars x d hl).2
  obtain ⟨b0,hb0,hl0,hv0,ha0⟩ := pending
  have hb0' : s0.objs[o]? = some b0 := by rwa [same.objs]
  have ne : o ≠ d := by
    intro e
    have node := (fine.mem.node o b0 hb0).mpr ha0
    rw [e,(h.typ.vars x d hl).2] at node; cases node
  obtain ⟨b1,hb1,har,hv1⟩ := (write_objs wr.ok).2 o b0 hb0'
  have live := wr.lasts o b0 b1 hb0' hb1
  have eq : b1.val = b0.val := hv1.resolve_right (fun h => ne h.1) |>.2
  have hp : Pending ρ s x := ⟨⟨o,b1,born,hvar,hb1,live.trans hl0,eq.trans hv0,by rwa [har]⟩⟩
  have full := gets_shape_full ((tri_get_shape (c := c) (x := x) (G := G) (f := w.f)).spec w rfl ok) (h.cov.size x d hl)
  obtain ⟨U,le,keep⟩ := set_keeps fine (fits_relax fit) hset
  have size : U.n = g.T.n := by
    rw [← keep.mem.size, (write_objs wr.ok).1,same.objs,fine.mem.size]
  have ul : Objs.le U g.T := ⟨Nat.le_of_eq size,fun o ho => (le.2 o (by rwa [← size])).symm⟩
  exact ⟨rfl,hvar,fine_le_same_size keep ul size,⟨⟨cov,typ,tab⟩,hp,full⟩⟩

#print axioms var_root_typ
#print axioms var_root_tab
#print axioms fresh_set_fine_push
#print axioms fresh_set_pending_at
#print axioms existing_set_pending_at
end Ku.Event.Revised
