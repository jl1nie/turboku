import Ku.EventAlike

/-! # A part is taken out, a name gets something, and then what is left is given up: that is as if it was given up first -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def bareAt (st : St) (i : Nat) : Option Obj := (st.objs[i]?).map bareObj

/-- What a write of all of object `o` does to object `i`. -/
def hit (o : Nat) (v : Val) (i : Nat) (b : Obj) : Obj :=
  {b with val := if i = o then v else b.val, live := if b.arena.any (· / 256 == o) then false else b.live}

theorem obj_some {st : St} {o : Nat} {b : Obj} (h : st.obj o = .ok b) : st.objs[o]? = some b ∧ b.live = true := by
  unfold St.obj at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption,by assumption⟩
    · cases h
  · cases h

theorem write_bare {st s : St} {o : Nat} {v : Val} (h : st.write {o := o} v = .ok s) :
    (∀ i, bareAt s i = (bareAt st i).map (hit o v i)) ∧ s.last = st.last ∧ s.asked = st.asked ∧ s.small = st.small ∧
      s.objs.length = st.objs.length := by
  simp only [St.write,bind] at h
  obtain ⟨b,hb,h⟩ := Got.bind_ok h
  simp only [Val.set,Got.bind,List.isEmpty_nil,ite_true] at h
  obtain ⟨hb,_⟩ := obj_some hb
  cases h
  refine ⟨fun i => ?_,rfl,rfl,rfl,by simp⟩
  unfold bareAt
  simp only [List.getElem?_map,List.getElem?_set,Option.map_map]
  by_cases e : o = i
  · subst e
    have lt := (List.getElem?_eq_some_iff.mp hb).1
    rw [ite_eq_left rfl,ite_eq_left lt,hb]
    simp only [Option.map_some,Function.comp,Option.some.injEq,bareObj,hit]
    split <;> simp_all
  · rw [ite_eq_right e]
    have e' : ¬ i = o := fun h => e h.symm
    cases st.objs[i]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some,Function.comp,Option.some.injEq,bareObj,hit,e',ite_false]
      split <;> simp_all

theorem write_bare_in {st s : St} {a : Base.At} {v : Val} (ne : a.way ≠ []) (h : st.write a v = .ok s) :
    (∃ u, ∀ i, bareAt s i = (bareAt st i).map fun b => {b with val := if i = a.o then u else b.val}) ∧
      s.last = st.last ∧ s.asked = st.asked ∧ s.small = st.small ∧ s.objs.length = st.objs.length := by
  simp only [St.write,bind] at h
  obtain ⟨b,hb,h⟩ := Got.bind_ok h
  obtain ⟨u,_,h⟩ := Got.bind_ok h
  obtain ⟨hb,_⟩ := obj_some hb
  have e : a.way.isEmpty = false := by cases hw : a.way <;> simp_all
  rw [e] at h
  cases h
  refine ⟨⟨u,fun i => ?_⟩,rfl,rfl,rfl,by simp⟩
  unfold bareAt
  simp only [Bool.false_eq_true,ite_false,List.getElem?_set]
  by_cases e : a.o = i
  · subst e
    have lt := (List.getElem?_eq_some_iff.mp hb).1
    rw [ite_eq_left rfl,ite_eq_left lt,hb]
    simp [bareObj]
  · rw [ite_eq_right e]
    have e' : ¬ i = a.o := fun h => e h.symm
    cases st.objs[i]? with
    | none => rfl
    | some c => simp [bareObj,e']

theorem bare_live {st : St} {o : Nat} {b : Obj} (h : bareAt st o = some b) (hl : b.live = true) :
    ∃ c, st.objs[o]? = some c ∧ c.live = true ∧ c.val = b.val := by
  unfold bareAt at h
  obtain ⟨c,hc,e⟩ := Option.map_eq_some_iff.mp h
  subst e
  exact ⟨c,hc,hl,rfl⟩

theorem bare_obj {st : St} {o : Nat} {c : Obj} (h : st.objs[o]? = some c) : bareAt st o = some (bareObj c) := by
  unfold bareAt; rw [h]; rfl

theorem write_ok {st : St} {o : Nat} {b : Obj} {v : Val} (hb : st.objs[o]? = some b) (hl : b.live = true) :
    ∃ s, st.write {o := o} v = .ok s := by
  simp [St.write,St.obj,hb,hl,bind,Got.bind,Val.set]

theorem spend_last {st : St} {ρ : Env} {x y oy : Nat} {b a : Base.At} {v : Val} {s2 t0 t1 t2 : St} {ρ' : Env} {c : Obj}
    (hy : ρ.lookup y = some oy) (apart : ∀ o, ρ.lookup x = some o → o ≠ oy)
    (hc : st.objs[oy]? = some c) (live : c.live = true) (plain : c.arena = none)
    (taken : st.write b .none = .ok s2) (bo : b.o = oy) (bw : b.way ≠ []) (ao : a.o = oy) (aw : a.way = [])
    (given : st.write {o := oy} .none = .ok t0) (al : Alike t0 t1)
    (set : Base.set t1 ρ x v = .ok (t2,ρ')) :
    ∃ s3 s4, Base.set s2 ρ x v = .ok (s3,ρ') ∧ s3.spend a = .ok s4 ∧ Alike t2 s4 := by
  subst ao
  obtain ⟨⟨u,h2⟩,l2,a2,m2,n2⟩ := write_bare_in bw taken
  obtain ⟨g0,l0,a0,m0,n0⟩ := write_bare given
  have g1 : ∀ i, bareAt t1 i = (bareAt st i).map (hit a.o .none i) := fun i => (al.objs i).trans (g0 i)
  have n1 : t1.objs.length = st.objs.length := al.length.trans n0
  -- what is written over at the end is there
  have spend : ∀ s3 : St, (∃ c', bareAt s3 a.o = some c' ∧ c'.live = true) → ∃ s s0, Same s3 s0 ∧ s3.spend a = .ok s ∧ s0.write {o := a.o} .none = .ok s := by
    rintro s3 ⟨c',h3,h4⟩
    obtain ⟨d,e1,e2,_⟩ := bare_live h3 h4
    have read : s3.read a = .ok d.val := by simp [St.read,St.obj,e1,e2,aw,bind,Got.bind,Val.get]
    have same : Same s3 (d.val.left.foldl St.loses s3) := same_foldl (fun _ _ => same_loses) _
    obtain ⟨s,hs⟩ := write_ok (v := .none) (st := d.val.left.foldl St.loses s3) (by rw [same.objs]; exact e1) e2
    refine ⟨s,_,same,?_,hs⟩
    unfold St.spend
    simp only [read,bind,Got.bind]
    rw [show (d.val.left.foldl St.loses s3).write a .none = (d.val.left.foldl St.loses s3).write {o := a.o} .none by simp only [St.write,aw]]
    exact hs
  have cb : bareAt st a.o = some (bareObj c) := bare_obj hc
  unfold Base.set at set ⊢
  cases hx : ρ.lookup x with
  | some ox =>
    rw [hx] at set
    dsimp only at set ⊢
    have nex := apart ox hx
    simp only [bind] at set
    obtain ⟨old,hold,set⟩ := Got.bind_ok set
    obtain ⟨t,hset,set⟩ := Got.bind_ok set
    cases set
    have st1 : Same t1 (t1.loses old) := same_loses
    obtain ⟨g2,lt,at_,mt,nt⟩ := write_bare hset
    -- the name is there, also before what is left is given up
    have hereX : ∃ d, s2.objs[ox]? = some d ∧ d.live = true := by
      simp only [St.var,Env.obj,hx,bind,Got.bind,St.read] at hold
      obtain ⟨d,hd,_⟩ := Got.bind_ok hold
      obtain ⟨hd,hl⟩ := obj_some hd
      have e := g1 ox
      rw [bare_obj hd] at e
      obtain ⟨d0,e1,e2⟩ := Option.map_eq_some_iff.mp e.symm
      have e3 := h2 ox
      rw [e1] at e3
      have l : d0.live = true := by
        have : (hit a.o .none ox d0).live = true := by rw [e2]; exact hl
        simp only [hit] at this; split at this
        · cases this
        · exact this
      obtain ⟨d2,e4,e5,_⟩ := bare_live (b := {d0 with val := if ox = b.o then u else d0.val}) e3 l
      exact ⟨d2,e4,e5⟩
    obtain ⟨d,hd,dl⟩ := hereX
    have rd : s2.var ρ x = .ok d.val := by simp [St.var,Env.obj,hx,St.read,St.obj,hd,dl,bind,Got.bind,Val.get]
    have sl : Same s2 (s2.loses d.val) := same_loses
    obtain ⟨s3,h3⟩ := write_ok (v := v) (st := s2.loses d.val) (by rw [sl.objs]; exact hd) dl
    obtain ⟨g3,l3,a3,m3,n3⟩ := write_bare h3
    have b3 : ∀ i, bareAt s3 i = ((bareAt st i).map fun b' => {b' with val := if i = b.o then u else b'.val}).map (hit ox v i) := by
      intro i
      rw [g3 i,← h2 i]
      unfold bareAt; rw [sl.objs]
    have yl : ∃ c', bareAt s3 a.o = some c' ∧ c'.live = true := by
      rw [b3,cb]
      exact ⟨_,rfl,by simp [hit,bareObj,plain,live]⟩
    obtain ⟨s4,s0,sm,hsp,h4⟩ := spend s3 yl
    obtain ⟨g4,l4,a4,m4,_⟩ := write_bare h4
    refine ⟨s3,s4,by simp only [rd,bind,Got.bind,h3],hsp,⟨fun i => ?_,?_,?_,?_⟩⟩
    · show bareAt s4 i = bareAt t2 i
      have e4 : bareAt s4 i = (bareAt s3 i).map (hit a.o .none i) := by rw [g4 i]; unfold bareAt; rw [sm.objs]
      have e2 : bareAt t2 i = (bareAt t1 i).map (hit ox v i) := by rw [g2 i]; unfold bareAt; rw [st1.objs]
      rw [e4,e2,b3,g1]
      cases bareAt st i with
      | none => rfl
      | some z =>
        simp only [Option.map_some,Option.some.injEq,hit]
        by_cases i1 : i = ox
        · have i2 : ¬ i = a.o := fun h => nex (i1.symm.trans h)
          simp only [i1,nex,ite_true,ite_false]
          split <;> split <;> simp_all
        · by_cases i2 : i = a.o
          · have nex' : ¬ a.o = ox := fun h => nex h.symm
            simp only [i2,nex',ite_true,ite_false]
            split <;> split <;> simp_all
          · simp only [i1,i2,bo,ite_false]
            split <;> split <;> simp_all
    · rw [l4,sm.last,l3,sl.last,l2,lt,st1.last,al.last,l0]
    · rw [a4,sm.asked,a3,sl.asked,a2,at_,st1.asked,al.asked,a0]
    · rw [m4,sm.small,m3,sl.small,m2,mt,st1.small,al.small,m0]
  | none =>
    rw [hx] at set
    dsimp only at set ⊢
    cases set
    have ne : ∀ (z : St) (w : Val) i, bareAt (Base.new z ρ x w).1 i = if i = z.objs.length then some ⟨w,true,none,[]⟩ else bareAt z i := by
      intro z w i
      unfold bareAt Base.new
      dsimp only
      by_cases e : i = z.objs.length
      · subst e; simp [bareObj]
      · rw [ite_eq_right e]
        by_cases lt : i < z.objs.length
        · rw [List.getElem?_append_left lt]
        · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    have ylt := (List.getElem?_eq_some_iff.mp hc).1
    have yl : ∃ c', bareAt (Base.new s2 ρ x v).1 a.o = some c' ∧ c'.live = true := by
      rw [ne,ite_eq_right (by omega),h2,cb]
      exact ⟨_,rfl,live⟩
    obtain ⟨s4,s0,sm,hsp,h4⟩ := spend _ yl
    obtain ⟨g4,l4,a4,m4,_⟩ := write_bare h4
    refine ⟨(Base.new s2 ρ x v).1,s4,by simp only [Base.new,n2,n1],hsp,⟨fun i => ?_,?_,?_,?_⟩⟩
    · show bareAt s4 i = bareAt (Base.new t1 ρ x v).1 i
      have e4 : bareAt s4 i = (bareAt (Base.new s2 ρ x v).1 i).map (hit a.o .none i) := by rw [g4 i]; unfold bareAt; rw [sm.objs]
      rw [e4,ne,ne,n1,n2]
      by_cases e : i = st.objs.length
      · rw [ite_eq_left e,ite_eq_left e]
        simp only [Option.map_some,Option.some.injEq,hit]
        rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right e,ite_eq_right e,h2,g1]
        cases bareAt st i with
        | none => rfl
        | some z =>
          simp only [Option.map_some,Option.some.injEq,hit,bo]
          by_cases i2 : i = a.o <;> simp [i2]
    · rw [l4,sm.last]; exact l2.trans (al.last.trans l0).symm
    · rw [a4,sm.asked]; exact a2.trans (al.asked.trans a0).symm
    · rw [m4,sm.small]; exact m2.trans (al.small.trans m0).symm

end Ku.Event.Revised
