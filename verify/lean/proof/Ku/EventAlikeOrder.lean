import Ku.EventAlike
import Ku.EventOpenSerial

/-! # Parts are taken out, names get them, and then what is left is given up: that is as if it was given up first

`Owes oy s t`: memory `s` is as `t`, but for object `oy`, which in `t` has been given up and in `s` is still there, maybe with holes in it.
It stays so while parts are taken out of `oy` and other variables get values, and at the end `oy` is given up in `s` as well. -/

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

structure Owes (oy : Nat) (s t : St) : Prop where
  objs : ∀ i, bareAt t i = (bareAt s i).map (hit oy .none i)
  last : t.last = s.last
  asked : t.asked = s.asked
  small : t.small = s.small
  length : t.objs.length = s.objs.length
  here : ∃ c, bareAt s oy = some c ∧ c.live = true ∧ c.arena = none

theorem bareAt_same {s s' : St} (h : Same s s') (i : Nat) : bareAt s' i = bareAt s i := by unfold bareAt; rw [h.objs]

/-- It begins here. -/
theorem Owes.start {st t0 t1 : St} {oy : Nat} {c : Obj} (hc : st.objs[oy]? = some c) (live : c.live = true) (plain : c.arena = none)
    (given : st.write {o := oy} .none = .ok t0) (al : Alike t0 t1) : Owes oy st t1 := by
  obtain ⟨g0,l0,a0,m0,n0⟩ := write_bare given
  exact ⟨fun i => (al.objs i).trans (g0 i),al.last.trans l0,al.asked.trans a0,al.small.trans m0,al.length.trans n0,
    ⟨bareObj c,bare_obj hc,live,plain⟩⟩

theorem Owes.same {s s' t : St} {oy : Nat} (h : Owes oy s t) (e : Same s s') : Owes oy s' t :=
  ⟨fun i => by rw [bareAt_same e]; exact h.objs i,h.last.trans e.last.symm,h.asked.trans e.asked.symm,h.small.trans e.small.symm,
    h.length.trans (by rw [e.objs]),by rw [bareAt_same e]; exact h.here⟩

/-- A part is taken out. -/
theorem Owes.take {s s2 t : St} {b : Base.At} (h : Owes b.o s t) (bw : b.way ≠ []) (taken : s.write b .none = .ok s2) : Owes b.o s2 t := by
  obtain ⟨⟨u,h2⟩,l2,a2,m2,n2⟩ := write_bare_in bw taken
  refine ⟨fun i => ?_,h.last.trans l2.symm,h.asked.trans a2.symm,h.small.trans m2.symm,h.length.trans n2.symm,?_⟩
  · rw [h.objs,h2]
    cases bareAt s i with
    | none => rfl
    | some z =>
      simp only [Option.map_some,Option.some.injEq,hit]
      by_cases e : i = b.o <;> simp [e]
  · obtain ⟨c,h1,h3,h4⟩ := h.here
    have e := h2 b.o
    rw [h1,Option.map_some] at e
    exact ⟨_,e,h3,h4⟩

/-- What is left is given up. -/
theorem Owes.spend {s t : St} {a : Base.At} (h : Owes a.o s t) (aw : a.way = []) : ∃ s4, s.spend a = .ok s4 ∧ Alike t s4 := by
  obtain ⟨c',h3,h4,_⟩ := h.here
  obtain ⟨d,e1,e2,_⟩ := bare_live h3 h4
  have read : s.read a = .ok d.val := by simp [St.read,St.obj,e1,e2,aw,bind,Got.bind,Val.get]
  have same : Same s (d.val.left.foldl St.loses s) := same_foldl (fun _ _ => same_loses) _
  obtain ⟨s4,hs⟩ := write_ok (v := .none) (st := d.val.left.foldl St.loses s) (by rw [same.objs]; exact e1) e2
  obtain ⟨g4,l4,a4,m4,_⟩ := write_bare hs
  refine ⟨s4,?_,⟨fun i => ?_,?_,?_,?_⟩⟩
  · unfold St.spend
    simp only [read,bind,Got.bind]
    rw [show (d.val.left.foldl St.loses s).write a .none = (d.val.left.foldl St.loses s).write {o := a.o} .none by simp only [St.write,aw]]
    exact hs
  · show bareAt s4 i = bareAt t i
    rw [g4 i,h.objs,bareAt_same same]
  · rw [l4,same.last,h.last]
  · rw [a4,same.asked,h.asked]
  · rw [m4,same.small,h.small]

/-- Another variable gets a value. -/
theorem Owes.set {s t t2 : St} {ρ ρ' : Env} {x oy : Nat} {v : Val} (h : Owes oy s t) (apart : ∀ o, ρ.lookup x = some o → o ≠ oy)
    (set : Base.set t ρ x v = .ok (t2,ρ')) : ∃ s3, Base.set s ρ x v = .ok (s3,ρ') ∧ Owes oy s3 t2 ∧ bareAt s3 oy = bareAt s oy := by
  obtain ⟨cy,y1,y2,y3⟩ := h.here
  unfold Base.set at set ⊢
  cases hx : ρ.lookup x with
  | some ox =>
    rw [hx] at set
    dsimp only at set ⊢
    have nex := apart ox hx
    simp only [bind] at set
    obtain ⟨old,hold,set⟩ := Got.bind_ok set
    obtain ⟨t3,hset,set⟩ := Got.bind_ok set
    cases set
    have st1 : Same t (t.loses old) := same_loses
    obtain ⟨g2,lt,at_,mt,nt⟩ := write_bare hset
    have hereX : ∃ d, s.objs[ox]? = some d ∧ d.live = true := by
      simp only [St.var,Env.obj,hx,bind,Got.bind,St.read] at hold
      obtain ⟨d,hd,_⟩ := Got.bind_ok hold
      obtain ⟨hd,hl⟩ := obj_some hd
      have e := h.objs ox
      rw [bare_obj hd] at e
      obtain ⟨d0,e1,e2⟩ := Option.map_eq_some_iff.mp e.symm
      have l : d0.live = true := by
        have : (hit oy .none ox d0).live = true := by rw [e2]; exact hl
        simp only [hit] at this; split at this
        · cases this
        · exact this
      obtain ⟨d2,e4,e5,_⟩ := bare_live e1 l
      exact ⟨d2,e4,e5⟩
    obtain ⟨d,hd,dl⟩ := hereX
    have rd : s.var ρ x = .ok d.val := by simp [St.var,Env.obj,hx,St.read,St.obj,hd,dl,bind,Got.bind,Val.get]
    have sl : Same s (s.loses d.val) := same_loses
    obtain ⟨s3,h3⟩ := write_ok (v := v) (st := s.loses d.val) (by rw [sl.objs]; exact hd) dl
    obtain ⟨g3,l3,a3,m3,n3⟩ := write_bare h3
    have b3 : ∀ i, bareAt s3 i = (bareAt s i).map (hit ox v i) := fun i => by rw [g3 i,bareAt_same sl]
    have e := b3 oy
    rw [y1,Option.map_some] at e
    have same : hit ox v oy cy = cy := by
      have nex' : ¬ oy = ox := fun h => nex h.symm
      obtain ⟨_,_,_,_⟩ := cy; simp only at y3; subst y3; simp [hit,nex']
    rw [same] at e
    refine ⟨s3,by simp only [rd,bind,Got.bind,h3],⟨fun i => ?_,?_,?_,?_,?_,⟨_,e,y2,y3⟩⟩,e.trans y1.symm⟩
    · rw [g2 i,bareAt_same st1,b3,h.objs]
      cases bareAt s i with
      | none => rfl
      | some z =>
        simp only [Option.map_some,Option.some.injEq,hit]
        by_cases i1 : i = ox
        · simp only [i1,nex,ite_true,ite_false]
          split <;> split <;> simp_all
        · by_cases i2 : i = oy
          · have nex' : ¬ oy = ox := fun h => nex h.symm
            simp only [i2,nex',ite_true,ite_false]
            split <;> split <;> simp_all
          · simp only [i1,i2,ite_false]
            split <;> split <;> simp_all
    · rw [lt,st1.last,h.last,l3,sl.last]
    · rw [at_,st1.asked,h.asked,a3,sl.asked]
    · rw [mt,st1.small,h.small,m3,sl.small]
    · rw [nt,st1.objs,h.length,n3,sl.objs]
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
    obtain ⟨dy,d1,_⟩ := bare_live y1 y2
    have ylt := (List.getElem?_eq_some_iff.mp d1).1
    refine ⟨(Base.new s ρ x v).1,by simp only [Base.new,h.length],⟨fun i => ?_,h.last,h.asked,h.small,?_,?_⟩,by rw [ne,ite_eq_right (by omega)]⟩
    · show bareAt (Base.new t ρ x v).1 i = _
      rw [ne,ne,h.length]
      by_cases e : i = s.objs.length
      · rw [ite_eq_left e,ite_eq_left e]
        simp only [Option.map_some,Option.some.injEq,hit]
        rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right e,ite_eq_right e,h.objs]
    · simp [Base.new,h.length]
    · exact ⟨cy,by rw [ne,ite_eq_right (by omega)]; exact y1,y2,y3⟩

/-! What is read in one part is still so when another one was taken out. -/

theorem nth_set {l : List Val} {i j : Nat} {x : Val} {w : Why} (h : i ≠ j) : nth (l.set i x) j w = nth l j w := by
  unfold nth; rw [List.getElem?_set_ne h]
theorem nth_set_same {l : List Val} {i : Nat} {x v : Val} {w : Why} (h : nth l i w = .ok v) : nth (l.set i x) i w = .ok x := by
  unfold nth at h ⊢
  split at h
  · rename_i e
    have lt := (List.getElem?_eq_some_iff.mp e).1
    rw [List.getElem?_set_self lt]
  · cases h

/-- The step that is taken is where the value is set, or the value has another variant and its bytes are set. -/
theorem set_here {v v' x m : Val} {s : Sel} {r : List Sel} (hs : v.set (s :: r) x = .ok v') (hg : v.sel s = .ok m) :
    (∃ m1, m.set r x = .ok m1 ∧ v'.sel s = .ok m1) ∨ v'.sel s = .ok m := by
  have key : ∀ {l : List Val} {n : Nat} {w : Why} {f : List Val → Val} {z : Val}, nth l n w = .ok m →
      ((m.set r x).bind fun y => .ok (f (l.set n y))) = .ok z → ∃ m1, m.set r x = .ok m1 ∧ z = f (l.set n m1) ∧ nth (l.set n m1) n w = .ok m1 := by
    intro l n w f z h1 h2
    obtain ⟨m1,h3,h4⟩ := Got.bind_ok h2
    cases h4; exact ⟨m1,h3,rfl,nth_set_same h1⟩
  cases v with
  | list l c => cases s with
    | idx i =>
      simp only [Val.set,bind,hg,Got.bind] at hs
      obtain ⟨m1,h1,rfl,h2⟩ := key (f := fun l => .list l c) hg hs
      exact .inl ⟨m1,h1,h2⟩
    | _ => simp [Val.sel] at hg
  | tup l => cases s with
    | part i | idx i =>
      simp only [Val.set,bind,hg,Got.bind] at hs
      obtain ⟨m1,h1,rfl,h2⟩ := key (f := .tup) hg hs
      exact .inl ⟨m1,h1,h2⟩
    | _ => simp [Val.sel] at hg
  | own k l => cases s with
    | part i =>
      simp only [Val.set,bind,hg,Got.bind] at hs
      obtain ⟨m1,h1,rfl,h2⟩ := key (f := .own k) hg hs
      exact .inl ⟨m1,h1,h2⟩
    | _ => simp [Val.sel] at hg
  | alt t l => cases s with
    | part i =>
      simp only [Val.set,bind,hg,Got.bind] at hs
      obtain ⟨m1,h1,rfl,h2⟩ := key (f := .alt t) hg hs
      exact .inl ⟨m1,h1,h2⟩
    | in_ u i raw =>
      simp only [Val.set,bind,hg,Got.bind] at hs
      by_cases e : t = u
      · rw [ite_eq_left e] at hs
        simp only [Val.sel,ite_eq_left e] at hg
        obtain ⟨m1,h1,rfl,h2⟩ := key (f := .alt t) hg hs
        exact .inl ⟨m1,h1,by simp only [Val.sel,ite_eq_left e]; exact h2⟩
      · rw [ite_eq_right e] at hs
        right
        split at hs
        · cases hs
          simp only [Val.sel,ite_eq_right e] at hg ⊢
          exact hg
        · cases hs
    | _ => simp [Val.sel] at hg
  | _ => cases s <;> simp [Val.sel] at hg

theorem set_else {v v' x m : Val} {s q : Sel} {r : List Sel} (ne : s ≠ q) (ap : partWays (s :: r) (q :: z) = true)
    (hs : v.set (s :: r) x = .ok v') (hg : v.sel q = .ok m) : v'.sel q = .ok m := by
  simp only [partWays,ite_eq_right ne] at ap
  cases s with
  | part n => cases q with
    | part k =>
      have nk : n ≠ k := by simpa using ap
      cases v <;> simp only [Val.set,bind,reduceCtorEq] at hs <;> simp only [Val.sel] at hg
      all_goals
        obtain ⟨y,h1,h2⟩ := Got.bind_ok hs
        obtain ⟨y1,h3,h4⟩ := Got.bind_ok h2
        cases h4
        simp only [Val.sel]
        rw [nth_set nk]; exact hg
    | _ => simp at ap
  | in_ a n raw => cases q with
    | in_ b k raw' =>
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ap
      obtain ⟨rfl,nk⟩ := ap
      cases v <;> simp only [Val.set,bind,reduceCtorEq] at hs
      rename_i t l
      by_cases e : t = a
      · rw [ite_eq_left e] at hs
        obtain ⟨y,h1,h2⟩ := Got.bind_ok hs
        obtain ⟨y1,h3,h4⟩ := Got.bind_ok h2
        cases h4
        simp only [Val.sel,ite_eq_left e] at hg ⊢
        rw [nth_set nk]; exact hg
      · rw [ite_eq_right e] at hs
        split at hs
        · cases hs
          simp only [Val.sel,ite_eq_right e] at hg ⊢
          exact hg
        · cases hs
    | _ => simp at ap
  | idx n => cases q <;> simp at ap

theorem get_set_apart {w k : List Sel} {v v' x u : Val} (ap : partWays w k = true) (hs : v.set w x = .ok v') (hg : v.get k = .ok u) :
    v'.get k = .ok u := by
  induction w generalizing v v' k u with
  | nil => simp [partWays] at ap
  | cons s r ih =>
    cases k with
    | nil => simp [partWays] at ap
    | cons q z =>
      simp only [Val.get] at hg ⊢
      obtain ⟨m,h1,h2⟩ := Got.bind_ok hg
      by_cases e : s = q
      · subst e
        simp only [partWays,ite_true] at ap
        rcases set_here hs h1 with ⟨m1,h3,h4⟩ | h4
        · rw [h4]; exact ih ap h3 h2
        · rw [h4]; exact h2
      · rw [set_else e ap hs h1]; exact h2

/-- The same in memory. -/
theorem read_write_apart {st s : St} {a b : Base.At} {u x : Val} (o : a.o = b.o) (ap : partWays a.way b.way = true)
    (h : st.write a x = .ok s) (read : st.read b = .ok u) : s.read b = .ok u := by
  simp only [St.write,bind] at h
  obtain ⟨c,hc,h⟩ := Got.bind_ok h
  obtain ⟨v,hv,h⟩ := Got.bind_ok h
  obtain ⟨h1,h2⟩ := obj_some hc
  have e : a.way.isEmpty = false := by cases hw : a.way <;> simp_all [partWays]
  obtain ⟨d,d1,_,d3⟩ := read_get read
  rw [← o,h1] at d1; cases d1
  have lt := (List.getElem?_eq_some_iff.mp h1).1
  rw [e] at h
  cases h
  simp only [St.read,St.obj,← o,Bool.false_eq_true,ite_false,List.getElem?_set_self lt,h2,ite_true,bind,Got.bind]
  exact get_set_apart ap hv d3

theorem read_bareAt {st s : St} {b : Base.At} {u : Val} (h : bareAt s b.o = bareAt st b.o) (r : st.read b = .ok u) : s.read b = .ok u := by
  obtain ⟨c,h1,h2,h3⟩ := read_get r
  rw [bare_obj h1] at h
  obtain ⟨d,d1,d2,d3⟩ := bare_live h h2
  simp only [St.read,St.obj,d1,d2,ite_true,bind,Got.bind]
  rw [d3]; exact h3

end Ku.Event.Revised
