import Ku.EventPastAroundRest
import Ku.EventOtherSelected
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

/-- When other goes to a sibling rather than returning its original
referent, relate the actual parent to the same actual Judge loan path.
This is an E/I obligation on the source and its immediate parent, not
on the result or the poststate of the event. -/
def OtherParentReady (c : Cx) (g : Call) (ρ : Env) (st : St) (p : Place) (r : Found) (u : Ty) : Prop :=
  ∀ a s v w n, st.place ρ p = .ok (a,s) → s.read a = .ok v →
    actualAround s a = .ok (some (w,n)) → 0 < n →
    ∃ b par ty value, b.o = a.o ∧ b.way = w ∧ Found' g ρ s b par ty false ∧
      (∃ room, ty = .arr room u ∨ ty = .list room u) ∧
      s.read b = .ok value ∧ count value = .ok n ∧
      (par.on (Ty.elem_ c.D par.bare par.ty).1 (Ty.elem_ c.D par.bare par.ty).2).at_ = (viewed c.D .other r).at_

theorem part_lend_other_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {d : List Nat} {p : Place} {wr : Bool} {u : Ty} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (ty : ReadType c g ρ p u false)
    (full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (path : .to ∉ p.way ∨ w.f.old = false)
    (ready : OtherParentReady c g ρ st p (find p false c w).1 u)
    (text : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8)
    (views_ : views g.S.D (.lent u wr) = true)
    (ok : Ok c (defPartJ false false (.lend p wr .other) c w).2)
    (numbers : ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    Safe (Part.make st ρ none (.lend p wr .other)) fun (v,s) =>
      AtCore c g ρ s (defPartJ false false (.lend p wr .other) c w).2.f ∧ Live S g k ρ s d ∧
        Carried g ρ s (l ++ [(v,.lent u wr,(defPartJ false false (.lend p wr .other) c w).1.v)]) := by
  have jEq : defPartJ false false (.lend p wr .other) = lend p wr false .other := rfl
  rw [jEq] at ok numbers ⊢
  obtain ⟨hr,ht,hi⟩ := ty
  let r := (find p false c w).1
  let G := (lend p wr false .other false c w).1
  obtain ⟨lent,found,firm,hfull,_,loans⟩ := lend_core_exact h.tab h.typ h.cov hr ht path hi full (w := wr) (as := .other) ok
  have cov := lent.cov h.cov numbers
  have hm := (tri_lend_more (c := c) (m := w.f.more) (p := p) (wr := wr) (as := .other)).spec w (.inl rfl) ok
  have more : More g ρ st (lend p wr false .other false c w).2.f := by
    intro q hq
    rcases hm with e | e
    · exact h.more q (e.symm.trans hq)
    · rw [e] at hq; cases hq
  have finish (a' : Base.At) (s' : St) (born : Nat) (r' : Found)
      (frame : Same st s') (selected : Found' g ρ s' a' r' u false)
      (paths : r'.at_ = (viewed c.D .other r).at_)
      (txt : (g.T a'.o).text = true → wr = false ∧ u = .u8) :
      AtCore c g ρ s' (lend p wr false .other false c w).2.f ∧ Live S g k ρ s' d ∧
        Carried g ρ s' (l ++ [(.ref a'.o a'.way wr none born false,.lent u wr,G.v)]) := by
    have ⟨fit,val⟩ := other_selected_fit_said (born := born) (G := G) (h.typ.same frame) (frame.mem live.fine.mem) selected paths txt hfull firm loans
    have said : Said g ρ s' (.ref a'.o a'.way wr none born false) (.lent u wr) G.v :=
      ⟨val,by intro _ hv; rw [views_] at hv; cases hv⟩
    exact ⟨⟨frame.cov cov,h.typ.same frame,frame.tab h.tab,more.same frame⟩,live.same frame,carried_append (carry.same frame) fit said hfull⟩
  rcases found with stop | ⟨a,s,same,place,fnd⟩
  · simp [Part.make,St.find,stop,bind,Got.bind,Safe]
  · have source : Found' g ρ s a r u false := by rcases fnd with f | ⟨f,_⟩; exact f; cases f
    obtain ⟨v,read⟩ := found_read_core (h.typ.same same) (.inl source)
    obtain ⟨z,hz⟩ := around_exists read
    let born := match a.since with | some n => n | _ => s.now
    have frame : Same st s.coin.2 := same.trans same_coin
    have source' : Found' g ρ s.coin.2 a r u false := found_same_other source same_coin
    have fallback := finish a s.coin.2 born r frame source' rfl (text a s place)
    simp only [Part.make,St.find,place,read,bind,Got.bind]
    change Safe ((actualAround s a).bind fun z => match z with
      | some (w,n) => if n = 0 then .ok (Val.ref a.o a.way wr none born false,s.coin.2) else .ok (Val.ref a.o (w ++ [.idx (s.coin.1 % n)]) wr none born false,s.coin.2)
      | none => .ok (Val.ref a.o a.way wr none born false,s.coin.2)) _
    rw [hz]
    cases z with
    | none => exact fallback
    | some q =>
      obtain ⟨w',n⟩ := q
      simp only [Got.bind]
      by_cases empty : n = 0
      · rw [if_pos empty]; exact fallback
      · rw [if_neg empty]
        obtain ⟨b,par,ty,value,obj,way,parent,kind,readP,countP,paths⟩ := ready a s v w' n place read hz (Nat.pos_of_ne_zero empty)
        have selected := other_parent_pick (h.typ.same same) parent kind readP countP (Nat.pos_of_ne_zero empty)
        have result := finish {b with way := b.way ++ [.idx (s.coin.1 % n)], s := none} s.coin.2 born _ frame selected paths (by simpa [obj] using text a s place)
        simpa only [Safe,obj,way,G] using result

def lendOtherTail (p : Place) (wr : Bool) (r : Found) : J Judge.Got := do
  r.at_.forM (lendAt .read r.by_)
  lendOneRest p wr r

theorem lend_other_split (p : Place) (wr : Bool) (as : View) (kind : as = .other) :
    lend p wr false as false = (find p false >>= fun r => do
      let c ← read
      lendOtherTail p wr (viewed c.D as r)) := by
  subst as; cases wr <;> rfl

theorem lendOtherTail_mono {c : Cx} {p : Place} {wr : Bool} {r : Found} :
    Tri c (fun _ => False) (lendOtherTail p wr r) (fun _ _ => False) := by
  unfold lendOtherTail
  have t : Tri c (fun w => Lent (default : Fact) w.f)
      (r.at_.forM (lendAt .read r.by_)) fun _ w =>
      Lent default w.f ∧ ∀ l ∈ r.at_, (Still l.loc → insides l.way = []) :=
    tri_forM fun l _ => tri_lendAt (w := false)
  exact tri_bind (Q := fun _ _ => False) t.no fun _ => lendOneRest_mono

theorem viewed_other_bare_loan {c : Cx} {x : Nat} {as : View}
    (kind : as = .other) :
    ∃ q, (viewed c.D as (bareVar c x)).at_ = [q] ∧ q.loc = .var x := by
  subst as; exact ⟨_,rfl,rfl⟩

theorem lend_other_root_full {c : Cx} {p : Place} {w : W} {wr : Bool} {x : Nat} {as : View}
    (root : p.root = .var x) (kind : as = .other)
    (ok : Ok c (lend p wr false as false c w).2) :
    (w.f.vs.getD x {}).has = .full := by
  rw [lend_other_split p wr as kind] at ok
  have t (r : Found) : Tri c (fun _ => False)
      (do let c ← read; lendOtherTail p wr (viewed c.D as r)) (fun _ _ => False) :=
    by_read lendOtherTail_mono
  have findOk : Ok c (find p false c w).2 := (t _).mono _ ok
  by_cases hway : p.way = []
  · obtain ⟨pr,pw⟩ := p
    dsimp only at root hway
    subst pr; subst pw
    have he := find_bare_var c w x
    have hFact := (find_f (c := c) (f := w.f) (p := ⟨.var x,[]⟩) (names := false)).spec w rfl findOk
    let r := viewed c.D as (bareVar c x)
    have tailOk : Ok c (lendOtherTail ⟨.var x,[]⟩ wr r c (find ⟨.var x,[]⟩ false c w).2).2 := by
      change Ok c (lendOtherTail ⟨.var x,[]⟩ wr (viewed c.D as (bareVar c x)) c (find ⟨.var x,[]⟩ false c w).2).2
      rw [← he]; exact ok
    have firstOk := (lendOneRest_mono (c := c) (p := ⟨.var x,[]⟩) (wr := wr) (r := r)).mono _ tailOk
    obtain ⟨q,hq,loc⟩ := viewed_other_bare_loan (c := c) (x := x) kind
    change r.at_ = [q] at hq
    change Ok c (r.at_.forM (lendAt .read r.by_) c _).2 at firstOk
    rw [hq] at firstOk
    change Ok c (lendAt .read r.by_ q c (find ⟨.var x,[]⟩ false c w).2).2 at firstOk
    have actMono := tri_act (c := c) (a := q) (by_ := r.by_) (busy := none)
      (how := .read) (F := fun _ => True) (G := fun _ => True) (fun _ _ _ => trivial)
    have actOk : Ok c (act q .read r.by_ none c
      (usable x c (find ⟨.var x,[]⟩ false c w).2).2).2 := by
      simp only [lendAt,loc,usableAt,lone,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] at firstOk
      generalize hu : usable x c (find ⟨.var x,[]⟩ false c w).2 = u at firstOk ⊢
      obtain ⟨_,s⟩ := u
      dsimp only at firstOk ⊢
      generalize ha : act q .read r.by_ none c s = a at firstOk ⊢
      cases a; exact firstOk
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec _ hFact (actMono.mono _ actOk)
    rw [h.1] at h; exact h.2
  · have okBegun := find_begun_ok findOk
    unfold begun at okBegun
    rw [root] at okBegun
    have hNE : p.way.isEmpty = false := by cases e : p.way <;> simp_all
    simp only [hNE,Bool.false_eq_true,ite_false] at okBegun
    have h := (tri_usable (c := c) (x := x) (P := fun u => u.f = w.f)).spec w rfl okBegun
    rw [h.1] at h; exact h.2


theorem dead_core_part_lend_other_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat}
    {p : Place} {wr : Bool} {u : Ty} {w : W} {prior : List Judge.Got}
    (path : .to ∉ p.way ∨ w.f.old = false)
    (rules : ∀ g st, AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ OtherParentReady c g ρ st p (find p false c w).1 u ∧
      (∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).text = true → wr = false ∧ u = .u8) ∧
      views g.S.D (.lent u wr) = true ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .other) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .other) (.lent u wr) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ty,ready,text,views_,num⟩ := rules g st h live
  have full : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full := fun _ root => lend_other_root_full root rfl ok
  exact (part_lend_other_core h live carry ty full path ready text views_ ok num).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

#print axioms lend_other_root_full
#print axioms dead_core_part_lend_other_rule
#print axioms found_same_other
#print axioms part_lend_other_core
#print axioms other_parent_pick
#print axioms other_selected_fit_said
end Ku.Event.Revised
