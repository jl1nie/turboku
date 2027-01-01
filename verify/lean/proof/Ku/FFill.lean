import Ku.EventBindAssoc
import Ku.EventFInduction
import Ku.EventFillStep
import Ku.EventJoin
import Ku.EventMoreEmptyFrame
import Ku.EventPastFillNested
import Ku.EventPastHand
import Ku.EventPastWrites
import Ku.EventPutMoreNone
import Ku.EventSet

/-! # `fill`: a node that was made empty gets its value -/

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_machine {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x) :
    step pr rest n (.ev k i ρ) st = (do
      let (v, s) ← st.hand ρ x (pr.solo k x)
      let (a, s) ← s.place ρ p
      doneE rest k e (← s.write a v) ρ) := by
  rw [step_ev hf he]
  simp only [evE, hw]

def fillStores (r : Found) (got : Ku.Judge.Got) (p : Place) : J Unit := do
  for a in r.at_ do store a got r.ty true false
  if let .var n := p.root then
    upd fun f => { f with marks := f.marks.map fun m => if got.young.any (fun (k, y) => k == m.var && y) then { m with young := un m.young [.var n] } else m }

theorem fill_store_tri {c : Cx} {r : Found} {got : Ku.Judge.Got}
    {p : Place} {f : Fact} :
    Tri c (fun w => w.f = f) (fillStores r got p) fun _ w =>
      Sto c r.at_ (fitG c.D r.ty got).v false f w.f ∧
        ∀ a ∈ r.at_, Ku.Cover.Kept c a (fitG c.D r.ty got).v := by
  unfold fillStores
  refine tri_bind (tri_stores (sure := true) (strong := false) (b := {})) fun _ => ?_
  cases hp : p.root <;> simp only
  · exact tri_upd fun w h => ⟨sto_marks h.1 _, h.2⟩
  all_goals exact tri_pure fun _ h => h

end Ku.Event
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {a : Base.At} {x : Val} {q : Loan} {L : List Loan} {f f1 f2 : Fact} {tw : Ty} {A : VF} {strong : Bool}

end Ku.Cover
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem fill_judge {node : Ku.Mean.Node} {p : Place} {x : Nat}
    (h : node.what = .fill p x) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = (do
      let G ← Ku.Judge.hand x
      let r ← find p
      fillStores r G p
      cleanJ gone) := by
  unfold Ku.Judge.does fillStores cleanJ
  rw [h]
  simp only [bind_assoc]
  cases p with
  | mk root way => cases root <;> rfl

/-- I/G: a fill is into a slot which admits writing without invalidating
other useful facts. The obligations below are about disjoint loans and
flags, not correctness of the event or of its resulting Cov. -/
structure FillFree (c : Cx) (L : List Loan) (es : List Nat) (f : Fact) : Prop where
  vars : ∀ y, (f.vs.getD y {}).has = .full ∨ (f.vs.getD y {}).has = .maybe →
    ∀ q ∈ L, Free c q es (f.vs.getD y {}).loans
  outs : ∀ l u, (l,u) ∈ f.outs → (∀ w, u.has ≠ .bad w) →
    ∀ q ∈ L, Free c q es u.loans
  flags : ∀ p ∈ f.flags, ∀ q ∈ L, ∀ x, q.loc = .var x → p.1 ≠ x
  asked : f.asked = none ∨ ∀ q ∈ L, ∃ x, q.loc = .var x ∧
    ∀ p l v, f.asked = some (p,l,v) → .var x ∉ v
  told : ∀ q ∈ L, Listed c q

theorem fill_acts {c : Cx} {L : List Loan} {es : List Nat} {f : Fact}
    (h : FillFree c L es f) : Acts c L es f f := by
  refine ⟨rfl, fun y => ⟨LessV.refl,h.vars y⟩,
    fun l u hu => ⟨u,hu,LessV.refl,h.outs l u hu⟩,
    fun p hp => ⟨hp,h.flags p hp⟩,⟨rfl,rfl,rfl,rfl⟩,?_,h.told⟩
  rcases h.asked with h | h
  · exact .inl h
  · exact .inr ⟨rfl,h⟩

/-- The actual judge stores loop and an actual successful nested write
combine via E, including a previously empty slot. There is no assumption
of a Cov after the write; H/I provide only the Aside fields. -/
theorem fill_write_cov {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {a : Base.At} {v : Val} {q : Loan} (hc : Cov g ρ st w.f)
    (hD : g.S.D = c.D) (wr : Wr c g ρ st a v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (hs : Said g ρ st v r.ty G.v)
    (hfull : G.v.has = .full)
    (free : FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (nested : a.way ≠ [])
    (ok : Ok c ((fillStores r G p c) w).2)
    (aside : Aside g ρ st' ((fillStores r G p c) w).2.f) :
    Cov g ρ st' ((fillStores r G p c) w).2.f := by
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨val,hhas⟩ := said_fit hD wr.new hs
  exact put_cov_nested hc wr rely hq (by intro h; cases h)
    val (hhas.trans hfull) (fill_acts free) (Free.fit freeV) store (kept q hq) (.inl nested) aside

end Ku.Event
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def fillFind (c : Cx) (w : W) (p : Place) : Found × W := (find p false c) w

def fillPost (c : Cx) (w : W) (p : Place) (G : Ku.Judge.Got) : W :=
  ((fillStores (fillFind c w p).1 G p c) (fillFind c w p).2).2

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem mask_get_other {x y : Nat} {f : Fact} (hy : y ≠ x) :
    (mask x f).vs.getD y {} = f.vs.getD y {} := by
  simp only [mask,Array.getD_eq_getD_getElem?,Array.getElem?_modify]
  rw [ite_eq_right (Ne.symm hy)]

theorem mask_get_self {x : Nat} {f : Fact} (hx : x < f.vs.size) :
    (mask x f).vs.getD x {} = {f.vs.getD x {} with has := .bad "not filled yet"} := by
  simp only [mask,Array.getD_eq_getD_getElem?,Array.getElem?_modify,ite_true]
  rw [Array.getElem?_eq_getElem hx]
  rfl

/-- The only extra facts needed to remove the mask are the value and
presence facts for the initialization handle itself. -/
theorem unmask_cov {g : Call} {ρ : Env} {st : St} {f : Fact} {x : Nat}
    (h : Cov g ρ st (mask x f))
    (full : (f.vs.getD x {}).has = .full → ∃ o b, ρ.lookup x = some o ∧ st.objs[o]? = some b ∧ b.live = true)
    (value : ∀ o b, ρ.lookup x = some o → st.objs[o]? = some b → b.live = true → Val' g ρ st b.val (f.vs.getD x {})) :
    Cov g ρ st f := by
  refine {h with size := ?_,there := ?_,vars := ?_}
  · rw [← mask_size x f]; exact h.size
  · intro y hy
    by_cases he : y = x
    · subst y; exact full hy
    · exact h.there y (by rwa [mask_get_other he])
  · intro y o b hy hb hl
    by_cases he : y = x
    · subst y; exact value o b hy hb hl
    · have hh := h.vars y o b hy hb hl
      rw [mask_get_other he] at hh
      exact hh

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- On filling the root, its reachable nodes are covered by the
new value's reference proofs. -/
theorem filled_there {st : St} {o born : Nat} {v : Val}
    (read : st.read {o := o} = .ok v) (full : v ≠ .none)
    (children : ∀ r ∈ refs v, There st r) :
    There st ⟨o,[],true,none,born,true⟩ := by
  obtain ⟨b,hb,_,hv⟩ := read_get read
  change Got.ok b.val = .ok v at hv
  cases hv
  intro k reach
  have hh : ∀ l, Reach st ⟨o,[],true,none,born,true⟩ l →
      l = ⟨o,[],true,none,born,true⟩ ∨ ∃ r ∈ refs b.val, Reach st r l := by
    intro l h
    induction h with
    | here => exact .inl rfl
    | on prev obj arena mem ih =>
      rcases ih with e | ⟨r,hr,reach⟩
      · rw [e] at obj
        rw [hb] at obj
        cases obj
        exact .inr ⟨_,mem,.here⟩
      · exact .inr ⟨r,hr,.on reach obj arena mem⟩
  rcases hh k reach with e | ⟨r,hr,h⟩
  · subst k
    exact ⟨b.val,read,full,fun _ _ h => by cases h⟩
  · exact children r hr k h

theorem root_tells {g : Call} {ρ : Env} {o born : Nat}
    (node : (g.T o).node = true) :
    Tells g ρ (loan .node true) ⟨o,[],true,none,born,true⟩ := by
  have plain : Plain g.S.D (g.T o).ty ⟨o,[],true,none,born,true⟩ := by
    intro e h
    rcases h with rfl | ⟨h,_⟩
    · rfl
    · cases h
  refine ⟨?_,by simp [loan,insides],by simp [loan,insides]⟩
  refine ⟨⟨o,[],true,none,born,true⟩,(g.T o).ty,[],⟨node,plain⟩,rfl,rfl,?_,?_,?_⟩
  · intro h; cases h
  · exact ⟨_,rfl,rfl⟩
  · change [] = endOf g.S.D false (g.T o).ty
    cases (g.T o).ty <;> rfl

theorem filled_handle_val {g : Call} {ρ : Env} {st : St} {o born : Nat} {A : VF}
    (node : (g.T o).node = true) (has : A.has = .full)
    (loan_mem : loan .node true ∈ A.loans)
    (there : There st ⟨o,[],true,none,born,true⟩) :
    Val' g ρ st (.ref o [] true none born true) A := by
  have hr := root_tells (ρ := ρ) (born := born) node
  have rs : refs (.ref o [] true none born true) = [⟨o,[],true,none,born,true⟩] := refs_ref (by simp)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e; rw [has] at e; cases e
  · intro _ e; cases e
  · intro _ r h; rw [rs] at h; cases List.mem_singleton.mp h
    exact ⟨_,loan_mem,hr⟩
  · intro k h; cases h
  · intro _ r h; rw [rs] at h; cases List.mem_singleton.mp h
    exact ⟨_,loan_mem,hr,fun _ => there⟩

end Ku.Event.Revised
namespace Ku.Cover
open Ku.Base Ku.Judge
set_option autoImplicit true

variable {c : Cx} {g : Call} {ρ : Env} {st st' : St} {a : Base.At} {x : Val} {q : Loan} {L : List Loan} {f f1 f2 : Fact} {tw : Ty} {A : VF} {strong : Bool}

theorem put_cov_node_or_nested (hc : Cov g ρ st f) (W : Wr c g ρ st a x st' q tw) (R : Rely c g ρ) (hq : q ∈ L) (hs : strong = true → L = [q] ∧ q.way = [])
    (hx : Said g ρ st x tw A) (hh : A.has = .full) (h1 : Acts c L (turns g.S.D tw) f f1) (hF : Free c q (turns g.S.D tw) A.loans) (h2 : Sto c L A strong f1 f2) (hK : Kept c q A)
    (nested : a.way ≠ [] ∨ (∃ v, st.read a = .ok v ∧ v ≠ .none) ∨ q.loc = .node) (ha : Aside g ρ st' f2) : Cov g ρ st' f2 := by
  have hx0 := hx.val.good (.inl hh)
  have Y : Lay c g ρ st a x q A := lay R W.way hx0 hK
  have good : ∀ r ∈ refs x, ∃ l ∈ A.loans, Good g ρ st' r l := fun r hr => by
    obtain ⟨l, h3, h4⟩ := hx0 r hr; exact ⟨l, h3, W.good h4 (reft_of (refs_sees W.new hr)) (.inr (hF l h3))⟩
  obtain ⟨k0, _, r0, w1, w2, w3, _, _, w6⟩ := id W.way
  -- of each variable
  have vv : ∀ y, (∀ v, Val' g ρ st v (f.vs.getD y {}) → Val' g ρ st v (f2.vs.getD y {})) ∧ ((f2.vs.getD y {}).has = .full ∨ (f2.vs.getD y {}).has = .maybe → Free c q (turns g.S.D tw) (f2.vs.getD y {}).loans) := by
    intro y
    obtain ⟨s1, s2, s3, s4⟩ := h2.vs y
    refine ⟨fun v h => val_has (by rw [s1]; exact has_self) s2 s3 ((h1.vs y).1.val h), fun e l hl => ?_⟩
    rcases s4 l hl with h | h
    · rw [(h1.vs y).1.1] at h; exact (h1.vs y).2 (by rw [← s1]; exact e) q hq l h
    · exact hF l h
  have only : ∀ {l}, Whole c strong L l → q.loc = l ∧ a.way = k0.way := by
    rintro l ⟨e, _, b, hb, e2, _⟩
    obtain ⟨rfl, e3⟩ := hs e
    cases List.mem_singleton.mp hb
    refine ⟨e2, ?_⟩
    rw [e3] at w6; have := along_len w6
    have : r0 = [] := List.length_eq_zero_iff.mp this.symm
    rw [w3, this, List.append_nil]
  have one : ∀ {y d}, Whole c strong L (.out y d) → d = 1 := by
    rintro y d ⟨_, e, _⟩
    unfold Cx.exact at e; split at e <;> simp_all
  refine W.cov hc ⟨fun y o h => by rw [h2.size, h1.size]; exact hc.size y o h, fun y h => ?_, fun y o hy _ => ⟨(vv y).1, fun e => .inr ((vv y).2 e)⟩, fun y b' hy hb' => ?_, fun y d => ?_, fun y d hd => ?_, fun n => ?_,
    fun y d k hot hk ho hov r hr => ?_, fun hg r hr => ?_, h2.old.trans h1.rest.2.1, fun p hp => ?_, ?_, ha.2, ha.1⟩
  · refine hc.there y ?_
    rcases (h1.vs y).1.2.2 with e | ⟨w, e⟩
    · rw [← e, ← (h2.vs y).1]; exact h
    · rw [(h2.vs y).1, e] at h; simp at h
  · have hv := W.isVar hy
    obtain ⟨b, g1, _, _, g3⟩ := W.back hb'
    rcases g3 with ⟨g3, _⟩ | ⟨_, hli, g3⟩
    · exact absurd rfl g3
    have hvar := h2.var q hq y hv (by rw [h1.size]; exact hc.size y _ hy)
    refine W.val_here ((vv y).1 _ (hc.vars y _ b hy g1 hli)) (fun r hr => mem_reft W.mem g1 hr) g3 (fun e => ?_) (fun e => .inr ((vv y).2 e)) (fun r hr => ?_) fun k hk => ?_
    · have hn : b.val = .none := (hc.vars y _ b hy g1 hli).empty (by
        rcases (h1.vs y).1.2.2 with e' | ⟨w, e'⟩
        · rw [← e', ← (h2.vs y).1]; exact e
        · rw [(h2.vs y).1, e'] at e; simp at e)
      rcases nested with hw | ⟨v,g4,g5⟩ | hn
      · rw [hn] at g3
        cases hway : a.way with
        | nil => exact hw hway
        | cons sel way => rw [hway] at g3; cases sel <;> simp [Val.set] at g3
      · obtain ⟨b1, g6, _, g7⟩ := read_get g4
        rw [g1] at g6; cases g6
        rw [hn] at g7
        cases hw : a.way with
        | nil => rw [hw] at g7; cases g7; exact g5 rfl
        | cons s w => rw [hw] at g7; cases s <;> simp [Val.get, Val.sel, Got.bind] at g7
      · rw [hv] at hn; cases hn
    · obtain ⟨l, g4, g5⟩ := good r hr; exact ⟨l, hvar.1 l g4, g5⟩
    · obtain ⟨g4, g5⟩ := hx.val.codes k hk
      exact ⟨hvar.2 _ g4, fun p hp => by obtain ⟨l, g6, g7⟩ := g5 (fun w e => by rw [hh] at e; cases e) p hp; exact ⟨l, hvar.1 l g6, g7⟩⟩
  · by_cases hw : Whole c strong L (.out y d)
    · left
      rintro hot v' ⟨k, b', e1, e2, e3, e4⟩ r hr
      obtain ⟨o1, o2⟩ := only hw
      have ek : k0 = k := by
        rw [o1] at w1
        rcases w1 with w1 | ⟨_, w1, _⟩
        · exact (W.apart.one y d k0 k hw.2.1 w1 e1).1
        · have := one hw; omega
      subst ek
      obtain ⟨b, g1, _, _, g3⟩ := W.back e2
      rcases g3 with ⟨g3, _⟩ | ⟨_, _, g3⟩
      · exact absurd w2 g3
      rw [o2] at g3
      have hr := get_same g3 e4 hr
      obtain ⟨l, g4, g5⟩ := good r hr
      obtain ⟨u, g6, g7⟩ := h2.out q hq y d o1
      exact ⟨l, .inr ⟨u, by rw [← o1]; exact g6, g7 l g4⟩, g5⟩
    · right
      refine ⟨fun u hu => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨u1, e1, e2, e3⟩ := h1.outs _ u hu
        rcases h2.outs _ u1 e1 with e4 | ⟨u2, e4, e5, e6⟩
        · exact absurd e4 hw
        · refine ⟨u2, e4, fun a ha => e5 a (by rw [e2.1]; exact ha), fun e => ⟨fun w hw => ?_, .inr (e3 (e6 e) q hq)⟩⟩
          rcases e2.2.2 with e7 | ⟨w', e7⟩
          · exact e6 e w (e7.trans hw)
          · exact e6 e w' e7
      · rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw
      · rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw
  · have hw : ¬ Whole c strong L (.out y d) := fun h => by have := one h; omega
    exact ⟨fun h => by rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw⟩
  · by_cases hw : Whole c strong L (.glob n)
    · left
      obtain ⟨o1, o2⟩ := only hw
      rw [o1] at w1; exact ⟨by rw [← w2, w1.1], by rw [o2, w1.2.2.1]⟩
    · right
      exact ⟨fun h => by rw [← h1.rest.1] at h; exact (h2.stale _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.1]; exact (h2.renew _ h).resolve_left hw, fun h => by rw [← h1.rest.2.2.2]; exact (h2.fresh _ h).resolve_left hw⟩
  · obtain ⟨m, g4, g5⟩ := good r hr
    have far : Firm g r ∧ 1 ≤ d ∧ (∃ l, g.firm y (min (d + 1) 3) l ∧ Spot g l r) → ∃ l, (l = loan (.out y (min (d + 1) 3)) true ∨ ∃ u, (Loc.out y d, u) ∈ f2.outs ∧ l ∈ u.loans) ∧ Good g ρ st' r l := by
      rintro ⟨e1, e3, n, e2, e4⟩
      obtain ⟨u, hu⟩ := refs_sees W.new hr
      exact ⟨_, .inl rfl, tells_out (l := loan (.out y (min (d + 1) 3)) true) (.inr ⟨n, e2, by omega, e4, e1⟩) hu rfl (fun h => h), fun _ => g5.2 (.inr e1)⟩
    have still : a.o < g.globs ∨ (g.T a.o).node = true → Firm g r ∧ 1 ≤ d ∧ (∃ l, g.firm y (min (d + 1) 3) l ∧ Spot g l r) := fun h => by
      have ⟨n, i1, i2⟩ := Y.led W.tab h hr; have ⟨j1, j2⟩ := R.shown y d k hk (by rw [ho]; exact h)
      exact ⟨Y.firm W.tab h hr, j1, n, j2 n (by rw [ho]; exact i1), i2⟩
    unfold Kept at hK
    cases e : q.loc with
    | var z =>
      rw [e] at w1
      have := W.apart.alone z k0 e w1 (.out y d) k (.inl hot) (.inl hk) (ho.trans w2.symm); cases this
    | glob n => rw [e] at w1; exact far (still (.inl (by rw [← w2, w1.1]; exact w1.2.1)))
    | node => rw [e] at w1; exact far (still (.inr (by rw [← w2]; exact w1.1)))
    | out y' d' =>
      rw [e] at hK
      by_cases hsame : Loc.out y' d' = .out y d
      · obtain ⟨u, g6, g7⟩ := h2.out q hq y' d' e
        exact ⟨m, .inr ⟨u, by rw [← hsame, ← e]; exact g6, g7 m g4⟩, g5⟩
      · exact far (R.over _ m (hK m g4) q a e (h1.told q hq) W.way y d k hot hk ho hov hsame r g5.1)
    | text => rw [e] at hK; exact hK.elim
    | raw => rw [e] at w1; exact w1.elim
  · obtain ⟨m, _, g5⟩ := good r hr; exact g5.2 (.inr (Y.firm W.tab (.inl hg) hr))
  · rw [h2.flags] at hp
    obtain ⟨e1, e2⟩ := h1.flags p hp
    exact ⟨e1, fun o ho e => e2 q hq p.1 (W.isVar (by rw [ho, e])) rfl⟩
  · rcases h1.asked with e | ⟨e, h5⟩
    · exact .inl (h2.asked.trans e)
    refine .inr ⟨h2.asked.trans e, fun hn p b1 hb1 eo => ?_⟩
    have := hc.asked
    cases hz : f.asked with
    | none => exact hn hz
    | some z =>
      obtain ⟨p', l, V⟩ := z
      rw [hz] at this
      obtain ⟨b2, g1, ⟨l1, g2, g3, k, _, _, g4, g5, _⟩, _⟩ := this
      rw [hb1] at g1; cases g1
      obtain ⟨z, e1, e2⟩ := h5 q hq
      have w1' := w1; rw [e1] at w1'
      have := W.apart.alone z k0 e1 w1' l1.loc k (.inl g3) g4 (g5.trans (eo.trans w2.symm))
      exact e2 _ l V hz (this ▸ g2)

end Ku.Cover
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem mask_sto {c : Cx} {L : List Loan} {A : VF} {s : Bool} {f f' : Fact}
    (h : Sto c L A s f f') (hx : x < f.vs.size) :
    Sto c L A s (mask x f) (mask x f') := by
  have hx' : x < f'.vs.size := by rwa [h.size]
  refine {h with size := ?_,vs := ?_,var := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro y
    by_cases e : y = x
    · subst y
      rw [mask_get_self hx,mask_get_self hx']
      exact ⟨rfl,(h.vs x).2⟩
    · rw [mask_get_other e,mask_get_other e]; exact h.vs y
  · intro q hq y eq hy
    rw [mask_size] at hy
    by_cases e : y = x
    · subst y
      rw [mask_get_self hx']
      exact h.var q hq x eq hy
    · rw [mask_get_other e]; exact h.var q hq y eq hy

theorem mask_fill_free {c : Cx} {L : List Loan} {es : List Nat} {f : Fact}
    (h : Ku.Event.FillFree c L es f) (hx : x < f.vs.size) :
    Ku.Event.FillFree c L es (mask x f) := by
  refine {h with vars := ?_}
  intro y hy
  by_cases e : y = x
  · subst y
    rw [mask_get_self hx] at hy
    rcases hy with he | he <;> cases he
  · rw [mask_get_other e] at hy ⊢
    exact h.vars y hy

/-- The actual store loop for a node fill can preserve the masked facts
without using the old, uninitialized handle as a full value. -/
theorem masked_fill_write {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {a : Base.At} {v : Val} {q : Loan} {x : Nat}
    (hc : Cov g ρ st (mask x w.f)) (hsize : x < w.f.vs.size)
    (hD : g.S.D = c.D) (wr : Wr c g ρ st a v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (node : q.loc = .node)
    (hs : Said g ρ st v r.ty G.v) (hfull : G.v.has = .full)
    (free : Ku.Event.FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c ((Ku.Event.fillStores r G p c) w).2)
    (aside : Aside g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f)) :
    Cov g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f) := by
  obtain ⟨store,kept⟩ := (Ku.Event.fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨val,hhas⟩ := said_fit hD wr.new hs
  exact put_cov_node_or_nested hc wr rely hq (by intro h; cases h)
    val (hhas.trans hfull) (Ku.Event.fill_acts (mask_fill_free free hsize))
    (Free.fit freeV) (mask_sto store hsize) (kept q hq) (.inr (.inr node)) aside

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem node_write_handle {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty} {x : Nat} {u : Val}
    (wr : Wr c g ρ st a v st' q t) (node : q.loc = .node)
    (h : st.var ρ x = .ok u) : st'.var ρ x = .ok u := by
  obtain ⟨o,b,ho,hb,hl,hv⟩ := var_ok ρ st h
  have ne : o ≠ a.o := by
    intro e
    have h := wr.isVar (e ▸ ho)
    rw [node] at h
    cases h
  obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 o b hb
  have live := wr.lasts o b b' hb hb'
  rcases he with ⟨_,eq⟩ | ⟨e,_,_⟩
  · simp [St.var,Env.obj,St.read,St.obj,ho,hb',live.trans hl,eq,hv,bind,Got.bind,Val.get]
  · exact (ne e).elim

/-- E's Lay/Rely/Kept tell the references in the actual new value.
All old references in unchanged objects retain their existing witnesses. -/
theorem node_root_tab {c : Cx} {g : Call} {ρ : Env} {st st' : St} {o : Nat} {v : Val} {q : Loan} {t : Ty} {A : VF}
    (wr : Wr c g ρ st {o := o} v st' q t) (h : Tab c g ρ st)
    (node : (g.T o).node = true) (kind : ∀ n, n < g.globs → (g.T n).node = false)
    (R : Rely c g ρ) (said : Said g ρ st v t A) (full : A.has = .full) (kept : Kept c q A) :
    Tab c g ρ st' := by
  have told := lay R wr.way (said.val.good (.inl full)) kept
  refine {h with globs := ?_,nodes := ?_}
  · intro n u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨e,_,_⟩
    · rw [eq] at hr
      exact h.globs n b0.val ⟨k,b0,hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · obtain ⟨rfl,hn⟩ := hi
      change k = o at e; rw [← e,kind k hn] at node; cases node
  · intro u hu r hr
    obtain ⟨k,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,har,hbl,hv⟩ := wr.back hb
    rcases hv with ⟨_,eq⟩ | ⟨rfl,_,he⟩
    · rw [eq] at hr
      exact h.nodes b0.val ⟨k,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r hr
    · simp only [Val.set,Got.ok.injEq] at he
      rw [← he] at hr
      exact (told.told r hr).2 node

theorem less_mask {f f' : Fact} (h : Less f f') (x : Nat) : Less (mask x f) (mask x f') := by
  refine {h with size := ?_,vs := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro y
    by_cases he : y = x
    · subst y
      by_cases hx : x < f.vs.size
      · have hx' : x < f'.vs.size := by rwa [h.size]
        rw [mask_get_self hx,mask_get_self hx']
        exact ⟨(h.vs x).1,(h.vs x).2.1,.inl rfl⟩
      · have hx' : ¬x < f'.vs.size := by rwa [h.size]
        have h0 : (mask x f).vs.getD x {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hx]
        have h1 : (mask x f').vs.getD x {} = {} := by simp [mask,Array.getD_eq_getD_getElem?,hx']
        rw [h0,h1]; exact LessV.refl
    · rw [mask_get_other he,mask_get_other he]; exact h.vs y

theorem tri_masked_there {c : Cx} {g : Call} {ρ : Env} {st : St} {p : Place} {x : Nat} :
    Tri c (fun w => Cov g ρ st (mask x w.f)) (there p) fun _ w => Cov g ρ st (mask x w.f) := by
  let F : Fact → Prop := fun f => Cov g ρ st (mask x f)
  have hF : ∀ f f', Less f f' → F f → F f' := fun _ _ h hc => (less_mask h x).cov hc
  have rest : ∀ r : Found, Tri c (fun w => F w.f)
      ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r)
      fun _ w => F w.f := fun r => by_seq (reads_f hF) fun _ => tri_pure fun _ h => h
  unfold there
  refine tri_fix (P0 := fun _ => False) (Q0 := fun _ _ => False)
    (tri_bind (Q := fun _ _ => False) (find_f (f := default)).no fun r => (rest r).no)
    (F := F) fun f hc => ?_
  refine tri_bind (find_f (f := f)) fun r => (rest r).pre ?_
  intro w hw
  rw [hw]; exact hc

def pendingPlace (x : Nat) : Place := ⟨.var x,[.to]⟩

theorem pending_place_machine {ρ : Env} {st : St} {x o born : Nat}
    (h : st.var ρ x = .ok (.ref o [] true none born true)) :
    st.place ρ (pendingPlace x) = .ok (⟨o,[],none,none⟩,st) := by
  obtain ⟨d,b,hd,hb,hl,hv⟩ := var_ok ρ st h
  simp [pendingPlace,St.place,Env.obj,hd,St.at_,St.read,St.obj,hb,hl,bind,Got.bind,Val.get,← hv]

theorem pending_place_judge {c : Cx} {w : W} {x : Nat} {t : Ty}
    (ty : handTy c x = .ref t) :
    (find (pendingPlace x) false c w).1.ty = t ∧
    loan .node true ∈ (find (pendingPlace x) false c w).1.at_ ∧
    (∀ l ∈ (find (pendingPlace x) false c w).1.at_, l.loc = .node ∨ l.loc = .raw) := by
  unfold pendingPlace find begun stepsOn
  simp [bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure]
  generalize h0 : usable x c w = w0
  obtain ⟨_,w0⟩ := w0
  simp only
  unfold stepOn
  simp [rootTy,rootLoc,ty,bind,ReaderT.bind,StateT.bind,read,readThe,MonadReaderOf.read,ReaderT.read,
    pure,ReaderT.pure,StateT.pure,deref,Ty.isRef]
  generalize hh : inLoc (.var x) c w0 = z
  obtain ⟨⟨ls,cs⟩,s⟩ := z
  simp only [stepsOn]
  simp only [pure,ReaderT.pure,StateT.pure]
  split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> simp [loan]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem node_fill_free {c : Cx} {L : List Loan} {es : List Nat} {f : Fact}
    (kind : ∀ q ∈ L, q.loc = .node ∨ q.loc = .raw) (asked : f.asked = none) :
    FillFree c L es f := by
  have free : ∀ q ∈ L, ∀ A, Free c q es A := by
    intro q hq A l hl eq ns nr
    rcases kind q hq with e | e
    · rw [eq,e] at ns; exact (ns trivial).elim
    · rw [eq,e] at nr; exact (nr rfl).elim
  refine ⟨fun _ _ q hq => free q hq _,fun _ _ _ _ q hq => free q hq _,?_,.inl asked,fun q hq => .inr (kind q hq)⟩
  intro p hp q hq x eq
  rcases kind q hq with e | e <;> rw [e] at eq <;> cases eq

theorem fill_after {c : Cx} {i : Nat} {w : W} {e : Ev} {x y : Nat}
    (hj : (c.f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (fillPost c (hand x c (reset w i)).2
      (pendingPlace y) (hand x c (reset w i)).1)).2 := by
  unfold judgeAfter reset
  rw [gone,fill_judge hj e.gone]
  unfold fillPost fillFind
  simp only [bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run]
  generalize h0 : hand x c {w with gone := [],ends := false,now := i} = h
  obtain ⟨G,s⟩ := h
  generalize h1 : find (pendingPlace y) false c s = z
  obtain ⟨r,s'⟩ := z
  generalize h2 : fillStores r G (pendingPlace y) c s' = z'
  obtain ⟨_,s''⟩ := z'
  simp only [h1,h2]

def fillH (c : Cx) (i x : Nat) (w : W) : Judge.Got × W := hand x c (reset w i)

def fillP (c : Cx) (i x y : Nat) (w : W) : Found × W := find (pendingPlace y) false c (fillH c i x w).2

def fillW (c : Cx) (i x y : Nat) (w : W) : W :=
  (fillStores (fillP c i x y w).1 (fillH c i x w).1 (pendingPlace y) c (fillP c i x y w).2).2

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem went_mask {f f' : Fact} {x y : Nat} (h : Went x f f') (ne : x ≠ y)
    (hy : y < f.vs.size) : Went x (mask y f) (mask y f') := by
  have hy' : y < f'.vs.size := by rwa [h.size]
  refine {h with size := ?_,vs := ?_,it := ?_}
  · rw [mask_size,mask_size,h.size]
  · intro z hz
    by_cases e : z = y
    · subst z
      rw [mask_get_self hy,mask_get_self hy']
      refine ⟨⟨(h.vs y hz).1.1,(h.vs y hz).1.2.1,.inl rfl⟩,?_⟩
      intro e; rcases e with e | e <;> cases e
    · rw [mask_get_other e,mask_get_other e]; exact h.vs z hz
  · rw [mask_get_other ne]; exact h.it

structure MaskMoveRule (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W) (x y : Nat) : Prop where
  lone : ∀ o, ρ.lookup x = some o → Lone g ρ x o
  arena : ∀ o, ρ.lookup x = some o → NoArenaAt st o
  off : Off x (hand x c w).1.v.loans
  aside : ∀ o s, ρ.lookup x = some o → st.write {o := o} .none = .ok s →
    Aside g ρ s (mask y (hand x c w).2.f)

theorem fill_stores_more {c : Cx} {r : Found} {G : Judge.Got} {p : Place} {w : W}
    (ok : Ok c (fillStores r G p c w).2) :
    (fillStores r G p c w).2.f.more = w.f.more := by
  have h : Tri c (fun s => s.f.more = w.f.more) (fillStores r G p) fun _ s => s.f.more = w.f.more := by
    unfold fillStores
    have store : Tri c (fun s => s.f.more = w.f.more)
        (forIn r.at_ PUnit.unit fun a _ => do store a G r.ty true false; pure (.yield PUnit.unit))
        fun _ s => s.f.more = w.f.more := by
      apply (tri_for (I := fun (_ : PUnit) s => s.f.more = w.f.more))
      intro a _ u
      exact by_seq tri_store_more fun _ => tri_pure fun _ h => h
    refine by_seq store fun _ => ?_
    cases p.root
    · exact tri_upd fun _ h => h
    · exact tri_pure fun _ h => h
  exact h.spec w rfl ok

theorem fill_after_general {c : Cx} {i : Nat} {w : W} {e : Ev} {x : Nat} {p : Place}
    (hj : (c.f.evs.getD i default).what = .fill p x)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) :
    judgeAfter c i w = (cleanJ e.gone c (fillPost c (hand x c (reset w i)).2
      p (hand x c (reset w i)).1)).2 := by
  unfold judgeAfter reset
  rw [gone,fill_judge hj e.gone]
  unfold fillPost fillFind
  simp only [bind,ReaderT.bind,StateT.bind,ReaderT.run,StateT.run]
  generalize h0 : hand x c {w with gone := [],ends := false,now := i} = h
  obtain ⟨G,s⟩ := h
  generalize h1 : find p false c s = z
  obtain ⟨r,s'⟩ := z
  generalize h2 : fillStores r G p c s' = z'
  obtain ⟨_,s''⟩ := z'
  simp only [h1,h2]

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem fill_nested_write_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {r : Found} {p : Place}
    {G : Judge.Got} {v u : Val} {a : Base.At} {q : Loan}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (read : st.read a = .ok u) (nested : a.way ≠ [])
    (ty : tyAt g.S.D (g.T a.o).ty a.way = some r.ty)
    (fit : Fits g.S false g.T v r.ty) (way : Way g ρ q false a.o a.way)
    (apart : Apart c g ρ q (turns g.S.D r.ty))
    (node : (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (rely : Rely c g ρ) (hq : q ∈ r.at_)
    (said : Said g ρ st v r.ty G.v) (full : G.v.has = .full)
    (free : FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c (fillStores r G p c w).2)
    (aside : ∀ s, st.write a v = .ok s → Aside g ρ s (fillStores r G p c w).2.f)
    (more : w.f.more = none) :
    ∃ s, st.write a v = .ok s ∧ AtCore c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s d := by
  obtain ⟨s,hw,wr⟩ := Ku.Event.nested_write_wr read nested live.fine.mem ty fit way at_.tab apart node
  have cov := fill_write_cov at_.cov at_.typ.D wr rely hq said full free freeV nested ok (aside s hw)
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit said
  have typed := nested_write_typed at_.typ.typed live.fine.mem nested ty fit hw
  have typ := nested_write_typ_core wr at_.typ typed nested
  have tab := nested_write_tab wr at_.tab rely fitted (hhas.trans full) (kept q hq)
  have live' := live.write_core at_ (live.fine.write ty (fits_relax fit) hw) hw (fun _ _ he => (nested he).elim)
  exact ⟨s,hw,⟨cov,typ,tab,More.none ((fill_stores_more ok).trans more)⟩,live'⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem fill_nested_place_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {v : Val} {G : Judge.Got}
    {p : Place} {t : Ty}
    (at_ : AtCore c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false) (readReady : FindReady c g ρ st w.f p)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (said : Said g ρ st v t G.v) (fit : Fits g.S false g.T v t) (full : G.v.has = .full)
    (okFind : Ok c (fillFind c w p).2)
    (okStores : Ok c (fillPost c w p G))
    (nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f)
    (apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t))
    (freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans)
    (node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r)
    (aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f)
    (more : w.f.more = none) :
    Safe ((st.place ρ p).bind fun (a,s) => s.write a v) fun s =>
      AtCore c g ρ s (fillPost c w p G).f ∧ Live S g k ρ s d := by
  obtain ⟨hfact,hfind⟩ := (tri_find_core_ready at_.tab at_.typ at_.cov ty readReady rootFull).spec w rfl okFind
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop,Got.bind,Safe]
  · rcases hfound with found | ⟨hfalse,_⟩
    · obtain ⟨u,hu,_,hty⟩ := found.here
      obtain ⟨q,hq,way⟩ := found.loan
      have aty := here_ty found.here
      have rty := found.ty
      have hat : AtCore c g ρ s (fillFind c w p).2.f := hfact.symm ▸ at_.same hs
      have hm : (fillFind c w p).2.f.more = none := by rw [show (fillFind c w p).2.f = w.f from hfact]; exact more
      obtain ⟨s',hw,after,later⟩ := fill_nested_write_core
        (w := (fillFind c w p).2) (r := (fillFind c w p).1) (p := p)
        hat (live.same hs) hu (nested a s he) (rty.symm ▸ aty)
        (rty.symm ▸ fit) way (rty.symm ▸ apart q hq) (node a s he)
        rely hq (rty.symm ▸ Ku.Event.same_said hs said) full (rty.symm ▸ free)
        (rty.symm ▸ freeV q hq) okStores (aside a s · he) hm
      rw [he,Got.bind]
      dsimp only
      rw [hw]
      exact ⟨after,later⟩
    · cases hfalse

structure FillNestedCoreSide (c : Cx) (g : Call) (ρ : Env) (st : St) (w : W)
    (p : Place) (t : Ty) (G : Judge.Got) (v : Val) : Prop where
  readReady : FindReady c g ρ st w.f p
  rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full
  nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ []
  rely : Rely c g ρ
  free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f
  apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t)
  freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans
  node : ∀ a s, st.place ρ p = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r
  aside : ∀ a s s', st.place ρ p = .ok (a,s) → s.write a v = .ok s' → Aside g ρ s' (fillPost c w p G).f
  more : w.f.more = none

theorem event_fill_nested_core {M : Form} {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill p x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → HandMoveRule (M.cx k) g ρ st (reset w i) x)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (ty : ReadType (M.cx k) g ρ p (handTy (M.cx k) x) false)
    (okFind : Ok (M.cx k) (fillFind (M.cx k) (fillH (M.cx k) i x w).2 p).2)
    (okStores : Ok (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1))
    (side : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
      AtCore (M.cx k) g ρ s (fillH (M.cx k) i x w).2.f → Live M.S g k ρ s (M.dead k i) →
      FillNestedCoreSide (M.cx k) g ρ s (fillH (M.cx k) i x w).2 p (handTy (M.cx k) x) (fillH (M.cx k) i x w).1 v)
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1)).2)
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s
      (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule (M.cx k) ρ e (judgeAfter (M.cx k) i w).f)
    (selected : CoreSelectedRule (M.cx k) i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [fill_machine hf he hw]
  refine Safe.bind (hand_live_core (w := reset w i) h live agree okHand move) fun (v,s) hh ⟨ha,hl,hs,hfull,hfit,_⟩ => ?_
  let ss := side v s hh ha hl
  have wr := fill_nested_place_core ha hl ty ss.readReady ss.rootFull hs hfit hfull okFind okStores ss.nested
    ss.rely ss.free ss.apart ss.freeV ss.node ss.aside ss.more
  have eq := fill_after_general (w := w) hj gone
  dsimp only
  exact Ku.Event.Safe.bind_then_pair
    (r := s.place ρ p) (f := fun a s => s.write a v) (g := fun s => doneE rest k e s ρ)
    (P := fun s => AtCore (M.cx k) g ρ s (fillPost (M.cx k) (fillH (M.cx k) i x w).2 p (fillH (M.cx k) i x w).1).f ∧ Live M.S g k ρ s (M.dead k i))
    wr fun s' ⟨ha',hl'⟩ =>
    done_core_live_dead (Grown.refl g) ha' hl' okClean (clean s') (congrArg W.f eq).symm dead guard selected edge
      (by intro q hn; rw [hw] at hn; cases hn)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem masked_hand_meta_cov_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y)
    (ok : Ok c (handMeta c w x).2) :
    Cov g ρ st (mask y (handMeta c w x).2.f) ∧
      (handMeta c w x).1 = (if handMetaNeeded c x then
        (((handMeta c w x).2.f.vs.getD x {}).loans,
         ((handMeta c w x).2.f.vs.getD x {}).codes) else ([],[])) ∧
      (handMetaNeeded c x = true → ((handMeta c w x).2.f.vs.getD x {}).has = .full) := by
  have ok' : Ok c (handRead c w x) := by
    unfold handMeta at ok
    split at ok
    · exact (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x)).mono _ ok
    · exact ok
  have hc := (tri_masked_there (c := c) (g := g) (ρ := ρ) (st := st) (p := ⟨.var x,[]⟩) (x := y)).spec w h.at_.cov ok'
  by_cases hm : handMetaNeeded c x = true
  · have ht := (tri_inLoc_var (c := c) (f := (handRead c w x).f) (x := x))
    have okm : Ok c ((inLoc (.var x) c) (handRead c w x)).2 := by
      simpa only [handMeta,hm,ite_true] using ok
    obtain ⟨hfact,hpair,hfull⟩ := ht.spec _ rfl okm
    simp only [handMeta,hm,ite_true]
    rw [hfact,hpair]
    exact ⟨hc,rfl,fun _ => hfull⟩
  · have hm' : handMetaNeeded c x = false := by simpa using hm
    simp only [handMeta,hm',Bool.false_eq_true,ite_false]
    exact ⟨hc,trivial,fun h => h.elim⟩

theorem masked_hand_copy_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = false)
    (ok : Ok c (hand x c w).2)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    ∃ v, st.hand ρ x false = .ok (v,st) ∧ PendingCore c g ρ st (hand x c w).2.f y ∧
      Said g ρ st v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.at_.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := masked_hand_meta_cov_core h (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  rw [mask_get_other ne] at hval
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.at_.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.at_.typ.D hf hraw
  have howned := plain_no_owned hf (by rw [h.at_.typ.D]; exact ho)
  have he : (hand x c w).2 = (handMeta c w x).2 := by rw [hand_state_eq,ho]; rfl
  have hm := hand_more_fact ok
  rw [ho] at hm
  refine ⟨b.val,hand_copy hr hne (by simp [howned]),⟨⟨by rw [he]; exact hc,h.at_.typ,h.at_.tab,fun p hp => h.at_.more p (hm.symm.trans hp)⟩,h.pending,pendingFull⟩,?_,?_,hf⟩
  · rw [hand_value_eq]; exact hsaid
  · rw [hand_value_eq,hhas]; rfl

theorem masked_hand_move_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} (h : PendingCore c g ρ st w.f y) (live : Live S g k ρ st dead)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (handTy c x) = true)
    (ok : Ok c (hand x c w).2)
    (rule : MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x true) fun (v,s) =>
      PendingCore c g ρ s (hand x c w).2.f y ∧ Live S g k ρ s dead ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  have hf0 : ((mask y w.f).vs.getD x {}).has = .full := by rwa [mask_get_other ne]
  obtain ⟨o,b,hl,hb,hlive,hr,hne,_⟩ := hand_source h.at_.cov hf0
  have hf : Fits g.S false g.T b.val (handTy c x) := by
    rcases h.at_.typ.typed.fits o b hb with e | e
    · exact (hne e).elim
    · rw [(h.at_.typ.vars x o hl).1] at e; exact e
  obtain ⟨hc,hpair,hfull⟩ := masked_hand_meta_cov_core h (handMeta_ok ok)
  have hval := hc.vars x o b hl hb hlive
  rw [mask_get_other ne] at hval
  have hraw : Said g ρ st b.val (handTy c x) (handRawGot c w x).v := by
    change Said g ρ st b.val (handTy c x)
      (handRawVF c x (handMeta c w x).1.1 (handMeta c w x).1.2)
    rw [hpair]
    exact hand_raw_said h.at_.typ.D hf hval hfull hne
  obtain ⟨hsaid,hhas⟩ := said_fit h.at_.typ.D hf hraw
  have said : Said g ρ st b.val (handTy c x) (hand x c w).1.v := by rw [hand_value_eq]; exact hsaid
  have full' : (hand x c w).1.v.has = .full := by rw [hand_value_eq,hhas]; rfl
  have he : (hand x c w).2 = (moveOut x false c (handMeta c w x).2).2 := by
    rw [hand_state_eq,ho]; rfl
  obtain ⟨s,hw,hh⟩ := hand_write hl hb hlive hne (.inr rfl : b.val.owned.isEmpty = false ∨ true = true)
  have ok' : Ok c ((moveOut x false c) (handMeta c w x).2).2 := by rwa [← he]
  have hj := (tri_moveOut (c := c) (f := (handMeta c w x).2.f)
    (H := (handMeta c w x).2.held) (x := x) (over := false)).spec _ ⟨rfl,rfl⟩ ok'
  have ysize : y < (handMeta c w x).2.f.vs.size := by
    obtain ⟨d,b,born,he,hb,hl,_,_⟩ := h.pending.node
    obtain ⟨z,b0,hz,hb0,hl0,_⟩ := var_ok ρ st he
    rw [← mask_size y (handMeta c w x).2.f]
    exact hc.size y z hz
  have last := hand_write_lasts hw (rule.arena o hl)
  have left := write_left hw last
  have cov : Cov g ρ s (mask y (hand x c w).2.f) := by
    rw [he]
    exact gone_cov hc left (rule.lone o hl) h.at_.tab (went_mask hj.1 ne ysize)
      (by rw [← he]; exact rule.aside o s hl hw)
  have ⟨typ,tab⟩ := move_typ_tab_core h.at_.typ h.at_.tab live.fine.mem hl (live.local_bound hl) hw last
  have fine := live.fine.write (live.fine.var_ty hl) (.none rfl) hw
  have live' := live.write_core h.at_ fine hw (fun _ _ _ => scalar_ready_none _)
  obtain ⟨d,b0,born,hv,hb0,hl0,hv0,ha0⟩ := h.pending.node
  have dne : d ≠ o := by
    intro eq
    have node := (live.fine.mem.node d b0 hb0).mpr ha0
    rw [eq,(h.at_.typ.vars x o hl).2] at node; cases node
  have hp : Pending ρ s y := ⟨⟨d,b0,born,by rw [left.var (rule.lone o hl) (Ne.symm ne)]; exact hv,
    by rw [left.else_ dne]; exact hb0,hl0,hv0,ha0⟩⟩
  obtain ⟨d',born',hv',base⟩ := fresh
  have pf : PendingFresh g ρ s y := ⟨d',born',by rw [left.var (rule.lone o hl) (Ne.symm ne)]; exact hv',base⟩
  rw [hh]
  have hm := hand_more_fact ok
  rw [ho] at hm
  exact ⟨⟨⟨cov,typ,tab,More.none hm⟩,hp,pendingFull⟩,live',pf,said_after_move said left (rule.lone o hl) h.at_.tab rule.off,full',hf⟩

theorem masked_hand_live_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {w : W}
    {x y : Nat} {own : Bool} (h : PendingCore c g ρ st w.f y) (live : Live S g k ρ st dead)
    (fresh : PendingFresh g ρ st y)
    (ne : x ≠ y) (full : (w.f.vs.getD x {}).has = .full)
    (agree : own = c.D.own (handTy c x))
    (ok : Ok c (hand x c w).2)
    (rule : own = true → MaskMoveRule c g ρ st w x y)
    (pendingFull : (((hand x c w).2.f).vs.getD y {}).has = .full) :
    Safe (st.hand ρ x own) fun (v,s) =>
      PendingCore c g ρ s (hand x c w).2.f y ∧ Live S g k ρ s dead ∧ PendingFresh g ρ s y ∧
      Said g ρ s v (handTy c x) (hand x c w).1.v ∧ (hand x c w).1.v.has = .full ∧
      Fits g.S false g.T v (handTy c x) := by
  cases own with
  | false =>
    obtain ⟨v,he,hp,said,full,fit⟩ := masked_hand_copy_core h ne full agree.symm ok pendingFull
    rw [he]
    exact ⟨hp,live,fresh,said,full,fit⟩
  | true => exact masked_hand_move_core h live fresh ne full agree.symm ok (rule rfl) pendingFull

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2000000

theorem unmask_filled_core {c : Cx} {g : Call} {ρ : Env} {st : St} {f : Fact} {x o born : Nat} {v : Val}
    (h : AtCore c g ρ st (mask x f))
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (node : (g.T o).node = true)
    (has : (f.vs.getD x {}).has = .full)
    (loan_mem : loan .node true ∈ (f.vs.getD x {}).loans)
    (read : st.read {o := o} = .ok v) (full : v ≠ .none)
    (children : ∀ r ∈ refs v, There st r) : AtCore c g ρ st f := by
  have here := filled_there (born := born) read full children
  have val := filled_handle_val (ρ := ρ) node has loan_mem here
  obtain ⟨dest,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  refine ⟨unmask_cov h.cov (fun _ => ⟨dest,b,hd,hb,hl⟩) ?_,h.typ,h.tab,h.more⟩
  intro dest' b' hd' hb' hl'
  rw [hd] at hd'; cases hd'
  rw [hb] at hb'; cases hb'
  rw [← hv]; exact val

theorem fill_node_unmask_core {c : Cx} {g : Call} {ρ : Env} {st st' : St}
    {w : W} {r : Found} {p : Place} {G : Ku.Judge.Got}
    {v : Val} {q : Loan} {x o born : Nat}
    (hc : PendingCore c g ρ st w.f x) (hsize : x < w.f.vs.size)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (hD : g.S.D = c.D) (wr : Wr c g ρ st {o := o} v st' q r.ty)
    (rely : Rely c g ρ) (hq : q ∈ r.at_) (node : q.loc = .node)
    (kind : (g.T o).node = true)
    (hs : Said g ρ st v r.ty G.v) (hfull : G.v.has = .full)
    (free : Ku.Event.FillFree c r.at_ (turns g.S.D r.ty) w.f)
    (freeV : Free c q (turns g.S.D r.ty) G.v.loans)
    (ok : Ok c ((Ku.Event.fillStores r G p c) w).2)
    (aside : Aside g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f))
    (typ : TypCore c g ρ st') (tab : Tab c g ρ st')
    (more : More g ρ st' (mask x ((Ku.Event.fillStores r G p c) w).2.f))
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans) :
    AtCore c g ρ st' ((Ku.Event.fillStores r G p c) w).2.f := by
  obtain ⟨o',b,born',he,hb,hl,_,_⟩ := hc.pending.node
  rw [handle] at he
  cases he
  have cov := masked_fill_write hc.at_.cov hsize hD wr rely hq node hs hfull free freeV ok aside
  obtain ⟨store,_⟩ := (Ku.Event.fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  have read := Ku.Event.write_root_read wr.ok wr.lasts ⟨b,hb,hl⟩
  have nonempty := hs.val.full hfull
  have newHandle := node_write_handle wr node handle
  have children : ∀ r ∈ refs v, There st' r := by
    intro r hr
    obtain ⟨there,firm⟩ := wr.node kind r hr
    exact wr.there there (reft_of (refs_sees wr.new hr)) (safe_plain firm.2)
  exact unmask_filled_core ⟨cov,typ,tab,more⟩ newHandle kind
    ((store.vs x).1.trans hc.full) ((store.vs x).2.1 _ loan_mem) read nonempty children

theorem fill_root_core {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St}
    {w : W} {r : Found} {p : Place} {G : Judge.Got}
    {v : Val} {x o born : Nat}
    (h : PendingCore c g ρ st w.f x) (live : Live S g k ρ st dead)
    (handle : st.var ρ x = .ok (.ref o [] true none born true))
    (base : g.start ≤ o) (hsize : x < w.f.vs.size)
    (ty : (g.T o).ty = r.ty)
    (fit : Fits g.S false g.T v r.ty)
    (said : Said g ρ st v r.ty G.v) (full : G.v.has = .full)
    (hq : loan .node true ∈ r.at_)
    (kindLoans : ∀ q ∈ r.at_, q.loc = .node ∨ q.loc = .raw)
    (asked : w.f.asked = none)
    (rely : Rely c g ρ) (apart : Apart c g ρ (loan .node true) (turns g.S.D r.ty))
    (noArena : NoArenaAt st o)
    (ok : Ok c (fillStores r G p c w).2)
    (loan_mem : loan .node true ∈ (w.f.vs.getD x {}).loans)
    (aside : ∀ s, st.write {o := o} v = .ok s →
      Aside g ρ s (mask x (fillStores r G p c w).2.f)) :
    Safe (st.write {o := o} v) fun s =>
      AtCore c g ρ s (fillStores r G p c w).2.f ∧ Live S g k ρ s dead := by
  obtain ⟨o',b,born',eq,hb,hl,hv,ha⟩ := h.pending.node
  rw [handle] at eq; cases eq
  have kind : (g.T o).node = true := (live.fine.mem.node o b hb).mpr ha
  have read : st.read {o := o} = .ok .none := by
    simp [St.read,St.obj,hb,hl,hv,bind,Got.bind,Val.get]
  obtain ⟨s,write⟩ := read_write_exists read v
  have way : Way g ρ (loan .node true) false o [] := (root_tells (ρ := ρ) (born := born) kind).1
  obtain ⟨store,kept⟩ := (fill_store_tri (c := c) (r := r) (got := G) (p := p) (f := w.f)).spec w rfl ok
  obtain ⟨fitted,hhas⟩ := said_fit h.at_.typ.D fit said
  have lay_ := lay (a := {o := o}) rely way (fitted.val.good (.inl (hhas.trans full))) (kept _ hq)
  have wr : Wr c g ρ st {o := o} v s (loan .node true) r.ty :=
    ⟨live.fine.mem,write,whole_write_lasts write noArena,by simpa [tyAt] using ty,fit,way,h.at_.tab,apart,
      lay_.node h.at_.tab⟩
  have free : Free c (loan .node true) (turns g.S.D r.ty) G.v.loans := by
    intro l hl eq ns nr; rw [eq] at ns; exact (ns trivial).elim
  have typ := root_write_typ_core wr h.at_.typ rfl
  have tab := node_root_tab wr h.at_.tab kind h.at_.typ.globs rely fitted (hhas.trans full) (kept _ hq)
  have keep : (mask x (fillStores r G p c w).2.f).more = (mask x w.f).more :=
    fill_stores_more ok
  have more := More.write_empty_root h.at_.more live.fine.mem.size.symm read write wr.lasts (.inl keep)
  have cov := fill_node_unmask_core h hsize handle h.at_.typ.D wr rely hq rfl kind said full
    (node_fill_free kindLoans asked) free ok (aside s write) typ tab more loan_mem
  have fine' := live.fine.write wr.ty (fits_relax fit) write
  have live' := live.write_core h.at_ fine' write (fun y ho _ _ => by have hn := (h.at_.typ.vars y o ho).2; rw [kind] at hn; cases hn)
  rw [write]
  exact ⟨cov,live'⟩

theorem handle_type_core {c : Cx} {g : Call} {ρ : Env} {st : St} {x o born : Nat} {t : Ty}
    (h : TypCore c g ρ st) (ty : handTy c x = .ref t)
    (handle : st.var ρ x = .ok (.ref o [] true none born true)) :
    (g.T o).ty = t := by
  obtain ⟨d,b,hd,hb,hl,hv⟩ := var_ok ρ st handle
  have hfit := h.typed.fits d b hb
  change c.f.types.getD x .void = .ref t at ty
  rw [← hv,(h.vars x d hd).1,ty] at hfit
  rcases hfit with he | hfit
  · cases he
  · cases hfit with
    | shared _ ht _ => exact ht

theorem normal_done_core_any_dead {M : MaskForm} {rest : Rest} {k i : Nat} {e : Ev}
    {g : Call} {ρ : Env} {st : St} {w mid : W} {d : List Nat}
    (h : AtCore (M.cx k) g ρ st mid.f) (live : Live M.S g k ρ st d)
    (eq : judgeAfter (M.cx k) i w = (cleanJ e.gone (M.cx k) mid).2)
    (ok : Ok (M.cx k) ((cleanJ e.gone (M.cx k) mid).2))
    (clean : CoreCleanRule M.S (M.cx k) k rest g ρ st mid e.gone d)
    (dead : DeadEdges M.toForm k e d)
    (hb : e.by_ = .any) (hj : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ t ∈ e.to, M.pending k t = none)
    (edge : MaskCoreEdgeRule M rest k i w g ρ)
    (notTag : ∀ p, e.what ≠ .tag p) :
    Safe (doneE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  unfold doneE
  refine Safe.bind (clean h live ok) fun (_,s) _ ⟨g',grow,hp,hl⟩ => ?_
  rw [on_pick notTag]
  simp only [pick,hb]
  refine Safe.bind (pickAny_safe e s) fun (j,s') _ hs => ?_
  unfold goE
  split
  · rename_i t hm
    have mem : (t,(judgeAfter (M.cx k) i w).f) ∈ (goes (M.cx k) i w).2 := by
      rw [goes_any hj ends,ht]
      exact List.mem_map.mpr ⟨t,List.mem_of_getElem? hm,rfl⟩
    refine edge g' s' t _ grow mem ?_
    rw [plan t (List.mem_of_getElem? hm),eq]
    exact ⟨hp.same hs,(hl.same hs).weaken (dead t (List.mem_of_getElem? hm)),by intro x e; cases e⟩
  · trivial

theorem event_fill_node_core {M : MaskForm} {pr : Prog} {rest : Rest} {fuel k i x y : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W} {t : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill (pendingPlace y) x)
    (hj : ((M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : PendingCore (M.cx k) g ρ st w.f y) (live : Live M.S g k ρ st (M.dead k i))
    (fresh : PendingFresh g ρ st y) (ne : x ≠ y)
    (sourceFull : (w.f.vs.getD x {}).has = .full)
    (targetTy : handTy (M.cx k) y = .ref t) (sourceTy : handTy (M.cx k) x = t)
    (agree : pr.solo k x = (M.cx k).D.own (handTy (M.cx k) x))
    (move : pr.solo k x = true → MaskMoveRule (M.cx k) g ρ st (reset w i) x y)
    (okHand : Ok (M.cx k) (fillH (M.cx k) i x w).2)
    (okFind : Ok (M.cx k) (fillP (M.cx k) i x y w).2)
    (okStore : Ok (M.cx k) (fillW (M.cx k) i x y w))
    (pendingFull : ((fillH (M.cx k) i x w).2.f.vs.getD y {}).has = .full)
    (loan_mem : loan .node true ∈ ((fillP (M.cx k) i x y w).2.f.vs.getD y {}).loans)
    (asked : (fillP (M.cx k) i x y w).2.f.asked = none)
    (rely : Rely (M.cx k) g ρ)
    (apart : Apart (M.cx k) g ρ (loan .node true) (turns g.S.D t))
    (noArena : ∀ o born v s0, st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt s0 o)
    (aside : ∀ o born v s0 s, s0.var ρ y = .ok (.ref o [] true none born true) →
      st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.write {o := o} v = .ok s →
      Aside g ρ s (mask y (fillW (M.cx k) i x y w).f))
    (okClean : Ok (M.cx k) ((cleanJ e.gone (M.cx k) (fillW (M.cx k) i x y w)).2))
    (clean : ∀ s, CoreCleanRule M.S (M.cx k) k rest g ρ s (fillW (M.cx k) i x y w) e.gone (M.dead k i))
    (dead : DeadEdges M.toForm k e (M.dead k i))
    (hb : e.by_ = .any) (hjb : ((M.cx k).f.evs.getD i default).by_ = .any)
    (ht : ((M.cx k).f.evs.getD i default).to = e.to)
    (ends : (judgeAfter (M.cx k) i w).ends = false)
    (plan : ∀ u ∈ e.to, M.pending k u = none)
    (edge : MaskCoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest fuel (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  have handSafe := masked_hand_live_core (w := reset w i) h live fresh ne sourceFull agree okHand move pendingFull
  rw [fill_machine hf he hw]
  refine Safe.bind handSafe fun (v,s0) hhand ⟨hp,live0,fresh0,said,full,fit⟩ => ?_
  obtain ⟨o,born,handle,base⟩ := fresh0
  have feq : (fillP (M.cx k) i x y w).2.f = (fillH (M.cx k) i x w).2.f :=
    (find_f (c := M.cx k) (f := (fillH (M.cx k) i x w).2.f) (p := pendingPlace y)).spec _ rfl okFind
  have hp' : PendingCore (M.cx k) g ρ s0 (fillP (M.cx k) i x y w).2.f y := feq.symm ▸ hp
  have ⟨rty,hq,kind⟩ := pending_place_judge (w := (fillH (M.cx k) i x w).2) targetTy
  have hty := handle_type_core hp.at_.typ targetTy handle
  have hy : y < (fillP (M.cx k) i x y w).2.f.vs.size := by
    obtain ⟨d,b,hd,hb,hl,_⟩ := var_ok ρ s0 handle
    rw [← mask_size y (fillP (M.cx k) i x y w).2.f]
    exact hp'.at_.cov.size y d hd
  have rty' : (fillP (M.cx k) i x y w).1.ty = t := rty
  rw [sourceTy,← rty'] at fit said
  rw [← rty'] at apart
  have hty' : (g.T o).ty = (fillP (M.cx k) i x y w).1.ty := hty.trans rty'.symm
  have wa : ∀ s, s0.write {o := o} v = .ok s → Aside g ρ s (mask y (fillW (M.cx k) i x y w).f) :=
    fun s hw => aside o born v s0 s handle hhand hw
  have write : Safe (s0.write {o := o} v) fun s => AtCore (M.cx k) g ρ s (fillW (M.cx k) i x y w).f ∧ Live M.S g k ρ s (M.dead k i) := by
    exact fill_root_core (c := M.cx k) (g := g) (k := k) (ρ := ρ) (st := s0)
      (w := (fillP (M.cx k) i x y w).2) (r := (fillP (M.cx k) i x y w).1)
      (p := pendingPlace y) (G := (fillH (M.cx k) i x w).1) (v := v) (x := y) (o := o) (born := born)
      hp' live0 handle base hy hty' fit said full hq kind asked rely apart (noArena o born v s0 hhand handle) okStore loan_mem wa
  change Safe ((s0.place ρ (pendingPlace y)).bind (fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ))) _
  rw [show s0.place ρ (pendingPlace y) = .ok (⟨o,[],none,none⟩,s0) from pending_place_machine handle]
  simp only [Got.bind]
  change Safe ((s0.write {o := o} v).bind (fun s => doneE rest k e s ρ)) _
  refine Safe.bind write fun s _ ⟨ha,hl⟩ => ?_
  exact normal_done_core_any_dead ha hl (fill_after hj gone) okClean (clean s) dead hb hjb ht ends plan edge
    (by intro p hp; rw [hw] at hp; cases hp)

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure NestedFillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  p : Place
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = none
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .fill p x
  hj : ((B.M.cx k).f.evs.getD i default).what = .fill p x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → HandMoveRule (B.M.cx k) g ρ st (reset w i) x
  okHand : Ok (B.M.cx k) (fillH (B.M.cx k) i x w).2
  ty : ReadType (B.M.cx k) g ρ p (handTy (B.M.cx k) x) false
  okFind : Ok (B.M.cx k) (fillFind (B.M.cx k) (fillH (B.M.cx k) i x w).2 p).2
  okStores : Ok (B.M.cx k) (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1)
  side : ∀ v s, st.hand ρ x (pr.solo k x) = .ok (v,s) →
        AtCore (B.M.cx k) g ρ s (fillH (B.M.cx k) i x w).2.f → Live B.M.S g k ρ s (B.M.dead k i) →
        FillNestedCoreSide (B.M.cx k) g ρ s (fillH (B.M.cx k) i x w).2 p (handTy (B.M.cx k) x) (fillH (B.M.cx k) i x w).1 v
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1)).2
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s
        (fillPost (B.M.cx k) (fillH (B.M.cx k) i x w).2 p (fillH (B.M.cx k) i x w).1) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  guard : CoreGuardRule (B.M.cx k) ρ e (judgeAfter (B.M.cx k) i w).f
  selected : CoreSelectedRule (B.M.cx k) i w ρ e
  facts : MaskEdgeFacts B.M k i w
  next : ∀ t f, (t,f) ∈ (goes (B.M.cx k) i w).2 → B.M.pending k t = none

theorem nestedFill_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : NestedFillSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_core_edge ih ent scope site.facts site.next (g := g) (ρ := ρ)
  exact event_fill_nested_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.agree site.move site.okHand site.ty site.okFind site.okStores site.side site.okClean site.clean site.dead site.guard site.selected edge

structure PendingFillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) where
  fn : Fun
  e : Ev
  x : Nat
  y : Nat
  t : Ty
  fact : w.f = B.M.F k i
  pending : B.M.pending k i = some y
  hf : pr.funs[k]? = some fn
  he : fn.evs[i]? = some e
  hw : e.what = .fill (pendingPlace y) x
  hj : ((B.M.cx k).f.evs.getD i default).what = .fill (pendingPlace y) x
  gone : (B.M.cx k).f.gone.map (·.getD i []) = some e.gone
  ne : x ≠ y
  sourceFull : (w.f.vs.getD x {}).has = .full
  targetTy : handTy (B.M.cx k) y = .ref t
  sourceTy : handTy (B.M.cx k) x = t
  agree : pr.solo k x = (B.M.cx k).D.own (handTy (B.M.cx k) x)
  move : pr.solo k x = true → MaskMoveRule (B.M.cx k) g ρ st (reset w i) x y
  okHand : Ok (B.M.cx k) (fillH (B.M.cx k) i x w).2
  okFind : Ok (B.M.cx k) (fillP (B.M.cx k) i x y w).2
  okStore : Ok (B.M.cx k) (fillW (B.M.cx k) i x y w)
  pendingFull : ((fillH (B.M.cx k) i x w).2.f.vs.getD y {}).has = .full
  loan_mem : loan .node true ∈ ((fillP (B.M.cx k) i x y w).2.f.vs.getD y {}).loans
  asked : (fillP (B.M.cx k) i x y w).2.f.asked = none
  rely : Rely (B.M.cx k) g ρ
  apart : Apart (B.M.cx k) g ρ (loan .node true) (turns g.S.D t)
  noArena : ∀ o born v s0, st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.var ρ y = .ok (.ref o [] true none born true) → NoArenaAt s0 o
  aside : ∀ o born v s0 s, s0.var ρ y = .ok (.ref o [] true none born true) →
        st.hand ρ x (pr.solo k x) = .ok (v,s0) → s0.write {o := o} v = .ok s →
        Aside g ρ s (mask y (fillW (B.M.cx k) i x y w).f)
  okClean : Ok (B.M.cx k) ((cleanJ e.gone (B.M.cx k) (fillW (B.M.cx k) i x y w)).2)
  clean : ∀ s, CoreCleanRule B.M.S (B.M.cx k) k rest g ρ s (fillW (B.M.cx k) i x y w) e.gone (B.M.dead k i)
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  hb : e.by_ = .any
  hjb : ((B.M.cx k).f.evs.getD i default).by_ = .any
  ht : ((B.M.cx k).f.evs.getD i default).to = e.to
  ends : (judgeAfter (B.M.cx k) i w).ends = false
  plan : ∀ u ∈ e.to, B.M.pending k u = none
  facts : MaskEdgeFacts B.M k i w

theorem pendingFill_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : PendingFillSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha : PendingCore (B.M.cx k) g ρ st w.f site.y := by
    rw [site.fact]
    have ha := h.1
    rw [site.pending] at ha
    exact ha
  have edge := scoped_mask_edge ih ent scope site.facts (g := g) (ρ := ρ)
  have fresh := h.2.2 site.y site.pending
  exact event_fill_node_core site.hf site.he site.hw site.hj site.gone ha h.2.1 fresh site.ne site.sourceFull site.targetTy site.sourceTy site.agree site.move site.okHand site.okFind site.okStore site.pendingFull site.loan_mem site.asked site.rely site.apart site.noArena site.aside site.okClean site.clean site.dead site.hb site.hjb site.ht site.ends site.plan edge

inductive FillSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | nested : NestedFillSite B pr rest k i ρ st g w → FillSite B pr rest k i ρ st g w
  | pending : PendingFillSite B pr rest k i ρ st g w → FillSite B pr rest k i ρ st g w

theorem fill_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .fill (FillSite B pr)) : B.Keeps pr .fill := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | nested site => exact nestedFill_induction ih ent scope h site
  | pending site => exact pendingFill_induction ih ent scope h site

end Ku.Event.Revised
