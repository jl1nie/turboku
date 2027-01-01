import Ku.EventFillCov
import Ku.EventWrite
import Ku.EventHandPlain
import Ku.EventRead

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem same_said {g : Call} {ρ : Env} {st s : St} {v : Val} {t : Ty} {A : VF}
    (h : Same st s) (he : Said g ρ st v t A) : Said g ρ s v t A := by
  refine ⟨⟨he.val.empty,he.val.full,he.val.loans,?_,?_⟩,he.node⟩
  · intro k hk; obtain ⟨h1,h2⟩ := he.val.codes k hk
    exact ⟨h1,fun nb p hp => by
      obtain ⟨l,hl,hi⟩ := h2 nb p hp
      exact ⟨l,hl,(h.is).mpr hi⟩⟩
  · intro h0 r hr
    obtain ⟨l,hl,ht,hg⟩ := he.val.good h0 r hr
    exact ⟨l,hl,ht,fun e => h.there.mpr (hg e)⟩

def fillFind (c : Cx) (w : W) (p : Place) : Found × W := (find p false c) w
def fillFact (c : Cx) (w : W) (p : Place) (G : Ku.Judge.Got) : Fact :=
  ((fillStores (fillFind c w p).1 G p c) (fillFind c w p).2).2.f

/-- After hand, for a typed nested destination to which tri_find applies,
prove actual place/write safety and the resulting Cov against the actual
store loop. There is no assumed successful write or post-Cov. -/
theorem fill_place_write {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {v : Val} {G : Ku.Judge.Got} {p : Place} {t : Ty}
    (h : Before c g ρ st w) (mem : Mem g.S g.T st)
    (ty : ReadType c g ρ p t false)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (hs : Said g ρ st v t G.v) (hf : Fits g.S false g.T v t)
    (hfull : G.v.has = .full)
    (okFind : Ok c (fillFind c w p).2)
    (okStores : Ok c ((fillStores (fillFind c w p).1 G p c) (fillFind c w p).2).2)
    (nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c w p).1.at_ (turns g.S.D t) (fillFind c w p).2.f)
    (apart : ∀ q ∈ (fillFind c w p).1.at_, Apart c g ρ q (turns g.S.D t))
    (freeV : ∀ q ∈ (fillFind c w p).1.at_, Free c q (turns g.S.D t) G.v.loans)
    (node : ∀ a s, st.place ρ p = .ok (a,s) →
      (g.T a.o).node = true → ∀ r ∈ refs v, There s r ∧ Firm g r)
    (aside : ∀ a s s', st.place ρ p = .ok (a,s) →
      s.write a v = .ok s' → Aside g ρ s' (fillFact c w p G)) :
    Safe ((st.place ρ p).bind fun (a,s) => s.write a v) fun s' =>
      Cov g ρ s' (fillFact c w p G) := by
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨hfact,hfind⟩ := (tri_find h.tab h.typ h.cov hr ht hi rootFull).spec w rfl okFind
  rcases hfind with hstop | ⟨a,s,hsame,he,hfound⟩
  · simp [hstop,Base.Got.bind,Safe]
  · rcases hfound with hh | ⟨hfalse,_⟩
    · obtain ⟨u,hu,_,hty⟩ := hh.here
      obtain ⟨q,hq,hway⟩ := hh.loan
      have hty' : tyAt g.S.D (g.T a.o).ty a.way = some t := by
        cases ha : a.s with
        | none => simp only [ha] at hty; exact hty.1
        | some z => simp [ha] at hty
      obtain ⟨s',hw,wr⟩ := nested_write_wr hu (nested a s he) (hsame.mem mem)
        hty' hf hway (hsame.tab h.tab) (apart q hq) (node a s he)
      have hcov : Cov g ρ s (fillFind c w p).2.f := by
        rw [show (fillFind c w p).2.f = w.f from hfact]
        exact hsame.cov h.cov
      have htyeq : (fillFind c w p).1.ty = t := hh.ty
      rw [he, Base.Got.bind]
      dsimp only
      rw [hw]
      exact fill_write_cov hcov h.typ.D (htyeq.symm ▸ wr) rely hq
        (htyeq.symm ▸ same_said hsame hs) hfull (htyeq.symm ▸ free)
        (htyeq.symm ▸ freeV q hq) (nested a s he) okStores (aside a s s' he hw)
    · cases hfalse

def fillPost (c : Cx) (w : W) (p : Place) (G : Ku.Judge.Got) : W :=
  ((fillStores (fillFind c w p).1 G p c) (fillFind c w p).2).2

/-- A complete local fill body in the plain copy / nested typed-find case.
References, moves, and places without an E find witness are not covered
by this theorem. The judge decomposition is fill_judge. -/
theorem event_fill_plain {pr : Prog} {rest : Rest} {fuel k i x : Nat}
    {fn : Fun} {e : Ev} {p : Place} {ρ : Env} {st : St}
    {c : Cx} {g : Call} {w : W} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .fill p x) (solo : pr.solo k x = false)
    (h : Before c g ρ st w) (mem : Mem g.S g.T st)
    (full : (w.f.vs.getD x {}).has = .full)
    (ho : c.D.own (c.f.types.getD x .void) = false)
    (hv : views c.D (c.f.types.getD x .void) = false)
    (hs : shares c.D (c.f.types.getD x .void) = false)
    (hfn : fns c.D (c.f.types.getD x .void) = false)
    (okHand : Ok c ((hand x c) w).2)
    (ty : ReadType c g ρ p (c.f.types.getD x .void) false)
    (rootFull : ∀ y, p.root = .var y → (((hand x c) w).2.f.vs.getD y {}).has = .full)
    (okFind : Ok c (fillFind c ((hand x c) w).2 p).2)
    (okStores : Ok c (fillPost c ((hand x c) w).2 p ((hand x c) w).1))
    (nested : ∀ a s, st.place ρ p = .ok (a,s) → a.way ≠ [])
    (rely : Rely c g ρ)
    (free : FillFree c (fillFind c ((hand x c) w).2 p).1.at_
      (turns g.S.D (c.f.types.getD x .void)) (fillFind c ((hand x c) w).2 p).2.f)
    (apart : ∀ q ∈ (fillFind c ((hand x c) w).2 p).1.at_,
      Apart c g ρ q (turns g.S.D (c.f.types.getD x .void)))
    (freeV : ∀ q ∈ (fillFind c ((hand x c) w).2 p).1.at_,
      Free c q (turns g.S.D (c.f.types.getD x .void)) ((hand x c) w).1.v.loans)
    (aside : ∀ v a s s', st.hand ρ x false = .ok (v,st) →
      st.place ρ p = .ok (a,s) → s.write a v = .ok s' →
      Aside g ρ s' (fillFact c ((hand x c) w).2 p ((hand x c) w).1))
    (okClean : Ok c ((cleanJ e.gone c) (fillPost c ((hand x c) w).2 p ((hand x c) w).1)).2)
    (clean : ∀ s, CleanRule c rest g ρ s (fillPost c ((hand x c) w).2 p ((hand x c) w).1) e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) (fillPost c ((hand x c) w).2 p ((hand x c) w).1)).2.f Q) :
    Safe (step pr rest fuel (.ev k i ρ) st) Q := by
  obtain ⟨v,hhand,hcov,hsaid,hfull,hfit⟩ := hand_plain_exact h full ho hv hs hfn okHand
  have hrefs := plain_no_refs hfit (by rw [h.typ.D]; exact hv) (by rw [h.typ.D]; exact hs)
  have hwrite := fill_place_write ⟨hcov,h.typ,h.tab⟩ mem ty rootFull hsaid hfit hfull
    okFind okStores nested rely free apart freeV
    (by intro a s he hn r hr; rw [hrefs] at hr; simp at hr)
    (aside v · · · hhand)
  rw [fill_machine hf he hw, solo, hhand]
  change Safe ((st.place ρ p).bind fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ)) Q
  have eq : ((st.place ρ p).bind fun (a,s) => (s.write a v).bind (fun s => doneE rest k e s ρ)) =
    ((st.place ρ p).bind fun (a,s) => s.write a v).bind (fun s => doneE rest k e s ρ) := by
    cases hplace : st.place ρ p with
    | ok q => obtain ⟨a,s⟩ := q; cases hwr : s.write a v <;> simp [Base.Got.bind,hwr]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind hwrite fun s _ hc =>
    done_cov hc okClean (clean s) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms event_fill_plain

#print axioms same_said
#print axioms fill_place_write
end Ku.Event
