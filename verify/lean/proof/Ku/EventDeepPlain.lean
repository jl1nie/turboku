import Ku.EventDeep
import Ku.EventHandPlain
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem refsL_empty_child {l : List Val} {v : Val} (h : refsL l = [])
    (hv : v ∈ l) : refs v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  have hm := refsL_mem.mpr ⟨v,hv,hr⟩
  rw [h] at hm
  cases hm

def TypedPlain (S : World) (T : Objs) (v : Val) : Prop :=
  (∃ t, Fits S false T v t) ∧ refs v = []

theorem deep_plain_reachable {S : World} {T : Objs} {st : St} {l : List Val}
    (h : ∀ v ∈ l, TypedPlain S T v) {v : Val}
    (hv : DeepFrom st l v) : TypedPlain S T v := by
  induction hv with
  | root hm => exact h _ hm
  | tup hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refsL_empty_child hrefs hm⟩
    cases hfit with
    | tup hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
    | arr _ hfit => exact ⟨_,hfit _ hm⟩
  | alt hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refsL_empty_child hrefs hm⟩
    cases hfit with
    | alt _ hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
  | own hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refsL_empty_child hrefs hm⟩
    cases hfit with
    | own _ hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
  | list hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refsL_empty_child hrefs (List.mem_of_mem_take hm)⟩
    cases hfit with
    | list hlen hk hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      rw [List.length_take] at hlt
      have hnk : n < _ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left ..)
      rw [List.getElem?_take, ite_eq_left hnk] at hn
      exact ⟨_,hfit n _ (.inr (.inl hnk)) hn⟩
  | lent hv hr ih =>
    have he := ih.2
    rw [refs_ref (by simp)] at he
    cases he
  | slice hv hj hr ih =>
    have he := ih.2
    rw [refs_ref (by intro e; have h := Prod.mk.inj (Option.some.inj e.2.2); omega)] at he
    cases he

theorem deep_ready_plain {S : World} {T : Objs} {st : St} {v : Val} {t : Ty}
    (hf : Fits S false T v t) (hr : refs v = []) : DeepReady st [v] := by
  have h : ∀ u ∈ [v], TypedPlain S T u := by intro u hu; cases List.mem_singleton.mp hu; exact ⟨⟨t,hf⟩,hr⟩
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨⟨t,hfit⟩,_⟩ := deep_plain_reachable h hu
    exact hfit.some
  · intro o w wr b hv
    have he := (deep_plain_reachable h hv).2
    rw [refs_ref (by simp)] at he
    cases he
  · intro o w wr b i k hv j hj
    have he := (deep_plain_reachable h hv).2
    rw [refs_ref (by intro e; have h := Prod.mk.inj (Option.some.inj e.2.2); omega)] at he
    cases he

/-- For a typed non-bare read containing no reference types, the deep
graph premise is a theorem, not a G assumption. -/
theorem deep_rule_plain {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t false) (hv : views g.S.D t = false)
    (hs : shares g.S.D t = false) (ok : Ok c ((deepLookJ p c) w).2) :
    DeepRule st ρ p := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨_,hfind⟩ := (tri_there h.tab h.typ hr hty hi).spec w h.cov ok'
  intro a s v he
  rcases hfind with hstop | ⟨a',s',same,hplace,hfound⟩
  · simp [readP,hstop,bind,Base.Got.bind] at he
  · rcases hfound with hh | ⟨hfalse,_⟩
    · obtain ⟨v',hv',_,hft⟩ := hh.here
      have hfit : Fits g.S false g.T v' t := by
        cases hslice : a'.s with
        | none => simp only [hslice] at hft; exact hft.2
        | some a => simp [hslice] at hft
      simp [readP,hplace,hv',bind,Base.Got.bind,pure] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact deep_ready_plain hfit (plain_no_refs hfit hv hs)
    · cases hfalse

#print axioms refsL_empty_child
#print axioms deep_plain_reachable
#print axioms deep_ready_plain
#print axioms deep_rule_plain
end Ku.Event
