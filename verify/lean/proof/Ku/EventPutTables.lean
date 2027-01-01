import Ku.EventPutTyped
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- E's Lay provides the tables for inserted references; unchanged references
retain their old witnesses, even when the destination is a global or node. -/
theorem nested_write_tab {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty} {A : VF}
    (wr : Wr c g ρ st a v s q t) (h : Tab c g ρ st)
    (R : Rely c g ρ) (said : Said g ρ st v t A)
    (full : A.has = .full) (kept : Kept c q A) : Tab c g ρ s := by
  have told := lay R wr.way (said.val.good (.inl full)) kept
  refine {h with globs := ?_, nodes := ?_}
  · intro n u hu r hr
    obtain ⟨j,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    have old := h.globs n b0.val ⟨j,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r
    rcases hv with ⟨_,eq⟩ | ⟨e,_,he⟩
    · exact old (eq ▸ hr)
    · rcases refs_set he hr with hr | hr
      · exact old hr
      · obtain ⟨ej,hn⟩ := hi
        have en : a.o = n := e.symm.trans ej
        simpa only [en] using (told.told r hr).1 (en ▸ hn)
  · intro u hu r hr
    obtain ⟨j,b,hi,hb,hl,rfl⟩ := hu
    obtain ⟨b0,hb0,_,hbl,hv⟩ := wr.back hb
    have old := h.nodes b0.val ⟨j,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩ r
    rcases hv with ⟨_,eq⟩ | ⟨rfl,_,he⟩
    · exact old (eq ▸ hr)
    · rcases refs_set he hr with hr | hr
      · exact old hr
      · obtain ⟨bb,hbb,hna⟩ := wr.is.mp hi
        rw [hb0] at hbb; cases hbb
        exact (told.told r hr).2 ((wr.mem.node _ _ hb0).mpr (by simpa using hna))

/-- The only remaining out condition is for *inserted* references into
overlapping out paths or a global visible through a firm parameter. It does
not assume post-Typ or any property of unchanged references. -/
structure WriteOutSafe (c : Cx) (g : Call) (st : St) (a : Base.At) (v : Val) : Prop where
  direct : ∀ x d k, g.outs x d k → k.o = a.o → Over a.way k.way →
    toNode c.D 20 (c.f.types.getD x .void) = false → ∀ r ∈ refs v, ¬ OfNode st r
  firm : ∀ x, g.firm x → a.o < g.globs →
    toNode c.D 20 (c.f.types.getD x .void) = false → ∀ r ∈ refs v, ¬ OfNode st r

theorem nested_set_nonempty {v v' x : Val} {w : List Sel}
    (hw : w ≠ []) (hs : v.set w x = .ok v') : v' ≠ .none := by
  rintro rfl
  cases w with
  | nil => exact hw rfl
  | cons s w =>
    cases v <;> cases s <;> simp only [Val.set] at hs <;> try simp at hs
    all_goals first
      | (obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs)
      | (split at hs
         · obtain ⟨_, _, hs⟩ := Got.bind_ok hs; obtain ⟨_, _, hs⟩ := Got.bind_ok hs; simp at hs
         · split at hs <;> simp at hs)

theorem nested_write_typ {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {a : Base.At} {v : Val} {q : Loan} {t : Ty}
    (wr : Wr c g ρ st a v s q t) (h : Typ c g ρ st)
    (typed : Typed g.S g.T s) (nested : a.way ≠ [])
    (safe : WriteOutSafe c g st a v) : Typ c g ρ s := by
  refine {h with typed := typed, full := ?_, first := ?_, outs := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    obtain ⟨b',hb',_,he⟩ := (write_objs wr.ok).2 n b hb
    have live := wr.lasts n b b' hb hb'
    rcases he with ⟨_,eq⟩ | ⟨_,_,hs⟩
    · exact ⟨b',hb',live.trans hl,eq ▸ hv⟩
    · exact ⟨b',hb',live.trans hl,nested_set_nonempty nested hs⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    obtain ⟨b',hb',_,_⟩ := (write_objs wr.ok).2 0 b hb
    exact ⟨b',hb',(wr.lasts 0 b b' hb hb').trans hl⟩
  · intro x d u hu ht r hr hn
    have hn0 := wr.ofNode.mp hn
    rcases hu with ⟨k,b,hk,hb,hl,hv⟩ | ⟨x',d',n,e,hf,hg⟩
    · obtain ⟨b0,hb0,_,hbl,he⟩ := wr.back hb
      rcases he with ⟨_,eq⟩ | ⟨e,_,hs⟩
      · exact h.outs x d u (.inl ⟨k,b0,hk,hb0,hbl ▸ hl,eq ▸ hv⟩) ht r hr hn0
      · rcases coll_refs.get_set hs hv hr with ⟨u0,hget,href⟩ | ⟨over,href⟩
        · exact h.outs x d u0 (.inl ⟨k,b0,hk,hb0,hbl ▸ hl,hget⟩) ht r href hn0
        · exact safe.direct x d k hk e over ht r href hn0
    · obtain ⟨j,b,hi,hb,hl,hv⟩ := hg
      obtain ⟨b0,hb0,_,hbl,he⟩ := wr.back hb
      have old : Lies' g ρ st (.out x d) b0.val :=
        .inr ⟨x',d',n,e,hf,⟨j,b0,wr.is.mp hi,hb0,hbl ▸ hl,rfl⟩⟩
      rw [hv] at hr
      rcases he with ⟨_,eq⟩ | ⟨ej,_,hs⟩
      · exact h.outs x d _ old ht r (eq ▸ hr) hn0
      · rcases refs_set hs hr with hr | hr
        · exact h.outs x d _ old ht r hr hn0
        · obtain ⟨rfl,hj⟩ := hi
          cases e
          exact safe.firm x hf (ej ▸ hj) ht r hr hn0

#print axioms nested_write_tab
#print axioms nested_set_nonempty
#print axioms nested_write_typ
end Ku.Event.Revised
