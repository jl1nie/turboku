import Ku.EventShapeMakeExtended
import Ku.EventPastOpenCached
import Ku.EventOpenCacheShape
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A niche conversion is different from ordinary aggregate creation:
the active branch has one field of exactly the destination type. The
checker cannot by itself prove that the active tag is present. -/
def barePartShape (S : World) (k : Nat) (t : Ty) (tag : Nat) : List Part → Bool
  | [.take p _] =>
    match Shape.place S k p with
    | some (u@(.enum _ _),false,_) =>
      S.D.niche u == some tag && match Shape.variant S tag u with
      | some [v] => same v t && (shares S.D u == shares S.D t) && (views S.D u == views S.D t)
      | _ => false
    | _ => false
  | _ => false

theorem bare_active_value {S : World} {T : Objs} {i tag : Nat} {a : List Ty} {l : List Val} {t : Ty}
    (active : (S.D.variants i a)[tag]? = some [t])
    (fit : Fits S false T (.alt tag l) (.enum i a)) :
    ∃ v, l = [v] ∧ Fits S false T v t := by
  cases fit with
  | alt hv len fields =>
    rw [active] at hv
    cases hv
    cases l with
    | nil => simp at len
    | cons v l =>
      cases l with
      | nil => exact ⟨v,rfl,fields 0 v t rfl rfl⟩
      | cons => simp at len

/-- The real machine bare construction preserves strict typing when
the input tag has been shown to be the niche's active variant. -/
theorem bare_active_built {g : Call} {ρ : Env} {st : St} {i tag : Nat}
    {a : List Ty} {l : List Val} {t : Ty}
    (active : (g.S.D.variants i a)[tag]? = some [t])
    (fit : Fits g.S false g.T (.alt tag l) (.enum i a)) :
    Safe (built st ρ (.bare tag) [.alt tag l]) (fun v => Fits g.S false g.T v t) := by
  obtain ⟨v,rfl,hv⟩ := bare_active_value active fit
  simpa [built,Safe] using hv

/-- The other branch of a nullable Shared is an actual int 0, not a
strictly typed Shared. A checker that just accepts the destination type
would make the current Fits statement false. -/
theorem bare_empty_shared_not_fits (S : World) (T : Objs) (t : Ty) :
    ¬ Fits S false T (.int 0) (.ref t) := by
  intro h
  cases h
  rename_i h
  simp [Ty.int] at h

theorem bare_empty_shared_boundary {g : Call} {ρ : Env} {st : St} {tag : Nat} {t : Ty} :
    ¬ Safe (built st ρ (.bare tag) [.alt (1-tag) []])
        (fun v => Fits g.S false g.T v (.ref t)) := by
  change ¬ Fits g.S false g.T (.int 0) (.ref t)
  exact bare_empty_shared_not_fits _ _ _

theorem bare_active_said {g : Call} {ρ : Env} {st : St} {i tag : Nat} {a : List Ty}
    {v : Val} {t : Ty} {G : Judge.Got} {all : List Nat}
    (active : (g.S.D.variants i a)[tag]? = some [t])
    (sharesEq : shares g.S.D (.enum i a) = shares g.S.D t)
    (viewsEq : views g.S.D (.enum i a) = views g.S.D t)
    (carry : Carried g ρ st (linked [.alt tag [v]] [.enum i a] [G])) :
    Safe (built st ρ (.bare tag) [.alt tag [v]]) fun out =>
      Fits g.S false g.T out t ∧ Said g ρ st out t (mergedGot [G] all).v ∧
      (mergedGot [G] all).v.has = .full := by
  obtain ⟨fit,said,full⟩ := same_built (all := all) carry
  have hv : Fits g.S false g.T v t := by
    obtain ⟨v',he,hv⟩ := bare_active_value active fit
    simp only [List.cons.injEq] at he
    cases he.1
    exact hv
  have notNone : v ≠ .none := by
    intro h
    subst v
    cases hv
    contradiction
  have refsEq : refs (.alt tag [v]) = refs v := by simp [refs,refsL]
  have codesEq : codesOf (.alt tag [v]) = codesOf v := by simp [codesOf,codesL]
  have val : Val' g ρ st v (mergedGot [G] all).v := by
    refine ⟨?_,fun _ => notNone,?_,?_,?_⟩
    · intro he; rw [full] at he; cases he
    · simpa [refsEq] using said.val.loans
    · simpa [codesEq] using said.val.codes
    · simpa [refsEq] using said.val.good
  have hs : Said g ρ st v t (mergedGot [G] all).v :=
    ⟨val,fun sh vw hr => said.node (sharesEq.trans sh) (viewsEq.trans vw) (by simpa [refsEq] using hr)⟩
  simpa [built,Safe] using And.intro hv (And.intro hs full)

-- For the root case, the singleton Asked fact supplies the missing
-- active tag at the actual Part.make read. This is a sufficient condition,
-- not a claim that all compiler-generated niche conversions use it.
theorem bare_take_tag_from_asked {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {w : W} {r : Root} {tag : Nat} {mv : Bool} {v : Val}
    (h : AtCore c g ρ st w.f) (shape : RootCacheShape st)
    (fact : w.f.asked = some (⟨r,[]⟩,[tag],[rootLoc r]))
    (made : (Part.take ⟨r,[]⟩ mv).make st ρ none = .ok (v,s)) :
    ∃ l, v = .alt tag l := by
  have ha := h.cov.asked
  rw [fact] at ha
  obtain ⟨a,cache,_,_⟩ := ha
  have obj := cached_root_object_core h fact cache
  have place : st.place ρ ⟨r,[]⟩ = .ok (a,st) := by
    have shaped := shape r a cache
    obtain ⟨o,way,z,since⟩ := a
    obtain ⟨rfl,rfl,rfl⟩ := shaped
    cases r with
    | var x => simp [St.place,Env.obj,obj,St.at_,bind,Got.bind]
    | glob n =>
      change o = n at obj
      subst n
      rfl
  obtain ⟨l,read⟩ := cached_single_tag_core h fact cache
  simp only [Part.make,St.find,place,read,bind,Got.bind] at made
  cases mv with
  | true =>
    simp only [ite_true] at made
    obtain ⟨s',_,eq⟩ := Got.bind_ok made
    cases eq
    exact ⟨l,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at made
    split at made
    · cases made
      exact ⟨l,rfl⟩
    · cases made

theorem bare_shape_type {S : World} {k tag : Nat} {t : Ty} {p : Place} {mv : Bool}
    (h : barePartShape S k t tag [.take p mv] = true) :
    ∃ i a m, Shape.place S k p = some (.enum i a,false,m) ∧
      (S.D.variants i a)[tag]? = some [t] ∧
      shares S.D (.enum i a) = shares S.D t ∧ views S.D (.enum i a) = views S.D t := by
  simp only [barePartShape] at h
  cases e : Shape.place S k p with
  | none => simp [e] at h
  | some q =>
    obtain ⟨u,b,m⟩ := q
    cases b <;> cases u <;> simp [e] at h
    case false.enum i a =>
      cases variant : Shape.variant S tag (.enum i a) with
      | none => simp [variant] at h
      | some ts =>
        cases ts with
        | nil => simp [variant] at h
        | cons u ts =>
          cases ts with
          | cons => simp [variant] at h
          | nil =>
            simp [variant] at h
            have eq := same_eq _ _ h.2.1.1
            subst u
            exact ⟨i,a,m,rfl,by simpa [Shape.variant] using variant,h.2.1.2,h.2.2⟩

-- A named, executable I condition for the currently proven root
-- source fragment. The root cache shape is maintained separately.
def bareRootActiveCheck (f : Fact) (r : Root) (tag : Nat) : Bool :=
  f.asked == some (⟨r,[]⟩,[tag],[rootLoc r])

theorem bare_root_checked {c : Cx} {g : Call} {ρ : Env} {st s : St}
    {w : W} {r : Root} {tag : Nat} {mv : Bool} {v : Val}
    (h : AtCore c g ρ st w.f) (shape : RootCacheShape st)
    (check : bareRootActiveCheck w.f r tag = true)
    (made : (Part.take ⟨r,[]⟩ mv).make st ρ none = .ok (v,s)) :
    ∃ l, v = .alt tag l := by
  apply bare_take_tag_from_asked h shape _ made
  simpa [bareRootActiveCheck] using check

#print axioms bare_root_checked
#print axioms bare_shape_type
#print axioms bare_take_tag_from_asked
#print axioms bare_active_said
#print axioms bare_active_value
#print axioms bare_active_built
#print axioms bare_empty_shared_not_fits
#print axioms bare_empty_shared_boundary
end Ku.Event.Revised
