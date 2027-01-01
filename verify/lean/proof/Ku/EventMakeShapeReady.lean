import Ku.EventDefOrdinary
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem shape_parts_repeat {S : World} {k : Nat} {u : Ty} {ps : List Part}
    (h : ps.all (Shape.part S k u) = true) : Shape.parts S k (List.replicate ps.length u) ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [List.length_cons,List.replicate_succ,Shape.parts,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

/-- The executable Shape.make test supplies the actual Make constructor's
type list and readiness. No formed output value or event safety is assumed.
Only the length of the successfully collected machine parts is needed. -/
theorem shape_make_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part} {vs : List Val}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) (len : vs.length = ps.length) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ MakeReady g how t ts vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact ⟨[t],by simpa [Shape.make,Shape.parts] using shape,.same⟩
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨_,shape,.struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨List.replicate n u,by rw [← shape.1];exact shape_parts_repeat shape.2,.array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; exact ⟨ts,shape,.alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨_,shape.2,.own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨List.replicate ps.length .u8,shape_parts_repeat all,.empty ?_⟩
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact ⟨[u],by simpa [h1,h2,Shape.parts] using shape,.wrap h1 h2⟩
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape


theorem shape_make_ready_uniform {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t ts vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        refine ⟨[t],by simpa [Shape.make,Shape.parts] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨_,shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨List.replicate n u,by rw [← shape.1];exact shape_parts_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; exact ⟨ts,shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨_,shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨List.replicate ps.length .u8,shape_parts_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    refine ⟨[u],by simpa [h1,h2,Shape.parts] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape
/-- The type list is a concrete function of the checked Make, not a
universal quantification over lists that Shape.parts happens to accept. -/
def makeTypes (S : World) (t : Ty) (how : Make) (ps : List Part) : List Ty :=
  match how with
  | .same => [t]
  | .tup => match t with | .struct i a => S.D.fields i a | .arr n u => List.replicate n u | _ => []
  | .alt tag | .wrap tag => (Shape.variant S tag t).getD []
  | .own _ => (Shape.fields S t).getD []
  | .empty .. => List.replicate ps.length .u8
  | _ => []

theorem shape_make_types_ready {g : Call} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    Shape.parts g.S k (makeTypes g.S t how ps) ps = true ∧ ∀ vs, vs.length = ps.length → MakeReady g how t (makeTypes g.S t how ps) vs := by
  cases how with
  | same =>
    cases ps with
    | nil => simp [Shape.make] at shape
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [makeTypes]
        refine ⟨by simpa [Shape.make,Shape.parts] using shape,?_⟩
        intro vs len
        have l : vs.length = 1 := by simpa using len
        cases vs with
        | nil => simp at l
        | cons v vs =>
          cases vs with
          | nil => exact .same
          | cons => simp at l
      | cons => simp [Shape.make] at shape
  | tup =>
    cases t <;> simp only [Shape.make,Shape.fields,Shape.element] at shape <;> try contradiction
    case struct i a => exact ⟨shape,fun _ _ => .struct⟩
    case arr n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      exact ⟨by rw [← shape.1];exact shape_parts_repeat shape.2,fun _ _ => .array⟩
  | alt tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases eq : (g.S.D.variants i a)[tag]? with
      | none => simp [eq] at shape
      | some ts => rw [eq] at shape; simp only [makeTypes,Shape.variant,eq,Option.getD_some]; exact ⟨shape,fun _ _ => .alt eq⟩
  | own j =>
    cases t <;> simp only [Shape.make,Shape.fields,Bool.and_eq_true] at shape <;> try exact (Bool.noConfusion shape.2)
    case struct i a =>
      exact ⟨shape.2,fun _ _ => .own ⟨sameL_eq _ _ shape.1.1,shape.1.2⟩⟩
  | empty room slot =>
    cases t <;> simp only [Shape.make,Shape.listed] at shape <;> try contradiction
    case list n u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨⟨rfl,all⟩,h⟩ := shape
      refine ⟨shape_parts_repeat all,?_⟩
      intro vs len
      refine .empty ?_
      constructor
      · intro empty
        cases ps with
        | nil => simpa [List.isEmpty,Bool.and_eq_true,beq_iff_eq] using h
        | cons p ps => simp [empty] at len
      · intro nonempty
        cases ps with
        | nil => have z : vs = [] := List.length_eq_zero_iff.mp (by simpa using len); exact (nonempty z).elim
        | cons p ps => simpa [List.isEmpty] using h
  | wrap tag =>
    cases t <;> simp only [Shape.make,Shape.variant] at shape <;> try contradiction
    case enum i a =>
      cases h1 : (g.S.D.variants i a)[tag]? with
      | none => simp [h1] at shape
      | some us =>
        cases us with
        | nil => simp [h1] at shape
        | cons u us =>
          cases us with
          | cons => simp [h1] at shape
          | nil =>
            cases h2 : (g.S.D.variants i a)[1-tag]? with
            | none => simp [h1,h2] at shape
            | some ts =>
              cases ts with
              | cons => simp [h1,h2] at shape
              | nil =>
                cases ps with
                | nil => simp [h1,h2] at shape
                | cons p ps =>
                  cases ps with
                  | cons => simp [h1,h2] at shape
                  | nil =>
                    simp only [makeTypes,Shape.variant,h1,Option.getD_some]
                    refine ⟨by simpa [h1,h2,Shape.parts] using shape,?_⟩
                    intro vs len
                    have l : vs.length = 1 := by simpa using len
                    cases vs with
                    | nil => simp at l
                    | cons v vs =>
                      cases vs with
                      | nil => exact .wrap h1 h2
                      | cons => simp at l
  | clo => cases ordinary
  | mark => cases ordinary
  | bare => simp [Shape.make] at shape

/-- A successful machine part-list evaluation preserves the number of
parts. This is independent of which values were chosen. -/
theorem makes_length {st s : St} {ρ : Env} {ps : List Part} {vs : List Val}
    (h : makes st ρ ps = .ok (vs,s)) : vs.length = ps.length := by
  induction ps generalizing st s vs with
  | nil => simp [makes] at h; obtain ⟨rfl,_⟩ := h; rfl
  | cons p ps ih =>
    simp only [makes,bind] at h
    obtain ⟨⟨v,s₁⟩,_,h⟩ := Got.bind_ok h
    obtain ⟨⟨l,s₂⟩,h₁,h⟩ := Got.bind_ok h
    cases h
    simp [ih h₁]

theorem makeReady_grown {g g' : Call} {how : Make} {t : Ty} {ts : List Ty} {vs : List Val}
    (grow : Grown g g') (h : MakeReady g how t ts vs) : MakeReady g' how t ts vs := by
  obtain ⟨U,rfl,_⟩ := grow
  cases h <;> constructor <;> assumption

/-- Choose the fixed type list before the state/parts run, then derive
MakeReady for every actual successful evaluation and grown table. -/
theorem shape_make_ready_after_parts {g : Call} {st : St} {ρ : Env} {k : Nat} {how : Make} {t : Ty} {ps : List Part}
    (ordinary : defOrdinary how) (shape : Shape.make g.S k t how ps = true) :
    ∃ ts, Shape.parts g.S k ts ps = true ∧ ∀ g' vs s, makes st ρ ps = .ok (vs,s) → Grown g g' → MakeReady g' how t ts vs := by
  obtain ⟨ts,h,ready⟩ := shape_make_ready_uniform ordinary shape
  exact ⟨ts,h,fun _ _ _ made grow => makeReady_grown grow (ready _ (makes_length made))⟩

#print axioms makes_length
#print axioms makeReady_grown
#print axioms shape_make_ready_after_parts
#print axioms shape_parts_repeat
#print axioms shape_make_ready
#print axioms shape_make_ready_uniform
#print axioms shape_make_types_ready
end Ku.Event.Revised
