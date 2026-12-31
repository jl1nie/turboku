/-!
# match: what the patterns of an enum have to be

- A variant is a list of types, and a value of it has its parts one behind the other. An arm with `|`
  has code for one of its patterns, and that runs for the others too: it finds a part by its place.
- Broken is to get to no arm, to read a place as a type that is not there, and to end a part that has an
  owner twice or never.
-/
namespace Ku.Match
set_option autoImplicit false

structure Ty where
  size : Nat
  own : Bool
  /-- two types of the same size are still two -/
  id : Nat := 0
  deriving DecidableEq, Repr
abbrev Variant := List Ty
abbrev Enum := List Variant
/-- The parts with their places, from `at` on. -/
def places : Nat → Variant → List (Nat × Ty)
  | _, [] => []
  | at_, t :: l => (at_, t) :: places (at_ + t.size) l
/-- `tag(x, _, ..)`: for each part its name, or none for `_`. -/
structure Pat where
  tag : Nat
  names : List (Option Nat)
  deriving DecidableEq, Repr
abbrev Arm := List Pat
structure Match where
  arms : List Arm
  /-- whether there is an arm `_` -/
  rest : Bool
  deriving Repr

def variant (e : Enum) (p : Pat) : Variant := e.getD p.tag []
/-- Names with where they are, and what has no name. -/
def pairs (e : Enum) (p : Pat) : List (Option Nat × Nat × Ty) := p.names.zip (places 0 (variant e p))
def named (e : Enum) (p : Pat) : List (Nat × Nat × Ty) := (pairs e p).filterMap fun q => q.1.map (·, q.2)
/-- The parts with an owner that no name takes. -/
def left (e : Enum) (p : Pat) : List (Nat × Ty) := (pairs e p).filterMap fun q => if q.1 = none ∧ q.2.2.own then some q.2 else none
/-- A value goes into the arm as soon as a name takes a part with an owner; else it stays where it is. -/
def takes (e : Enum) (p : Pat) : Bool := (named e p).any (·.2.2.own)

/-! ## The check -/
def same {α} [DecidableEq α] (a b : List α) : Bool := a.all (b.contains ·) && b.all (a.contains ·)
def fits (e : Enum) (p : Pat) : Bool := decide (p.tag < e.length) && decide (p.names.length = (variant e p).length)
/-- The patterns of one arm: the same names for the same types at the same places. When the value is
taken apart, what is left has to be the same too. -/
def alike (e : Enum) : Arm → Bool
  | [] => false
  | p :: l => fits e p && l.all fun q => fits e q && same (named e p) (named e q) && (!takes e p || same (left e p) (left e q))
def tags (m : Match) : List Nat := m.arms.flatten.map (·.tag)
def full (e : Enum) (m : Match) : Bool := (List.range e.length).all ((tags m).contains ·)
def check (e : Enum) (m : Match) : Bool :=
  m.arms.all (alike e) && decide (tags m).Nodup && (full e m != m.rest)

/-! ## What happens -/
/-- What the code of an arm does: the first pattern is the one it is made for. -/
structure Did where
  reads : List (Nat × Ty)
  ends : List (Nat × Ty)
def code (e : Enum) : Arm → Did
  | [] => ⟨[], []⟩
  | p :: _ => ⟨(named e p).map (·.2), if takes e p then left e p else []⟩
/-- The arms that a value of this variant may get to. -/
def goes (m : Match) (tag : Nat) : List Arm := m.arms.filter fun a => a.any (·.tag == tag)

/-- Nothing breaks when the value is of this variant. -/
structure Fine (e : Enum) (m : Match) (tag : Nat) : Prop where
  /-- one arm, or `_` and no arm -/
  one : (∃ a, goes m tag = [a]) ∨ goes m tag = [] ∧ m.rest = true
  /-- what is read is there, as this type -/
  typed : ∀ a ∈ goes m tag, ∀ q ∈ (code e a).reads, q ∈ places 0 (e.getD tag [])
  /-- what the arm ends is there, as this type, and no name has it -/
  ended : ∀ a ∈ goes m tag, ∀ q ∈ (code e a).ends, q ∈ places 0 (e.getD tag []) ∧ q ∉ (code e a).reads
  /-- once taken apart, each part with an owner has a name or is ended -/
  whole : ∀ a ∈ goes m tag, (∃ q ∈ (code e a).reads, q.2.own = true) →
    ∀ q ∈ places 0 (e.getD tag []), q.2.own = true → q ∈ (code e a).reads ∨ q ∈ (code e a).ends
end Ku.Match
