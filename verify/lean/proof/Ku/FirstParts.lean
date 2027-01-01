import Ku.FirstSet
import Ku.EventDefPtr

/-! # The parts that a new value is made of, in an accepted program

`partFit` is what is computed for one part, in the state of the judge where it is its turn; `parts_fit` gives the rules that `def_` asks for. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (S : World) (c : Cx) (k : Nat) (b : List Nat)

def isBool : Ty → Bool | .bool => true | _ => false
def isVoid : Ty → Bool | .void => true | _ => false
def numTy (t : Ty) : Bool := t.int || isBool t || isVoid t
def whole : Place → Option Nat | ⟨.var x,[]⟩ => some x | _ => none

/-- The place is found, as what the types say. -/
def sees (w : W) (q : Place) : Option (Ty × Bool) := if !w.f.old && placeFit c w.f b q then tyOf c q else none

/-- Nothing in it leads anywhere, is a function or has to be cleaned up. -/
def simpleTy (t : Ty) : Bool := !c.D.own t && !views c.D t && !shares c.D t && !fns c.D t

/-- After the part nothing else is known of numbers. -/
def keeps (extra ptr : Bool) (w : W) (q : Part) : Bool := (defPartJ extra ptr q c w).2.f.nums.has w.f.nums

def partFit (extra ptr : Bool) (w : W) (q : Part) (t : Ty) : Bool := match q with
  | .num e => !w.f.old && numFit c w.f b e && numTy t
  | .take q false => match whole q with
    | some x => !c.D.own (handTy c x) && same (handTy c x) t
    | none => (match sees c b w q with | some (u,false) => same u t | _ => false) && simpleTy c t && decide (Ok c (Ku.Judge.there q false c w).2)
  | .lend q wr .one => !extra && !ptr && Shape.part S k t (.lend q wr .one) && views S.D t && (sees c b w q).isSome && keeps c extra ptr w (.lend q wr .one)
  | .lend q wr .all => !extra && !ptr && Shape.part S k t (.lend q wr .all) && views S.D t && (match sees c b w q with | some (.arr ..,_) | some (.list ..,_) | some (_,true) => true | _ => false) && keeps c extra ptr w (.lend q wr .all)
  | .lend q wr .cut => !extra && !ptr && Shape.part S k t (.lend q wr .cut) && views S.D t && (match sees c b w q with | some (.arr ..,_) | some (.list ..,_) | some (_,true) => true | _ => false) && keeps c extra ptr w (.lend q wr .cut)
  | _ => false

def partsFit (extra ptr : Bool) : List Part → List Ty → W → Bool
  | [], [], _ => true
  | q :: ps, t :: ts, w => partFit S c k b extra ptr w q t && partsFit extra ptr ps ts (defPartJ extra ptr q c w).2
  | _, _, _ => false

/-- For whoever looks for the reason. -/
def partKind (extra ptr : Bool) : Part → String
  | .num _ => "number" | .fn _ => "function" | .text _ => "text" | .new => "new"
  | .take q true => if (whole q).isSome then "moved variable" else "moved place"
  | .take q false => if (whole q).isSome then "copied variable" else match tyOf c q with | some (u,_) => if simpleTy c u then "copied place" else "copied place that leads on" | none => "copied place, no type"
  | .lend _ _ as => s!"lent {if extra then "by the compiler " else ""}{if ptr then "to a pointer " else ""}{match as with | .one => "one" | .all => "all" | .cut => "cut" | .some_ => "some" | .rest => "rest" | .other => "other"}"

def partsWhy (extra ptr : Bool) : List Part → List Ty → W → List String
  | [], [], _ => []
  | q :: ps, t :: ts, w => (if partFit S c k b extra ptr w q t then [] else [partKind c extra ptr q]) ++ partsWhy extra ptr ps ts (defPartJ extra ptr q c w).2
  | _, _, _ => ["another number of parts"]
end

section
variable {S : World} {c : Cx} {k : Nat} {b : List Nat} {ρ : Env} {d : List Nat} {extra ptr : Bool} {w : W} {prior : List Judge.Got}

theorem numTy_or {t : Ty} (h : numTy t = true) : t.int = true ∨ t = .bool ∨ t = .void := by
  cases t <;> simp_all [numTy,isBool,isVoid]

theorem sees_use {q : Place} {u : Ty × Bool} (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (h : sees c b w q = some u) :
    (∀ (g : Call) (st : St), AtCore c g ρ st w.f → FindReady c g ρ st w.f q) ∧ ∀ (g : Call) (st : St), AtCore c g ρ st w.f → ReadType c g ρ q u.1 u.2 := by
  unfold sees at h
  split at h
  · rename_i e
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
    refine ⟨fun g st _ => find_ready e.1,fun g st ha => ?_⟩
    obtain ⟨t,d,h1,h2⟩ := place_fit ha names e.2
    rw [h] at h1; cases h1; exact h2
  · cases h

theorem keeps_use {q : Part} (h : keeps c extra ptr w q = true) {g : Call} {st : St} (ha : AtCore c g ρ st w.f) :
    ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ extra ptr q c w).2.f.nums ν := by
  obtain ⟨ν,h1,h2⟩ := ha.cov.nums; exact ⟨ν,h1,Num.has_right h h2⟩

theorem num_rule {e : NumE} {t : Ty} (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (old : w.f.old = false) (fit : numFit c w.f b e = true)
    (ty : t.int = true ∨ t = .bool ∨ t = .void) : DeadCorePartRule S c k extra ptr ρ (.num e) t d w prior := by
  intro g st l _ h live carry ok
  exact (part_num_core h live carry (num_ready_all old e) live.settled (num_fit h names e fit).1 ty ok).map fun (v,s) ⟨ha,hl,hc⟩ => ⟨g,Grown.refl _,ha,hl,hc⟩

theorem part_fit {q : Part} {t : Ty} (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (h : partFit S c k b extra ptr w q t = true) :
    DeadCorePartRule S c k extra ptr ρ q t d w prior := by
  have slice : ∀ {q : Place} {wr : Bool} {as : View}, as = .all ∨ as = .cut →
      (!extra && !ptr && Shape.part S k t (.lend q wr as) && views S.D t && (match sees c b w q with | some (.arr ..,_) | some (.list ..,_) | some (_,true) => true | _ => false) && keeps c extra ptr w (.lend q wr as)) = true →
      DeadCorePartRule S c k extra ptr ρ (.lend q wr as) t d w prior := by
    intro q wr as kind h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,shape⟩,view⟩,see⟩,nums⟩ := h
    cases e : sees c b w q with
    | none => rw [e] at see; cases see
    | some u =>
      obtain ⟨u,z⟩ := u
      have hs := sees_use names e
      refine dead_core_part_lend_slice_rule (b := z) (u := u) (fun g st ha _ => hs.1 g st ha) kind ?_ shape view fun g st ha _ => ⟨hs.2 g st ha,keeps_use nums ha⟩
      rw [e] at see
      cases u <;> cases z <;> first | exact ⟨_,_,.inl rfl⟩ | exact ⟨_,_,.inr (.inl rfl)⟩ | exact ⟨0,.void,.inr (.inr rfl)⟩ | cases see
  unfold partFit at h
  split at h
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact num_rule names h.1.1 h.1.2 (numTy_or h.2)
  · rename_i q
    split at h
    · rename_i x e
      have hq : q = ⟨.var x,[]⟩ := by unfold whole at e; split at e <;> cases e; rfl
      subst hq
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      rw [← same_eq _ _ h.2]; exact dead_core_part_take_copy_rule h.1
    · simp only [Bool.and_eq_true,decide_eq_true_eq,simpleTy,Bool.not_eq_true'] at h
      obtain ⟨⟨see,⟨⟨own,view⟩,share⟩,fn⟩,ok⟩ := h
      cases e : sees c b w q with
      | none => rw [e] at see; cases see
      | some u =>
        obtain ⟨u,z⟩ := u
        have hs := sees_use names e
        rw [e] at see
        cases z with
        | true => cases see
        | false =>
          have hu : u = t := same_eq _ _ see
          subst hu
          exact dead_core_part_take_plain_rule (fun g st ha _ => hs.1 g st ha) (fun g st ha _ => hs.2 g st ha) own view share fn ok
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,shape⟩,view⟩,see⟩,nums⟩ := h
    obtain ⟨⟨u,z⟩,e⟩ := Option.isSome_iff_exists.mp see
    have hs := sees_use names e
    exact dead_core_part_lend_one_rule (b := z) (u := u) (fun g st ha _ => hs.1 g st ha) shape view fun g st ha _ => ⟨hs.2 g st ha,keeps_use nums ha⟩
  · exact slice (.inl rfl) h
  · exact slice (.inr rfl) h
  · cases h

theorem parts_fit {ps : List Part} {ts : List Ty} (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (h : partsFit S c k b extra ptr ps ts w = true) :
    DeadCorePartsRules S c k extra ptr ρ d ps ts w prior := by
  induction ps generalizing ts w prior with
  | nil => cases ts with | nil => exact .nil | cons => cases h
  | cons q ps ih =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [partsFit,Bool.and_eq_true] at h
      exact .cons (part_fit names h.1) (ih h.2)

end
end Ku.First
