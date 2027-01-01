import Ku.EventMaskOtherSet
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The exact per-part operation of Judge.does for non-closure def. -/
def defPartJ (extra ptr : Bool) (p : Part) : J Judge.Got := match p with
  | .lend q wr as => if extra then lend q wr false .other else lend q wr false as ptr
  | _ => part p

def defPartsJ (extra ptr : Bool) (l : List Part) : J (List Judge.Got) :=
  l.mapM (defPartJ extra ptr)

theorem defPartsJ_cons (extra ptr : Bool) (p : Part) (l : List Part) (c : Cx) (w : W) :
    defPartsJ extra ptr (p :: l) c w =
      ((defPartJ extra ptr p c w).1 :: (defPartsJ extra ptr l c (defPartJ extra ptr p c w).2).1,
       (defPartsJ extra ptr l c (defPartJ extra ptr p c w).2).2) := by
  unfold defPartsJ
  simp only [List.mapM_cons,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases defPartJ extra ptr p c w
  rfl

/-- A held value is not a variable. The part induction carries both
its strict type and its Said witness, which must still be true after
the later parts have run. -/
def Carried (g : Call) (ρ : Env) (st : St) (l : List (Val × Ty × VF)) : Prop :=
  ∀ v t A, (v,t,A) ∈ l → Fits g.S false g.T v t ∧ Said g ρ st v t A ∧ A.has = .full

/-- Each actual Part.make/defPartJ pair, including preservation of
earlier held values, has a separate E proof obligation. This is not
an assumption of correctness of the entire def event. -/
def PartRule (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) (p : Part) (t : Ty) : Prop :=
  ∀ g st w l, At c g ρ st w.f → LiveBase S g k ρ st → Carried g ρ st l →
    Ok c (defPartJ extra ptr p c w).2 →
    Safe (p.make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartJ extra ptr p c w).2.f ∧
        LiveBase S g' k ρ s ∧ Carried g' ρ s (l ++ [(v,t,(defPartJ extra ptr p c w).1.v)])

inductive PartsRules (S : World) (c : Cx) (k : Nat) (extra ptr : Bool) (ρ : Env) : List Part → List Ty → Prop
  | nil : PartsRules S c k extra ptr ρ [] []
  | cons : PartRule S c k extra ptr ρ p t → PartsRules S c k extra ptr ρ ps ts →
      PartsRules S c k extra ptr ρ (p :: ps) (t :: ts)

/-- The result list keeps exact machine values and actual Judge Got
entries in order, not a guessed common summary. -/
def linked (vs : List Val) (ts : List Ty) (Gs : List Judge.Got) : List (Val × Ty × VF) :=
  (vs.zip ts).zip Gs |>.map fun ((v,t),G) => (v,t,G.v)

theorem linked_cons (v : Val) (t : Ty) (G : Judge.Got) (vs : List Val) (ts : List Ty) (Gs : List Judge.Got) :
    linked (v :: vs) (t :: ts) (G :: Gs) = (v,t,G.v) :: linked vs ts Gs := rfl

/-- Only actual successive prefix states are checked, never arbitrary W.
I must link final acceptance to these checks using error monotonicity. -/
def PartsOk (c : Cx) (extra ptr : Bool) : List Part → W → Prop
  | [], _ => True
  | p :: ps, w => Ok c (defPartJ extra ptr p c w).2 ∧ PartsOk c extra ptr ps (defPartJ extra ptr p c w).2

/-- Exact composition of the list of parts. Ok for the full actual mapM
entails Ok for each consumed prefix (the judge only appends errors). -/
theorem def_parts_live {S : World} {c : Cx} {k : Nat} {extra ptr : Bool} {ρ : Env}
    {ps : List Part} {ts : List Ty} (rules : PartsRules S c k extra ptr ρ ps ts)
    {g : Call} {st : St} {w : W} {l : List (Val × Ty × VF)}
    (h : At c g ρ st w.f) (live : LiveBase S g k ρ st) (carry : Carried g ρ st l)
    (okParts : PartsOk c extra ptr ps w) :
    Safe (makes st ρ ps) fun (vs,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartsJ extra ptr ps c w).2.f ∧ LiveBase S g' k ρ s ∧
        vs.length = ts.length ∧ vs.length = (defPartsJ extra ptr ps c w).1.length ∧
        Carried g' ρ s (l ++ linked vs ts (defPartsJ extra ptr ps c w).1) := by
  induction rules generalizing g st w l with
  | nil =>
    exact ⟨g,Grown.refl _,h,live,rfl,rfl,by simpa [linked,defPartsJ] using carry⟩
  | @cons p t ps ts r rs ih =>
    change Safe ((p.make st ρ .none).bind (fun (v,s) => (makes s ρ ps).bind fun (vs,s') => .ok (v :: vs,s'))) _
    refine Safe.bind (r g st w l h live carry okParts.1) fun (v,s) _ ⟨g1,gr1,ha,hl,hc⟩ => ?_
    refine Safe.bind (ih ha hl hc okParts.2) fun (vs,s') _ ⟨g2,gr2,ha',hl',len1,len2,carry'⟩ => ?_
    rw [defPartsJ_cons]
    exact ⟨g2,gr1.trans gr2,ha',hl',by simp [len1],by simp [len2],by simpa [linked_cons,List.append_assoc] using carry'⟩

theorem carried_append {g : Call} {ρ : Env} {st : St} {l : List (Val × Ty × VF)} {v : Val} {t : Ty} {A : VF}
    (h : Carried g ρ st l) (fit : Fits g.S false g.T v t)
    (said : Said g ρ st v t A) (full : A.has = .full) :
    Carried g ρ st (l ++ [(v,t,A)]) := by
  intro v' t' A' hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h _ _ _ hm
  · cases List.mem_singleton.mp hm; exact ⟨fit,said,full⟩

theorem part_literal_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {extra ptr : Bool} {n : Int} {t : Ty}
    (ty : t.int = true ∨ t = .bool ∨ t = .void) :
    PartRule S c k extra ptr ρ (.num (.lit n)) t := by
  intro g st w l h live carry _
  have said : Said g ρ st (.int n) t ({} : Judge.Got).v :=
    ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩
  exact ⟨g,Grown.refl _,h,live,carried_append carry (.int ty) said rfl⟩

theorem part_fn_rule {S : World} {c : Cx} {k j : Nat} {ρ : Env} {extra ptr : Bool} {p : List Ty} {r : Ty}
    (types : S.params j = p ∧ S.ret j = r) :
    PartRule S c k extra ptr ρ (.fn j) (.fn p r) := by
  intro g st w l h live carry _
  obtain ⟨hp,hr⟩ : g.S.params j = p ∧ g.S.ret j = r := by rw [live.world]; exact types
  have fit : Fits g.S false g.T (.code j []) (.fn p r) := .code (.inl rfl) hp hr (by simp) (by simp)
  have said : Said g ρ st (.code j []) (.fn p r) {has := .full,codes := [j]} := by
    refine ⟨⟨by simp,by simp,by simp [refs],?_,by simp [refs]⟩,by simp [refs]⟩
    intro a ha
    simp [codesOf] at ha
    rw [ha]
    simp
  exact ⟨g,Grown.refl _,h,live,carried_append carry fit said rfl⟩

#print axioms defPartsJ_cons
#print axioms def_parts_live
#print axioms part_literal_rule
#print axioms part_fn_rule
end Ku.Event.Revised
