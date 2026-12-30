import Ku.Life
/-!
# A program that passes the check of lives uses nothing that is gone (in the core)
-/
namespace Ku.Life
set_option autoImplicit false

theorem get_set {A : Abs} {x z : Nat} {v : Option (List Src)} {l : List Src} (h : get (A.set x v) z = some l) :
    (z = x ∧ v = some l) ∨ (z ≠ x ∧ get A z = some l) := by
  unfold get at *
  rw [List.getElem?_set] at h
  split at h
  · rename_i e; subst e
    split at h
    · left; exact ⟨rfl, by simpa using h⟩
    · simp at h
  · rename_i e; exact .inr ⟨fun h => e h.symm, h⟩

theorem get_kill {y z : Nat} {A : Abs} {l : List Src} (h : get (kill y A) z = some l) : get A z = some l ∧ Src.loc y ∉ l := by
  unfold get kill at *
  rw [List.getElem?_map] at h
  cases e : A[z]? with
  | none => simp [e] at h
  | some v => cases v with
    | none => simp [e] at h
    | some m =>
      simp only [e, Option.map_some, Option.join_some] at h
      split at h
      · cases h
      · rename_i hc; cases h; exact ⟨by simp, by simpa using hc⟩

theorem get_join {A B : Abs} {x : Nat} {l : List Src} (h : get (join A B) x = some l) :
    ∃ a b, get A x = some a ∧ get B x = some b ∧ l = a ++ b := by
  unfold get join at *
  rw [List.getElem?_zipWith] at h
  cases ea : A[x]? with
  | none => simp [ea] at h
  | some a => cases eb : B[x]? with
    | none => simp [ea, eb] at h
    | some b => cases a <;> cases b <;> simp [ea, eb, join1] at h ⊢; exact h.symm

theorem le_get {A B : Abs} (h : le A B = true) {x : Nat} {b : List Src} (hb : get B x = some b) :
    ∃ a, get A x = some a ∧ ∀ s ∈ a, s ∈ b := by
  unfold le at h
  have hx : x < B.length := by
    apply Classical.byContradiction; intro hn
    unfold get at hb; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  have := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  rw [hb] at this
  cases ha : get A x with
  | none => rw [ha] at this; cases this
  | some a => rw [ha] at this; exact ⟨a, rfl, by simpa [le1] using this⟩

def Wf (sc : List Nat) (A : Abs) : Prop := ∀ x l, get A x = some l → ∀ y, Src.loc y ∈ l → y ∈ sc
def WfO (sc : List Nat) (o : Option Abs) : Prop := ∀ A, o = some A → Wf sc A

theorem wf_of {sc : List Nat} {A : Abs} (h : wf sc A = true) : Wf sc A := by
  intro x l hx y hy
  unfold get at hx
  cases e : A[x]? with
  | none => simp [e] at hx
  | some v =>
    simp [e] at hx; subst hx
    have := List.all_eq_true.mp h _ (List.mem_of_getElem? e)
    simpa using List.all_eq_true.mp this _ hy

theorem Wf.set {sc : List Nat} {A : Abs} (h : Wf sc A) (x : Nat) {l : List Src} (hl : ∀ y, Src.loc y ∈ l → y ∈ sc) : Wf sc (A.set x (some l)) := by
  intro z m hz y hy
  rcases get_set hz with ⟨_, e⟩ | ⟨_, e⟩
  · cases e; exact hl y hy
  · exact h z m e y hy
theorem Wf.kill {sc : List Nat} {y : Nat} {A : Abs} (h : Wf (y :: sc) A) : Wf sc (kill y A) := by
  intro z m hz w hw
  have ⟨a, b⟩ := get_kill hz
  rcases List.mem_cons.mp (h z m a w hw) with e | e
  · subst e; exact absurd hw b
  · exact e
theorem WfO.kill {sc : List Nat} {y : Nat} {o : Option Abs} (h : WfO (y :: sc) o) : WfO sc (o.map (kill y)) := by
  intro A e
  cases o with
  | none => cases e
  | some B => cases e; exact (h B rfl).kill
theorem WfO.none {sc : List Nat} : WfO sc none := fun _ e => by cases e
theorem WfO.some {sc : List Nat} {A : Abs} (h : Wf sc A) : WfO sc (some A) := fun _ e => by cases e; exact h
theorem Wf.join {sc : List Nat} {A B : Abs} (h : Wf sc A) (h' : Wf sc B) : Wf sc (join A B) := by
  intro x l hx y hy
  obtain ⟨a, b, ha, hb, rfl⟩ := get_join hx
  rcases List.mem_append.mp hy with e | e
  · exact h x a ha y e
  · exact h' x b hb y e
theorem WfO.meet {sc : List Nat} {a b : Option Abs} (h : WfO sc a) (h' : WfO sc b) : WfO sc (meet a b) := by
  cases a <;> cases b
  · exact .none
  · exact h'
  · exact h
  · exact .some ((h _ rfl).join (h' _ rfl))
theorem Wf.srcs {Γ : List Kind} {sc : List Nat} {A : Abs} (h : Wf sc A) {x : Nat} {l : List Src} (hl : srcs Γ A x = some l) :
    ∀ y, Src.loc y ∈ l → y ∈ sc := by
  unfold Life.srcs at hl
  split at hl
  · cases hl; intro y hy; simp at hy
  · exact h x l hl

section
variable {pr : Prog} {Γ : List Kind} {frm : List Nat}

theorem keep_wf {sc : List Nat} {A : Abs} {c y : Nat} {o : Out} (h : keep Γ sc A c y = some o) (w : Wf sc A) : WfO sc o.n ∧ o.b = none ∧ o.c = none := by
  unfold keep at h
  split at h
  · rename_i l m hl hm
    repeat' split at h
    all_goals first | (cases h; done) | skip
    · cases h; exact ⟨.some w, rfl, rfl⟩
    · cases h
      refine ⟨.some (w.set c ?_), rfl, rfl⟩
      intro z hz
      rcases List.mem_append.mp hz with e | e
      · exact w.srcs hl z e
      · exact w y m hm z e
  · cases h

theorem chk_wf (s : Stmt) : ∀ (sc : List Nat) (A : Abs) (o : Out), chk pr Rule.all Γ frm sc s A = some o → Wf sc A →
    WfO sc o.n ∧ WfO sc o.b ∧ WfO sc o.c := by
  induction s with
  | skip => intro sc A o h w; cases h; exact ⟨.some w, .none, .none⟩
  | brk => intro sc A o h w; cases h; exact ⟨.none, .some w, .none⟩
  | cont => intro sc A o h w; cases h; exact ⟨.none, .none, .some w⟩
  | seq a b iha ihb =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i B x y ea
      have ⟨h1, h2, h3⟩ := iha _ _ _ ea w
      split at h
      · rename_i n x' y' eb
        have ⟨g1, g2, g3⟩ := ihb _ _ _ eb (h1 _ rfl)
        cases h; exact ⟨g1, h2.meet g2, h3.meet g3⟩
      · cases h
    · exact iha _ _ _ h w
  | choice a b iha ihb =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i ea eb
      have ⟨h1, h2, h3⟩ := iha _ _ _ ea w
      have ⟨g1, g2, g3⟩ := ihb _ _ _ eb w
      cases h; exact ⟨h1.meet g1, h2.meet g2, h3.meet g3⟩
    · cases h
  | block y s ih =>
    intro sc A o h w
    unfold chk at h
    split at h
    · split at h
      · rename_i e
        have ⟨h1, h2, h3⟩ := ih _ _ _ e (Wf.set (fun x l hx z hz => List.mem_cons_of_mem _ (w x l hx z hz)) y (by simp))
        cases h; exact ⟨h1.kill, h2.kill, h3.kill⟩
      · cases h
    · cases h
  | loop I s ih =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i hc
      have hw : Wf sc I := wf_of (by simpa [Rule.all] using (Bool.and_eq_true_iff.mp hc).2)
      split at h
      · rename_i e
        have ⟨_, h2, _⟩ := ih _ _ _ e hw
        split at h
        · cases h; exact ⟨(WfO.some hw).meet h2, .none, .none⟩
        · cases h
      · cases h
    · cases h
  | ret x =>
    intro sc A o h w
    unfold chk at h
    split at h
    · split at h
      · cases h; exact ⟨.none, .none, .none⟩
      · cases h
    · cases h
  | slice x y =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i hc; cases h
      refine ⟨.some (w.set x ?_), .none, .none⟩
      intro z hz; simp at hz; subst hz; simpa using (Bool.and_eq_true_iff.mp hc).2
    · cases h
  | copy x y =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i l hl
      split at h
      · cases h; exact ⟨.some (w.set x (w y l hl)), .none, .none⟩
      · cases h
    · cases h
  | store c k y =>
    intro sc A o h w
    have := keep_wf (o := o) (by simpa only [chk] using h) w
    obtain ⟨a, b, c⟩ := this
    rw [b, c]; exact ⟨a, .none, .none⟩
  | storep c k y =>
    intro sc A o h w
    obtain ⟨a, b, c⟩ := keep_wf (o := o) (by simpa only [chk, Rule.all, ite_true] using h) w
    rw [b, c]; exact ⟨a, .none, .none⟩
  | load x c k =>
    intro sc A o h w
    unfold chk at h
    split at h
    · rename_i l hl
      split at h
      · cases h; exact ⟨.some (w.set x (w.srcs hl)), .none, .none⟩
      · cases h
    · cases h
  | loadp x c k =>
    intro sc A o h w
    simp only [chk, Rule.all, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i l hl
      split at h
      · cases h; exact ⟨.some (w.set x (w.srcs hl)), .none, .none⟩
      · cases h
    · cases h
  | gput g y =>
    intro sc A o h w
    unfold chk at h
    split at h
    · cases h; exact ⟨.some w, .none, .none⟩
    · cases h
  | gget x g =>
    intro sc A o h w
    unfold chk at h
    split at h
    · cases h; exact ⟨.some (w.set x (by simp)), .none, .none⟩
    · cases h
  | use x =>
    intro sc A o h w
    unfold chk at h
    split at h
    · cases h; exact ⟨.some w, .none, .none⟩
    · cases h
  | call x f ys =>
    intro sc A o h w
    unfold chk at h
    split at h
    · split at h
      · cases h
        refine ⟨.some (w.set x ?_), .none, .none⟩
        intro z hz
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hz
        cases e : srcs Γ A (ys.getD j 0) with
        | none => rw [e] at hj; simp at hj
        | some l => rw [e] at hj; exact w.srcs e z hj
      · cases h
    · cases h
end

/-! ## How runs and the check belong together -/
def Own (Γ : List Kind) (sc : List Nat) (c : Nat) : Prop := c ∈ sc ∨ isK Γ c .lent = true
def den (ρ : Vars) (P : Nat → Nat → Prop) : Src → Nat → Prop
  | .loc y, l => ρ y = some l
  | .par i, l => P i l
def Allow (k : Nat) (ρ : Vars) (P : Nat → Nat → Prop) (ls : List Src) (v : Val) : Prop :=
  ∀ l, v = some l → l < k ∨ ∃ s ∈ ls, den ρ P s l
structure Inv (k : Nat) (Γ : List Kind) (P : Nat → Nat → Prop) (sc : List Nat) (A : Abs) (st : State) (ρ : Vars) : Prop where
  kn : k ≤ st.next
  stat : ∀ l, l < k → st.live l = true
  glob : ∀ g l, st.glob g = some l → l < k
  own : ∀ c, Own Γ sc c → ∃ l, ρ c = some l ∧ st.live l = true ∧ l < st.next
  inj : ∀ c d, Own Γ sc c → Own Γ sc d → ρ c = ρ d → c = d
  par : ∀ i l, P i l → st.live l = true ∧ l < st.next
  view : ∀ x ls, isK Γ x .view = true → get A x = some ls → Allow k ρ P ls (ρ x)
  cell : ∀ c ls l j, Own Γ sc c → srcs Γ A c = some ls → ρ c = some l → Allow k ρ P ls (st.cells l j)
structure Fr (Γ : List Kind) (sc : List Nat) (ρ : Vars) (st st' : State) : Prop where
  next : st.next ≤ st'.next
  live : ∀ l, l < st.next → st'.live l = st.live l
  cell : ∀ l, l < st.next → (∀ c, Own Γ sc c → ρ c ≠ some l) → st'.cells l = st.cells l
def Agree (Γ : List Kind) (sc : List Nat) (ρ ρ' : Vars) : Prop := ∀ c, Own Γ sc c → ρ' c = ρ c
def Post (k : Nat) (Γ : List Kind) (P : Nat → Nat → Prop) (sc : List Nat) (st : State) (ρ : Vars) (o : Option Abs) (st' : State) (ρ' : Vars) : Prop :=
  ∃ B, o = some B ∧ Inv k Γ P sc B st' ρ' ∧ Fr Γ sc ρ st st' ∧ Agree Γ sc ρ ρ'
structure Ret (k : Nat) (Γ : List Kind) (P : Nat → Nat → Prop) (frm : List Nat) (sc : List Nat) (st : State) (ρ : Vars) (st' : State) (v : Val) : Prop where
  fr : Fr Γ sc ρ st st'
  glob : ∀ g l, st'.glob g = some l → l < k
  cell : ∀ c l j, isK Γ c .lent = true → ρ c = some l → ∀ m, st'.cells l j = some m → m < k ∨ P c m
  val : ∀ l, v = some l → l < k ∨ ∃ i ∈ frm, P i l
def Good (k : Nat) (Γ : List Kind) (P : Nat → Nat → Prop) (frm : List Nat) (sc : List Nat) (st : State) (ρ : Vars) (o : Out) : Res → Prop
  | .ok s r => Post k Γ P sc st ρ o.n s r
  | .brk s r => Post k Γ P sc st ρ o.b s r
  | .cont s r => Post k Γ P sc st ρ o.c s r
  | .ret s v => Ret k Γ P frm sc st ρ s v
  | .bad => False
  | .out => True

theorem Allow.mono {k : Nat} {ρ : Vars} {P : Nat → Nat → Prop} {a b : List Src} {v : Val} (h : Allow k ρ P a v) (hab : ∀ s ∈ a, s ∈ b) : Allow k ρ P b v := by
  intro l hl
  rcases h l hl with e | ⟨s, hs, hd⟩
  · exact .inl e
  · exact .inr ⟨s, hab s hs, hd⟩
theorem Allow.env {k : Nat} {ρ ρ' : Vars} {P : Nat → Nat → Prop} {a : List Src} {v : Val} (h : Allow k ρ P a v)
    (hab : ∀ y, Src.loc y ∈ a → ρ' y = ρ y) : Allow k ρ' P a v := by
  intro l hl
  rcases h l hl with e | ⟨s, hs, hd⟩
  · exact .inl e
  · refine .inr ⟨s, hs, ?_⟩
    cases s with
    | loc y => simpa [den, hab y hs] using hd
    | par i => exact hd
theorem Fr.refl {Γ : List Kind} {sc : List Nat} {ρ : Vars} {st : State} : Fr Γ sc ρ st st := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Fr.trans {Γ : List Kind} {sc : List Nat} {ρ ρ' : Vars} {a b c : State} (h : Fr Γ sc ρ a b) (h' : Fr Γ sc ρ' b c) (g : Agree Γ sc ρ ρ') : Fr Γ sc ρ a c := by
  have := h.next; have := h'.next
  refine ⟨by omega, fun l hl => ?_, fun l hl hn => ?_⟩
  · rw [h'.live l (by omega), h.live l hl]
  · rw [h'.cell l (by omega) (fun c hc => by rw [g c hc]; exact hn c hc), h.cell l hl hn]
theorem Agree.refl {Γ : List Kind} {sc : List Nat} {ρ : Vars} : Agree Γ sc ρ ρ := fun _ _ => rfl
theorem Good.after {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {frm sc : List Nat} {a b : State} {ρ ρ' : Vars} {o : Out} {r : Res}
    (h : Good k Γ P frm sc b ρ' o r) (f : Fr Γ sc ρ a b) (g : Agree Γ sc ρ ρ') : Good k Γ P frm sc a ρ o r := by
  have post : ∀ {x s r}, Post k Γ P sc b ρ' x s r → Post k Γ P sc a ρ x s r := by
    rintro x s r ⟨B, e, i, f', g'⟩
    exact ⟨B, e, i, f.trans f' g, fun c hc => (g' c hc).trans (g c hc)⟩
  cases r with
  | ok => exact post h
  | brk => exact post h
  | cont => exact post h
  | ret s v => exact ⟨f.trans h.fr g, h.glob, fun c l j hc hl => h.cell c l j hc (by rw [g c (.inr hc)]; exact hl), h.val⟩
  | bad => exact h
  | out => trivial

theorem Inv.weak {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A B : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    (hab : ∀ x b, get B x = some b → ∃ a, get A x = some a ∧ ∀ s ∈ a, s ∈ b) : Inv k Γ P sc B st ρ := by
  refine { h with view := fun x ls hx hl => ?_, cell := fun c ls l j hc hl hr => ?_ }
  · obtain ⟨a, ha, hs⟩ := hab x ls hl
    exact (h.view x a hx ha).mono hs
  · unfold srcs at hl
    split at hl
    · rename_i hk; exact h.cell c ls l j hc (by unfold srcs; rw [ite_eq_left hk]; exact hl) hr
    · rename_i hk
      obtain ⟨a, ha, hs⟩ := hab c ls hl
      exact (h.cell c a l j hc (by unfold srcs; rw [ite_eq_right hk]; exact ha) hr).mono hs
theorem Inv.meetL {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {b : Option Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ) :
    ∃ B, meet (some A) b = some B ∧ Inv k Γ P sc B st ρ := by
  cases b with
  | none => exact ⟨A, rfl, h⟩
  | some b => exact ⟨_, rfl, h.weak fun x l hl => by obtain ⟨a, b, ha, _, rfl⟩ := get_join hl; exact ⟨a, ha, fun s hs => List.mem_append_left _ hs⟩⟩
theorem Inv.meetR {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {b : Option Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ) :
    ∃ B, meet b (some A) = some B ∧ Inv k Γ P sc B st ρ := by
  cases b with
  | none => exact ⟨A, rfl, h⟩
  | some b => exact ⟨_, rfl, h.weak fun x l hl => by obtain ⟨a, b, _, hb, rfl⟩ := get_join hl; exact ⟨b, hb, fun s hs => List.mem_append_right _ hs⟩⟩
theorem Post.left {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {st s : State} {ρ r : Vars} {a b : Option Abs}
    (h : Post k Γ P sc st ρ a s r) : Post k Γ P sc st ρ (meet a b) s r := by
  obtain ⟨B, rfl, i, f, g⟩ := h
  obtain ⟨C, e, i⟩ := i.meetL (b := b); exact ⟨C, e, i, f, g⟩
theorem Post.right {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {st s : State} {ρ r : Vars} {a b : Option Abs}
    (h : Post k Γ P sc st ρ b s r) : Post k Γ P sc st ρ (meet a b) s r := by
  obtain ⟨B, rfl, i, f, g⟩ := h
  obtain ⟨C, e, i⟩ := i.meetR (b := a); exact ⟨C, e, i, f, g⟩

theorem kind_ne {Γ : List Kind} {x y : Nat} {a b : Kind} (hx : isK Γ x a = true) (hy : isK Γ y b = true) (h : a ≠ b) : x ≠ y := by
  rintro rfl
  simp only [isK, beq_iff_eq] at hx hy
  rw [hx] at hy; exact h (Option.some.inj hy)
def Mems (Γ : List Kind) (sc : List Nat) : Prop := ∀ y ∈ sc, isK Γ y .mem = true
theorem own_ne {Γ : List Kind} {sc : List Nat} (hs : Mems Γ sc) {x c : Nat} (hx : isK Γ x .view = true) (hc : Own Γ sc c) : c ≠ x := by
  rcases hc with h | h
  · exact kind_ne (hs c h) hx (by decide)
  · exact kind_ne h hx (by decide)
/-- A variable that is a view gets another one. -/
theorem Inv.assign {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    (hs : Mems Γ sc) (w : Wf sc A) {x : Nat} (hx : isK Γ x .view = true) {v : Val} {l : List Src} (hl : ∀ y, Src.loc y ∈ l → y ∈ sc) (hv : Allow k ρ P l v) :
    Inv k Γ P sc (A.set x (some l)) st (ρ.set x v) := by
  have same : ∀ c, Own Γ sc c → (ρ.set x v) c = ρ c := fun c hc => by simp [Vars.set, own_ne hs hx hc]
  refine ⟨h.kn, h.stat, h.glob, fun c hc => by rw [same c hc]; exact h.own c hc, fun c d hc hd => by rw [same c hc, same d hd]; exact h.inj c d hc hd, h.par, ?_, ?_⟩
  · intro z ls hz hg
    rcases get_set hg with ⟨rfl, e⟩ | ⟨hne, e⟩
    · cases e
      simp only [Vars.set, ite_true]
      exact hv.env fun y hy => same y (.inl (hl y hy))
    · simp only [Vars.set, ite_eq_right hne]
      exact (h.view z ls hz e).env fun y hy => same y (.inl (w z ls e y hy))
  · intro c ls m j hc hg hr
    rw [same c hc] at hr
    have hg' : srcs Γ A c = some ls := by
      unfold srcs at hg ⊢
      split at hg
      · rename_i hk; rw [ite_eq_left hk]; exact hg
      · rename_i hk; rw [ite_eq_right hk]
        rcases get_set hg with ⟨e, _⟩ | ⟨_, e⟩
        · exact absurd e (own_ne hs hx hc)
        · exact e
    exact (h.cell c ls m j hc hg' hr).env fun y hy => same y (.inl (w.srcs hg' y hy))
theorem agree_set {Γ : List Kind} {sc : List Nat} (hs : Mems Γ sc) {x : Nat} (hx : isK Γ x .view = true) (ρ : Vars) (v : Val) : Agree Γ sc ρ (ρ.set x v) :=
  fun c hc => by simp [Vars.set, own_ne hs hx hc]
theorem Allow.live {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ) {l : List Src}
    (hl : ∀ y, Src.loc y ∈ l → y ∈ sc) {v : Val} (hv : Allow k ρ P l v) : fine st v = true := by
  cases v with
  | none => rfl
  | some m =>
    rcases hv m rfl with e | ⟨s, hs, hd⟩
    · exact h.stat m e
    · cases s with
      | loc y =>
        obtain ⟨l', e, hl', _⟩ := h.own y (.inl (hl y hs))
        rw [show ρ y = some m from hd] at e; cases e; exact hl'
      | par i => exact (h.par i m hd).1
theorem coin_inv {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ) :
    Inv k Γ P sc A st.coin.2 ρ ∧ Fr Γ sc ρ st st.coin.2 := by
  unfold State.coin
  split
  · exact ⟨h, .refl⟩
  · exact ⟨⟨h.kn, h.stat, h.glob, h.own, h.inj, h.par, h.view, h.cell⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-! ## Where a block begins and ends -/
theorem Inv.enter {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    (w : Wf sc A) {y : Nat} (hy : isK Γ y .mem = true) (hn : y ∉ sc) :
    Inv k Γ P (y :: sc) (A.set y (some [])) st.new (ρ.set y (some st.next)) := by
  have hkn := h.kn
  have hyl : ¬ isK Γ y .lent = true := fun e => kind_ne hy e (by decide) rfl
  have cases_own : ∀ c, Own Γ (y :: sc) c → c = y ∨ (c ≠ y ∧ Own Γ sc c) := by
    intro c hc
    rcases hc with hc | hc
    · rcases List.mem_cons.mp hc with e | e
      · exact .inl e
      · exact .inr ⟨fun e' => hn (e' ▸ e), .inl e⟩
    · exact .inr ⟨fun e' => hyl (e' ▸ hc), .inr hc⟩
  have at_y : (ρ.set y (some st.next)) y = some st.next := by simp [Vars.set]
  have at_c : ∀ c, c ≠ y → (ρ.set y (some st.next)) c = ρ c := fun c hc => by simp [Vars.set, hc]
  have live' : ∀ l, l < st.next → st.new.live l = st.live l := fun l hl => by
    have : l ≠ st.next := by omega
    simp [State.new, this]
  have env : ∀ x l, get A x = some l → ∀ z, Src.loc z ∈ l → (ρ.set y (some st.next)) z = ρ z := fun x l hx z hz =>
    at_c z fun e => hn (e ▸ w x l hx z hz)
  have old : ∀ c, Own Γ sc c → ∀ l, ρ c = some l → l ≠ st.next := by
    intro c hc l hl
    obtain ⟨m, e, _, hm⟩ := h.own c hc
    rw [hl] at e; cases e; omega
  refine ⟨?_, ?_, h.glob, ?_, ?_, ?_, ?_, ?_⟩
  · show k ≤ st.next + 1; omega
  · intro l hl; rw [live' l (by omega)]; exact h.stat l hl
  · intro c hc
    rcases cases_own c hc with rfl | ⟨hc', ho⟩
    · exact ⟨st.next, at_y, by simp [State.new], Nat.lt_succ_self _⟩
    · obtain ⟨l, e, hl, hlt⟩ := h.own c ho
      exact ⟨l, by rw [at_c c hc', e], by rw [live' l hlt, hl], Nat.lt_succ_of_lt hlt⟩
  · intro c d hc hd e
    rcases cases_own c hc with rfl | ⟨hc', ho⟩ <;> rcases cases_own d hd with e2 | ⟨hd', ho'⟩
    · exact e2.symm
    · rw [at_y, at_c d hd'] at e; exact absurd rfl (old d ho' _ e.symm)
    · subst e2; rw [at_y, at_c c hc'] at e; exact absurd rfl (old c ho _ e)
    · rw [at_c c hc', at_c d hd'] at e; exact h.inj c d ho ho' e
  · intro i l hl
    obtain ⟨a, b⟩ := h.par i l hl
    exact ⟨by rw [live' l b, a], Nat.lt_succ_of_lt b⟩
  · intro x ls hx hg
    have hxy : x ≠ y := kind_ne hx hy (by decide)
    rcases get_set hg with ⟨e, _⟩ | ⟨_, e⟩
    · exact absurd e hxy
    · rw [at_c x hxy]; exact (h.view x ls hx e).env (env x ls e)
  · intro c ls l j hc hg hr
    rcases cases_own c hc with rfl | ⟨hc', ho⟩
    · rw [at_y] at hr; cases hr
      intro m hm; simp [State.new] at hm
    · rw [at_c c hc'] at hr
      have hl := old c ho l hr
      have hg' : srcs Γ A c = some ls := by
        unfold srcs at hg ⊢
        split at hg
        · rename_i hk; rw [ite_eq_left hk]; exact hg
        · rename_i hk; rw [ite_eq_right hk]
          rcases get_set hg with ⟨e, _⟩ | ⟨_, e⟩
          · exact absurd e hc'
          · exact e
      have := h.cell c ls l j ho hg' hr
      simp only [State.new, ite_eq_right hl]
      exact this.env fun z hz => at_c z fun e => hn (e ▸ w.srcs hg' z hz)

/-- A change that is allowed as seen from inside a block is allowed as seen from outside. -/
theorem Fr.exit {Γ : List Kind} {sc : List Nat} {ρ : Vars} {st s : State} {y : Nat} (hn : y ∉ sc) (hyl : ¬ isK Γ y .lent = true)
    (f : Fr Γ (y :: sc) (ρ.set y (some st.next)) st.new s) : Fr Γ sc ρ st (s.gone st.next) := by
  have hnx : st.next + 1 ≤ s.next := f.next
  refine ⟨show st.next ≤ s.next by omega, fun l hl => ?_, fun l hl hc => ?_⟩
  · have : l ≠ st.next := by omega
    simp only [State.gone, ite_eq_right this]
    rw [f.live l (Nat.lt_succ_of_lt hl)]; simp [State.new, this]
  · have : l ≠ st.next := by omega
    show s.cells l = _
    rw [f.cell l (Nat.lt_succ_of_lt hl)]
    · simp [State.new, this]
    · intro c ho e
      by_cases hcy : c = y
      · subst hcy; simp [Vars.set] at e; omega
      · simp only [Vars.set, ite_eq_right hcy] at e
        refine hc c ?_ e
        rcases ho with ho | ho
        · exact .inl ((List.mem_cons.mp ho).resolve_left hcy)
        · exact .inr ho

theorem Post.exit {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st s : State} {ρ r : Vars} {y : Nat} {o : Option Abs}
    (h : Inv k Γ P sc A st ρ) (hy : isK Γ y .mem = true) (hn : y ∉ sc) (w : WfO (y :: sc) o)
    (p : Post k Γ P (y :: sc) st.new (ρ.set y (some st.next)) o s r) : Post k Γ P sc st ρ (o.map (kill y)) (s.gone st.next) r := by
  obtain ⟨B, rfl, i, f, g⟩ := p
  have hkn := h.kn
  have hyl : ¬ isK Γ y .lent = true := fun e => kind_ne hy e (by decide) rfl
  have up : ∀ c, Own Γ sc c → Own Γ (y :: sc) c := fun c hc => hc.imp (List.mem_cons_of_mem _) id
  have ne : ∀ c, Own Γ sc c → c ≠ y := fun c hc e => by subst e; exact hc.elim hn hyl
  have ry : r y = some st.next := by rw [g y (.inl List.mem_cons_self)]; simp [Vars.set]
  have rc : ∀ c, Own Γ sc c → r c = ρ c := fun c hc => by rw [g c (up c hc)]; simp [Vars.set, ne c hc]
  have f' := f.exit hn hyl
  have hnx : st.next + 1 ≤ s.next := f.next
  have gl : ∀ l, l ≠ st.next → (s.gone st.next).live l = s.live l := fun l hl => by simp [State.gone, hl]
  refine ⟨kill y B, rfl, ⟨i.kn, ?_, i.glob, ?_, fun c d hc hd => i.inj c d (up c hc) (up d hd), ?_, ?_, ?_⟩, f', rc⟩
  · intro l hl; rw [gl l (by omega)]; exact i.stat l hl
  · intro c hc
    obtain ⟨l, e, hl, hlt⟩ := i.own c (up c hc)
    refine ⟨l, e, ?_, hlt⟩
    rw [gl l fun e' => ne c hc (i.inj c y (up c hc) (.inl List.mem_cons_self) (by rw [e, ry, e']))]; exact hl
  · intro j l hl
    have := (h.par j l hl).2
    rw [gl l (by omega)]; exact i.par j l hl
  · intro x ls hx hg
    exact i.view x ls hx (get_kill hg).1
  · intro c ls l j hc hg hr
    refine i.cell c ls l j (up c hc) ?_ hr
    unfold srcs at hg ⊢
    split at hg
    · rename_i hk; rw [ite_eq_left hk]; exact hg
    · rename_i hk; rw [ite_eq_right hk]; exact (get_kill hg).1

theorem Good.exit {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {frm sc : List Nat} {A : Abs} {st : State} {ρ : Vars} {y : Nat} {o : Out} {res : Res}
    (h : Inv k Γ P sc A st ρ) (hy : isK Γ y .mem = true) (hn : y ∉ sc) (w : WfO (y :: sc) o.n ∧ WfO (y :: sc) o.b ∧ WfO (y :: sc) o.c)
    (p : Good k Γ P frm (y :: sc) st.new (ρ.set y (some st.next)) o res) :
    Good k Γ P frm sc st ρ ⟨o.n.map (kill y), o.b.map (kill y), o.c.map (kill y)⟩ (res.end st.next) := by
  have hyl : ¬ isK Γ y .lent = true := fun e => kind_ne hy e (by decide) rfl
  cases res with
  | ok => exact Post.exit h hy hn w.1 p
  | brk => exact Post.exit h hy hn w.2.1 p
  | cont => exact Post.exit h hy hn w.2.2 p
  | ret s v =>
    refine ⟨p.fr.exit hn hyl, p.glob, fun c l j hc hl => p.cell c l j hc ?_, p.val⟩
    have : c ≠ y := fun e => hyl (e ▸ hc)
    simp [Vars.set, this, hl]
  | bad => exact p
  | out => trivial

/-- Storing into a `mem` of its own. -/
theorem Inv.put {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    (hs : Mems Γ sc) {c l : Nat} (hc : Own Γ sc c) (hl : ρ c = some l) {B : Abs} {v : Val} {m : Nat}
    (hB : ∀ x, x ≠ c → ∀ ls, get B x = some ls → get A x = some ls)
    (hB' : ∀ ls, srcs Γ B c = some ls → Allow k ρ P ls v ∧ ∃ a, srcs Γ A c = some a ∧ ∀ s ∈ a, s ∈ ls) : Inv k Γ P sc B (st.put l m v) ρ := by
  refine ⟨h.kn, h.stat, h.glob, h.own, h.inj, h.par, ?_, ?_⟩
  · intro x ls hx hg
    exact h.view x ls hx (hB x (own_ne hs hx hc).symm ls hg)
  · intro d ls n j hd hg hr
    by_cases hdc : d = c
    · subst hdc
      rw [hl] at hr; cases hr
      obtain ⟨hv, a, ha, hs'⟩ := hB' ls hg
      simp only [State.put, ite_true]
      split
      · exact hv
      · exact (h.cell d a _ j hd ha hl).mono hs'
    · have : n ≠ l := fun e => hdc (h.inj d c hd hc (by rw [hr, hl, e]))
      simp only [State.put, ite_eq_right this]
      refine h.cell d ls n j hd ?_ hr
      unfold srcs at hg ⊢
      split at hg
      · rename_i hk; rw [ite_eq_left hk]; exact hg
      · rename_i hk; rw [ite_eq_right hk]; exact hB d hdc ls hg
theorem fr_put {Γ : List Kind} {sc : List Nat} {ρ : Vars} {st : State} {c l m : Nat} {v : Val} (hc : Own Γ sc c) (hl : ρ c = some l) : Fr Γ sc ρ st (st.put l m v) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun n _ hn => by have : n ≠ l := fun e => hn c hc (by rw [hl, e]); simp [State.put, this]⟩

/-! ## Calls -/
theorem get_start {fn : Fun} {i : Nat} {ls : List Src} (h : get (start fn) i = some ls) :
    isK fn.kinds i .view = true ∧ ls = if i < fn.params then [.par i] else [] := by
  unfold get start at h
  rw [List.getElem?_map] at h
  by_cases hi : i < fn.kinds.length
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.join_some] at h
    split at h
    · rename_i e; cases h; exact ⟨by simp [isK, e], rfl⟩
    · cases h
  · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h
theorem start_wf (fn : Fun) : Wf [] (start fn) := by
  intro x l h y hy
  rw [(get_start h).2] at hy
  split at hy <;> simp at hy

/-- Where the arguments come from. -/
def Arg (Γ : List Kind) (P : Nat → Nat → Prop) (A : Abs) (ρ : Vars) (ys : List Nat) (j l : Nat) : Prop :=
  ∃ s ∈ (srcs Γ A (ys.getD j 0)).getD [], den ρ P s l
def args (ρ : Vars) (ys : List Nat) : Vars := fun j => (ys[j]?).bind ρ
structure CallOk (Γ : List Kind) (sc : List Nat) (A : Abs) (fn : Fun) (ys : List Nat) : Prop where
  len : ys.length = fn.params
  arg : ∀ j, j < ys.length → argOk Γ sc A fn.kinds[j]? (ys.getD j 0) = true
  apart : ∀ i j, i < ys.length → j < ys.length → i ≠ j → isK fn.kinds j .lent = true → ys.getD i 0 ≠ ys.getD j 0
  lent : ∀ i, isK fn.kinds i .lent = true → i < fn.params

theorem args_at {ρ : Vars} {ys : List Nat} {j : Nat} (h : j < ys.length) : args ρ ys j = ρ (ys.getD j 0) := by
  simp [args, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

theorem CallOk.own {Γ : List Kind} {sc : List Nat} {A : Abs} {fn : Fun} {ys : List Nat} (c : CallOk Γ sc A fn ys) {j : Nat} (h : isK fn.kinds j .lent = true) :
    j < ys.length ∧ Own Γ sc (ys.getD j 0) ∧ ∃ l, srcs Γ A (ys.getD j 0) = some l := by
  have hj : j < ys.length := by rw [c.len]; exact c.lent j h
  have := c.arg j hj
  rw [show fn.kinds[j]? = some .lent by simpa [isK] using h] at this
  simp only [argOk, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
  exact ⟨hj, this.2, Option.isSome_iff_exists.mp this.1⟩

theorem Inv.call {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    (w : Wf sc A) {fn : Fun} {ys : List Nat} (co : CallOk Γ sc A fn ys) : Inv k fn.kinds (Arg Γ P A ρ ys) [] (start fn) st (args ρ ys) := by
  have ow : ∀ c, Own fn.kinds [] c → isK fn.kinds c .lent = true := fun c hc => hc.resolve_left (by simp)
  refine ⟨h.kn, h.stat, h.glob, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨hj, ho, _⟩ := co.own (ow c hc)
    rw [args_at hj]; exact h.own _ ho
  · intro c d hc hd e
    obtain ⟨hj, ho, _⟩ := co.own (ow c hc)
    obtain ⟨hj', ho', _⟩ := co.own (ow d hd)
    rw [args_at hj, args_at hj'] at e
    apply Classical.byContradiction; intro hne
    exact co.apart c d hj hj' hne (ow d hd) (h.inj _ _ ho ho' e)
  · rintro i l ⟨s, hs, hd⟩
    cases e : srcs Γ A (ys.getD i 0) with
    | none => rw [e] at hs; simp at hs
    | some ls =>
      rw [e] at hs
      cases s with
      | loc y =>
        obtain ⟨m, e', a, b⟩ := h.own y (.inl (w.srcs e y hs))
        rw [show ρ y = some l from hd] at e'; cases e'; exact ⟨a, b⟩
      | par i => exact h.par i l hd
  · intro x ls hx hg
    rw [(get_start hg).2]
    split
    · rename_i hp
      rw [← co.len] at hp
      have ha := co.arg x hp
      rw [show fn.kinds[x]? = some .view by simpa [isK] using hx] at ha
      simp only [argOk, Bool.and_eq_true] at ha
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ha.1
      have hv := ha.2
      have hnl : ¬ isK Γ (ys.getD x 0) .lent = true := fun e => kind_ne hv e (by decide) rfl
      rw [args_at hp]
      intro l hl
      have hm' := hm
      unfold srcs at hm'; rw [ite_eq_right hnl] at hm'
      rcases h.view _ m hv hm' l hl with e | ⟨s, hs, hd⟩
      · exact .inl e
      · exact .inr ⟨.par x, by simp, s, by rw [hm]; exact hs, hd⟩
    · rename_i hp
      intro l hl
      rw [← co.len] at hp
      rw [args, List.getElem?_eq_none (by omega)] at hl; cases hl
  · intro c ls l j hc hg hr
    obtain ⟨hj, ho, m, hm⟩ := co.own (ow c hc)
    unfold srcs at hg; rw [ite_eq_left (ow c hc)] at hg; cases hg
    rw [args_at hj] at hr
    intro n hn
    rcases h.cell _ m l j ho hm hr n hn with e | ⟨s, hs, hd⟩
    · exact .inl e
    · exact .inr ⟨.par c, by simp, s, by rw [hm]; exact hs, hd⟩

theorem Inv.back {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {sc : List Nat} {A : Abs} {st s : State} {ρ : Vars} (h : Inv k Γ P sc A st ρ)
    {fn : Fun} {ys : List Nat} (co : CallOk Γ sc A fn ys) (f : Fr fn.kinds [] (args ρ ys) st s) (hg : ∀ g l, s.glob g = some l → l < k)
    (hc : ∀ c l j, isK fn.kinds c .lent = true → args ρ ys c = some l → ∀ m, s.cells l j = some m → m < k ∨ Arg Γ P A ρ ys c m) :
    Inv k Γ P sc A s ρ ∧ Fr Γ sc ρ st s := by
  have hkn := h.kn
  have hnx := f.next
  refine ⟨⟨by omega, fun l hl => ?_, hg, ?_, h.inj, ?_, h.view, ?_⟩, ⟨hnx, f.live, ?_⟩⟩
  · rw [f.live l (by omega)]; exact h.stat l hl
  · intro c ho
    obtain ⟨l, e, a, b⟩ := h.own c ho
    exact ⟨l, e, by rw [f.live l b, a], by omega⟩
  · intro i l hl
    obtain ⟨a, b⟩ := h.par i l hl
    exact ⟨by rw [f.live l b, a], by omega⟩
  · intro c ls l j ho hs hr
    by_cases hex : ∃ i, isK fn.kinds i .lent = true ∧ args ρ ys i = some l
    · obtain ⟨i, hi, hl⟩ := hex
      obtain ⟨hj, ho', _⟩ := co.own hi
      have hl' := hl
      rw [args_at hj] at hl'
      have := h.inj _ _ ho' ho (by rw [hl', hr])
      intro m hm
      rcases hc i l j hi hl m hm with e | ⟨s', hs', hd⟩
      · exact .inl e
      · refine .inr ⟨s', ?_, hd⟩
        rw [this, hs] at hs'; exact hs'
    · obtain ⟨m, e, _, b⟩ := h.own c ho
      rw [hr] at e; cases e
      rw [f.cell l b fun i hi e => hex ⟨i, hi.resolve_left (by simp), e⟩]
      exact h.cell c ls l j ho hs hr
  · intro l hl hn
    refine f.cell l hl fun i hi e => ?_
    have hi := hi.resolve_left (by simp)
    obtain ⟨hj, ho', _⟩ := co.own hi
    rw [args_at hj] at e; exact hn _ ho' e

/-! ## The proof itself -/
theorem all_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem fun_ok {pr : Prog} {fn : Fun} (h : chkFun pr Rule.all fn = true) :
    (∀ i, isK fn.kinds i .lent = true → i < fn.params) ∧ ∃ x, chk pr Rule.all fn.kinds fn.frm [] fn.body (start fn) = some ⟨x, none, none⟩ := by
  simp only [chkFun, Bool.and_eq_true] at h
  refine ⟨fun i hi => ?_, ?_⟩
  · have hk : fn.kinds[i]? = some .lent := by simpa [isK] using hi
    have hl : i < fn.kinds.length := by
      apply Classical.byContradiction; intro hn; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
    have := all_range h.1.2 hl
    rw [hk] at this; simpa using this
  · have := h.2
    split at this
    · rename_i x e; exact ⟨x, e⟩
    · cases this

def FnGood (k : Nat) (fn : Fun) (P : Nat → Nat → Prop) (st : State) (ρ : Vars) : Res → Prop
  | .ret s v => Ret k fn.kinds P fn.frm [] st ρ s v
  | .ok s _ => Ret k fn.kinds P fn.frm [] st ρ s none
  | .out => True
  | _ => False
/-- One function, in the form that its caller needs. -/
theorem Good.fn {k : Nat} {fn : Fun} {P : Nat → Nat → Prop} {st : State} {ρ : Vars} {x : Option Abs} {r : Res}
    (h : Good k fn.kinds P fn.frm [] st ρ ⟨x, none, none⟩ r) : FnGood k fn P st ρ r := by
  cases r with
  | ok s r =>
    obtain ⟨B, _, i, f, g⟩ := h
    refine ⟨f, i.glob, fun c l j hc hl m hm => ?_, fun _ h => by cases h⟩
    rcases i.cell c [.par c] l j (.inr hc) (by unfold srcs; rw [ite_eq_left hc]) (by rw [g c (.inr hc)]; exact hl) m hm with e | ⟨s', hs, hd⟩
    · exact .inl e
    · simp at hs; subst hs; exact .inr hd
  | brk s r => obtain ⟨B, e, _⟩ := h; cases e
  | cont s r => obtain ⟨B, e, _⟩ := h; cases e
  | ret s v => exact h
  | bad => exact h
  | out => trivial

theorem step_keep {k : Nat} {Γ : List Kind} {P : Nat → Nat → Prop} {frm sc : List Nat} {A : Abs} {st : State} {ρ : Vars} {c y m : Nat} {o : Out}
    (hc : keep Γ sc A c y = some o) (hs : Mems Γ sc) (h : Inv k Γ P sc A st ρ) :
    Good k Γ P frm sc st ρ o (match ρ c with
      | some l => if st.live l then .ok (st.put l m (ρ y)) ρ else .bad
      | none => .bad) := by
  unfold keep at hc
  split at hc
  · rename_i a b ha hb
    split at hc
    · cases hc
    · rename_i hy
      have hy : isK Γ y .view = true := by simpa using hy
      have hv := h.view y b hy hb
      split at hc
      · rename_i hl
        split at hc
        · rename_i hall
          cases hc
          obtain ⟨l, e, hlive, _⟩ := h.own c (.inr hl)
          rw [e]; simp only [hlive, ite_true]
          refine ⟨A, rfl, h.put hs (.inr hl) e (fun _ _ _ h => h) (fun ls hls => ⟨?_, ls, hls, fun _ h => h⟩), fr_put (.inr hl) e, .refl⟩
          unfold srcs at hls; rw [ite_eq_left hl] at hls; cases hls
          refine hv.mono fun s hs => ?_
          have := List.all_eq_true.mp hall s hs
          simpa using this
        · cases hc
      · rename_i hl
        split at hc
        · rename_i hm
          have hm : c ∈ sc := by simpa using hm
          cases hc
          obtain ⟨l, e, hlive, _⟩ := h.own c (.inl hm)
          rw [e]; simp only [hlive, ite_true]
          refine ⟨_, rfl, h.put hs (.inl hm) e (fun x hx ls hg => ?_) (fun ls hls => ?_), fr_put (.inl hm) e, .refl⟩
          · rcases get_set hg with ⟨e, _⟩ | ⟨_, e⟩
            · exact absurd e hx
            · exact e
          · unfold srcs at hls; rw [ite_eq_right hl] at hls
            rcases get_set hls with ⟨_, e⟩ | ⟨e, _⟩
            · cases e
              exact ⟨hv.mono fun s hs => List.mem_append_right _ hs, a, ha, fun s hs => List.mem_append_left _ hs⟩
            · exact absurd rfl e
        · cases hc
  · cases hc

theorem step {k : Nat} {pr : Prog} (hp : ∀ fn ∈ pr, chkFun pr Rule.all fn = true) (n : Nat) :
    ∀ (Γ : List Kind) (P : Nat → Nat → Prop) (frm sc : List Nat) (s : Stmt) (A : Abs) (o : Out) (st : State) (ρ : Vars),
      chk pr Rule.all Γ frm sc s A = some o → Mems Γ sc → Wf sc A → Inv k Γ P sc A st ρ → Good k Γ P frm sc st ρ o (run pr n s st ρ) := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro Γ P frm sc s A o st ρ hc hs w h
    have hwf := chk_wf s sc A o hc w
    cases s with
    | skip => cases hc; exact ⟨A, rfl, h, .refl, .refl⟩
    | brk => cases hc; exact ⟨A, rfl, h, .refl, .refl⟩
    | cont => cases hc; exact ⟨A, rfl, h, .refl, .refl⟩
    | seq a b =>
      unfold chk at hc
      split at hc
      · rename_i B x y ea
        split at hc
        · rename_i m x' y' eb
          cases hc
          have ga := ih Γ P frm sc a A _ st ρ ea hs w h
          simp only [run]
          cases hr : run pr n a st ρ with
          | ok s1 r1 =>
            rw [hr] at ga
            obtain ⟨B', e, i, f, g⟩ := ga
            cases e
            have gb := ih Γ P frm sc b B _ s1 r1 eb hs ((chk_wf a sc A _ ea w).1 B rfl) i
            have gb := gb.after f g
            show Good _ _ _ _ _ _ _ _ (run pr n b s1 r1)
            cases hr' : run pr n b s1 r1 <;> rw [hr'] at gb
            · exact gb
            · exact Post.right gb
            · exact Post.right gb
            · exact gb
            · exact gb
            · trivial
          | brk => rw [hr] at ga; exact Post.left ga
          | cont => rw [hr] at ga; exact Post.left ga
          | ret => rw [hr] at ga; exact ga
          | bad => rw [hr] at ga; exact ga
          | out => trivial
        · cases hc
      · rename_i r hne
        have ga := ih Γ P frm sc a A _ st ρ hc hs w h
        simp only [run]
        cases hr : run pr n a st ρ with
        | ok s1 r1 =>
          rw [hr] at ga
          obtain ⟨B, e, _⟩ := ga
          obtain ⟨on, ob, oc⟩ := o
          cases e
          exact absurd hc (hne B ob oc)
        | brk => rw [hr] at ga; exact ga
        | cont => rw [hr] at ga; exact ga
        | ret => rw [hr] at ga; exact ga
        | bad => rw [hr] at ga; exact ga
        | out => trivial
    | choice a b =>
      unfold chk at hc
      split at hc
      · rename_i n1 x y n2 x' y' ea eb
        cases hc
        obtain ⟨i, f⟩ := coin_inv h
        simp only [run]
        split
        · have ga := (ih Γ P frm sc a A _ _ ρ ea hs w i).after f .refl
          cases hr : run pr n a st.coin.2 ρ <;> rw [hr] at ga
          · exact Post.left ga
          · exact Post.left ga
          · exact Post.left ga
          · exact ga
          · exact ga
          · trivial
        · have ga := (ih Γ P frm sc b A _ _ ρ eb hs w i).after f .refl
          cases hr : run pr n b st.coin.2 ρ <;> rw [hr] at ga
          · exact Post.right ga
          · exact Post.right ga
          · exact Post.right ga
          · exact ga
          · exact ga
          · trivial
      · cases hc
    | block y s =>
      unfold chk at hc
      split at hc
      · rename_i hy
        have hy1 : isK Γ y .mem = true := (Bool.and_eq_true_iff.mp hy).1
        have hy2 : y ∉ sc := by simpa using (Bool.and_eq_true_iff.mp hy).2
        split at hc
        · rename_i on ob oc e
          cases hc
          have w' : Wf (y :: sc) (A.set y (some [])) := Wf.set (fun x l hx z hz => List.mem_cons_of_mem _ (w x l hx z hz)) y (by simp)
          have hs' : Mems Γ (y :: sc) := fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hy1) (hs z)
          exact Good.exit h hy1 hy2 (chk_wf s _ _ _ e w') (ih Γ P frm _ s _ _ _ _ e hs' w' (h.enter w hy1 hy2))
        · cases hc
      · cases hc
    | loop I s =>
      have hc0 := hc
      unfold chk at hc
      split at hc
      · rename_i hI
        obtain ⟨hle, hw⟩ := Bool.and_eq_true_iff.mp hI
        have wI : Wf sc I := wf_of (by simpa [Rule.all] using hw)
        split at hc
        · rename_i on ob oc e
          split at hc
          · rename_i hu
            cases hc
            obtain ⟨hn, hcc⟩ := Bool.and_eq_true_iff.mp hu
            have again : chk pr Rule.all Γ frm sc (.loop I s) I = some ⟨meet (some I) ob, none, none⟩ := by
              have hII : le I I = true := by
                unfold le; apply List.all_eq_true.mpr; intro i _
                cases get I i <;> simp [le1]
              unfold chk
              simp only [hII, hw, Bool.true_and, ite_true, e, hu]
            have hi := h.weak fun x b hb => le_get hle hb
            obtain ⟨i, f⟩ := coin_inv hi
            have next : ∀ {x s1 r1}, Post k Γ P sc st.coin.2 ρ x s1 r1 → upto x I = true → Good k Γ P frm sc st ρ ⟨meet (some I) ob, none, none⟩ (run pr n (.loop I s) s1 r1) := by
              rintro x s1 r1 ⟨B, rfl, i1, f1, g1⟩ hB
              have := ih Γ P frm sc (.loop I s) I _ s1 r1 again hs wI (i1.weak fun x b hb => le_get hB hb)
              exact this.after (f.trans f1 .refl) g1
            simp only [run]
            split
            · obtain ⟨B, e, i'⟩ := i.meetL (b := ob)
              exact ⟨B, e, i', f, .refl⟩
            · have g := ih Γ P frm sc s I _ _ ρ e hs wI i
              cases hr : run pr n s st.coin.2 ρ <;> rw [hr] at g
              · exact next g hn
              · have := (Post.right (a := some I) g)
                obtain ⟨B, e, i', f', g'⟩ := this
                exact ⟨B, e, i', f.trans f' .refl, g'⟩
              · exact next g hcc
              · exact Good.after (o := ⟨on, ob, oc⟩) (r := .ret _ _) g f .refl
              · exact g
              · trivial
          · cases hc
        · cases hc
      · cases hc
    | ret x =>
      unfold chk at hc
      split at hc
      · rename_i l hl
        split at hc
        · rename_i hx
          cases hc
          simp only [Bool.and_eq_true] at hx
          refine ⟨.refl, h.glob, fun c l j hc hl m hm => ?_, fun m hm => ?_⟩
          · rcases h.cell c [.par c] l j (.inr hc) (by unfold srcs; rw [ite_eq_left hc]) hl m hm with e | ⟨s', hs, hd⟩
            · exact .inl e
            · simp at hs; subst hs; exact .inr hd
          · rcases h.view x l hx.1 hl m hm with e | ⟨s, hs, hd⟩
            · exact .inl e
            · have := List.all_eq_true.mp hx.2 s hs
              cases s with
              | loc y => simp at this
              | par i => exact .inr ⟨i, by simpa using this, hd⟩
        · cases hc
      · cases hc
    | slice x y =>
      unfold chk at hc
      split at hc
      · rename_i hx
        cases hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hx
        refine ⟨_, rfl, h.assign hs w hx.1 (by simp [hx.2]) (fun l hl => .inr ⟨.loc y, by simp, hl⟩), .refl, agree_set hs hx.1 _ _⟩
      · cases hc
    | copy x y =>
      unfold chk at hc
      split at hc
      · rename_i l hl
        split at hc
        · rename_i hx
          cases hc
          simp only [Bool.and_eq_true] at hx
          exact ⟨_, rfl, h.assign hs w hx.1 (w y l hl) (h.view y l hx.2 hl), .refl, agree_set hs hx.1 _ _⟩
        · cases hc
      · cases hc
    | store c m y =>
      have := step_keep (m := m) (frm := frm) (by simpa only [chk] using hc) hs h
      simp only [run]; exact this
    | storep c m y =>
      have := step_keep (m := m) (frm := frm) (by simpa only [chk, Rule.all, ite_true] using hc) hs h
      simp only [run]; exact this
    | load x c m =>
      unfold chk at hc
      split at hc
      · rename_i l hl
        split at hc
        · rename_i hx
          cases hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hx
          obtain ⟨a, e, hlive, _⟩ := h.own c hx.2
          simp only [run, e, hlive, ite_true]
          exact ⟨_, rfl, h.assign hs w hx.1 (w.srcs hl) (h.cell c l a m hx.2 hl e), .refl, agree_set hs hx.1 _ _⟩
        · cases hc
      · cases hc
    | loadp x c m =>
      simp only [chk, Rule.all, Bool.not_true, Bool.false_eq_true, ite_false] at hc
      split at hc
      · rename_i l hl
        split at hc
        · rename_i hx
          cases hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hx
          obtain ⟨a, e, hlive, _⟩ := h.own c hx.2
          simp only [run, e, hlive, ite_true]
          exact ⟨_, rfl, h.assign hs w hx.1 (w.srcs hl) (h.cell c l a m hx.2 hl e), .refl, agree_set hs hx.1 _ _⟩
        · cases hc
      · cases hc
    | gput g y =>
      unfold chk at hc
      split at hc
      · rename_i hx
        cases hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        refine ⟨A, rfl, ⟨h.kn, h.stat, ?_, h.own, h.inj, h.par, h.view, h.cell⟩, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩, .refl⟩
        intro g' l hl
        simp only at hl
        split at hl
        · rcases h.view y [] hx.1 hx.2 l hl with e | ⟨s, hs, _⟩
          · exact e
          · simp at hs
        · exact h.glob g' l hl
      · cases hc
    | gget x g =>
      unfold chk at hc
      split at hc
      · rename_i hx
        cases hc
        exact ⟨_, rfl, h.assign hs w hx (by simp) (fun l hl => .inl (h.glob g l hl)), .refl, agree_set hs hx _ _⟩
      · cases hc
    | use x =>
      unfold chk at hc
      split at hc
      · rename_i hx
        cases hc
        simp only [Bool.and_eq_true] at hx
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hx.2
        simp only [run, (h.view x l hx.1 hl).live h (w x l hl), ite_true]
        exact ⟨A, rfl, h, .refl, .refl⟩
      · cases hc
    | call x f ys =>
      unfold chk at hc
      split at hc
      · rename_i fn hf
        split at hc
        · rename_i hx
          cases hc
          simp only [Bool.and_eq_true] at hx
          obtain ⟨⟨⟨hx, hlen⟩, harg⟩, hap⟩ := hx
          obtain ⟨hlent, z, hbody⟩ := fun_ok (hp fn (List.mem_of_getElem? hf))
          have co : CallOk Γ sc A fn ys := by
            refine ⟨by simpa using hlen, fun j hj => all_range harg hj, fun i j hi hj hne hk => ?_, hlent⟩
            have := all_range (all_range hap hj) hi
            rw [show fn.kinds[j]? = some .lent by simpa [isK] using hk] at this
            simpa [hne] using this
          have g := (ih fn.kinds (Arg Γ P A ρ ys) fn.frm [] fn.body (start fn) _ st (args ρ ys) hbody (fun _ h => by simp at h) (start_wf fn) (h.call w co)).fn
          have fin : ∀ s v, Ret k fn.kinds (Arg Γ P A ρ ys) fn.frm [] st (args ρ ys) s v →
              Post k Γ P sc st ρ (some (A.set x (some (fn.frm.flatMap fun j => (srcs Γ A (ys.getD j 0)).getD [])))) s (ρ.set x v) := by
            intro s v r
            obtain ⟨i, f⟩ := h.back co r.fr r.glob r.cell
            refine ⟨_, rfl, i.assign hs w hx ?_ ?_, f, agree_set hs hx _ _⟩
            · intro y hy
              obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
              cases e : srcs Γ A (ys.getD j 0) with
              | none => rw [e] at hj; simp at hj
              | some l => rw [e] at hj; exact w.srcs e y hj
            · intro l hl
              rcases r.val l hl with e | ⟨j, hj, s', hs', hd⟩
              · exact .inl e
              · exact .inr ⟨s', List.mem_flatMap.mpr ⟨j, hj, hs'⟩, hd⟩
          simp only [run, hf]
          change Good _ _ _ _ _ _ _ _ (match run pr n fn.body st (args ρ ys) with
            | .ret s v => .ok s (ρ.set x v)
            | .ok s _ => .ok s (ρ.set x none)
            | .out => .out
            | _ => .bad)
          cases hr : run pr n fn.body st (args ρ ys) <;> rw [hr] at g
          · exact fin _ _ g
          · exact g
          · exact g
          · exact fin _ _ g
          · exact g
          · trivial
        · cases hc
      · cases hc

/-- A program that passes the check never uses an array or struct that is gone through a view, whichever way it goes.
    `k` is how many arrays are there from the start to the end, `orc` chooses the ways, `n` is how long it runs. -/
theorem life_safe (pr : Prog) (main : Fun) (h : check Rule.all pr main = true) (k n : Nat) (orc : List Bool) :
    run pr n main.body (init k orc) (fun _ => none) ≠ .bad := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hz, hm⟩, hp⟩ := h
  obtain ⟨hl, x, hb⟩ := fun_ok hm
  have no : ∀ c, ¬ Own main.kinds [] c := fun c hc => hc.elim (by simp) fun e => by have := hl c e; omega
  have i : Inv k main.kinds (fun _ _ => False) [] (start main) (init k orc) (fun _ => none) := by
    refine ⟨Nat.le_refl _, fun l hl => by simp [init, hl], ?_, fun c hc => absurd hc (no c), fun c _ hc => absurd hc (no c), fun _ _ h => h.elim,
      fun _ _ _ _ _ h => (nomatch h), fun c _ _ _ hc => absurd hc (no c)⟩
    intro g l hl
    simp only [init] at hl
    split at hl
    · cases hl; assumption
    · cases hl
  have g := step (List.all_eq_true.mp hp) n main.kinds _ main.frm [] main.body (start main) _ (init k orc) _ hb (fun _ h => by simp at h) (start_wf main) i
  intro e; rw [e] at g; exact g
/-- info: 'Ku.Life.life_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life_safe
end Ku.Life
