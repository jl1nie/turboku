import Ku.FirstEasy

/-! # `change` of an accepted program: how many are in a list -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (p : Loaded) (C : Cert)

/-- `.bin 1 (.len p) (.lit k)`: fewer than there are, which is asked of a place that is found again in the same way. -/
def stepsFit : List Step → Bool | l => l.all fun | .part _ => true | _ => false
def moreFit (q : Place) : Bool := stepsFit q.way || match q.way with | .to :: l => stepsFit l | _ => false
def fewer (q : Place) : NumE → Bool | .bin 1 (.len r) (.lit _) => !(r == q) || moreFit q | _ => true

def changeFit (k i : Nat) (q : Place) (n : NumE) : Bool :=
  let c := cx p C k; let w := start C k i
  fits p C k i q && numFit c (fact C k i) (bound C k i) n && decide (0 < p.case.pr.globs.length) &&
  (match tyOf c q with | some (.list _ t,false) => !arenaTy p.D (.list 0 t) | _ => false) && (match Shape.place (S p) k q with | some (.list n t,false,_) => !arenaTy p.D (.list n t) | _ => false) &&
  fewer q n && decide (Ok c (changeFind c w q).2) && decide (Ok c (changeNum c w q n)) && (changeW c w q n).f.nums.has (fact C k i).nums && ((changeW c w q n).f.marks == (fact C k i).marks) && ((changeW c w q n).f.last == (fact C k i).last) &&
  leaves p C k i (changeW c w q n)
end

theorem more_fit {q : Place} (h : moreFit q = true) : MorePlace q := by
  have steps : ∀ l, stepsFit l = true → PartSteps l := by
    intro l h s hs
    have := List.all_eq_true.mp h s hs
    cases s <;> first | exact ⟨_,rfl⟩ | cases this
  simp only [moreFit,Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (steps _ h)
  · cases e : q.way with
    | nil => rw [e] at h; cases h
    | cons s l => rw [e] at h; cases s <;> first | exact .inr ⟨l,e,steps l h⟩ | cases h

/-- What lies as a whole in a slot of a type without an arena is no arena. -/
theorem no_arena_ty {W : World} {g : Call} {k : Nat} {ρ : Env} {st : St} (h : LiveBase W g k ρ st) {o : Nat} {t : Ty} (ht : (g.T o).ty = t)
    (plain : arenaTy W.D t = false) (glob : 0 < W.globs) (raw : W.glob 0 ≠ t) : NoArenaAt st o := by
  intro i b hb
  cases ha : b.arena with
  | none => rfl
  | some a =>
    rw [Option.any_some]
    apply Bool.eq_false_iff.mpr
    intro e
    have e : a / 256 = o := by simpa using e
    rcases h.arenas.nodes i b a hb ha with h0 | ⟨_,h1⟩
    · rw [h0] at e; subst e
      have := (h.fine.glob 0 (by rw [h.world]; exact glob)).2.1
      rw [ht,h.world] at this; exact raw this.symm
    · rw [e,ht,h.world,plain] at h1; cases h1

theorem marks_same {g : Call} {ρ : Env} {st : St} {f f' : Fact} (h1 : f'.marks = f.marks) (h2 : f'.last = f.last) (h : MarksOk g ρ st f) : MarksOk g ρ st f' :=
  ⟨by rw [h1]; exact h.marks,by rw [h1]; exact h.made,by rw [h1]; exact h.classes,by rw [h2]; exact h.last⟩

theorem count_var {st s : St} {a : Base.At} {l : List Val} {old n : Nat} (hr : st.read a = .ok (.list l old)) (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) {ρ : Env} {x : Nat} {u : Val} (hv : s.var ρ x = .ok u) :
    ∃ v, st.var ρ x = .ok v ∧ eraseCount v = eraseCount u := by
  obtain ⟨b,hb,_,hg⟩ := read_get hr
  have lasts := count_write_lasts hw arena
  have objs := write_objs hw
  obtain ⟨o,b',ho,hb',hl,rfl⟩ := Ku.Cover.var_ok ρ s hv
  have hi := (List.getElem?_eq_some_iff.mp hb').1
  rw [objs.1] at hi
  have h0 : st.objs[o]? = some st.objs[o] := List.getElem?_eq_getElem hi
  obtain ⟨b'',h1,_,he⟩ := objs.2 o _ h0
  rw [hb'] at h1; cases h1
  have live := lasts o _ _ h0 hb'
  refine ⟨_,var_of ho h0 (live ▸ hl),?_⟩
  rcases he with ⟨_,e⟩ | ⟨rfl,_,e⟩
  · rw [e]
  · rw [hb] at h0; cases h0
    exact (list_count_set hg e).symm

theorem count_num {st s : St} {a : Base.At} {l : List Val} {old n : Nat} (hr : st.read a = .ok (.list l old)) (hw : st.write a (.list l n) = .ok s)
    (arena : a.way = [] → NoArenaAt st a.o) {ρ : Env} {ν : Num.Key → Int} (h : numOf ρ st ν) : numOf ρ s ν := by
  refine ⟨fun x m hv => ?_,fun x o w wr i m b node hv => ?_⟩
  · obtain ⟨v,h1,h2⟩ := count_var hr hw arena hv
    cases v <;> simp only [eraseCount,reduceCtorEq] at h2
    cases h2; exact h.1 x _ h1
  · obtain ⟨v,h1,h2⟩ := count_var hr hw arena hv
    cases v <;> simp only [eraseCount,reduceCtorEq] at h2
    cases h2; exact h.2 x _ _ _ _ _ _ _ h1

section
variable {p : Loaded} {C : Cert} {G : Calls}

/-- G: what it changes for the caller is told. -/
theorem change_sites (a : accepts p C = true) (clean : CleanOk p C G)
    (hits : ∀ {rest k i ρ st g q n}, Here p C G rest k i ρ st g → (mev p C k i).what = .change q n → ∀ l ∈ (changeFind (cx p C k) (start C k i) q).1.at_, Hit g ρ l)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q n, (mev p C k i).what = .change q n → changeFit p C k i q n = true) :
    EventSites (B p C G) (pr p C) .change (ChangeSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,n,hw⟩ : ∃ q n, (mev p C k i).what = .change q n := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r q n hw
  simp only [changeFit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1,fn⟩,pos⟩,ty'⟩,shape⟩,few⟩,okF⟩,okN⟩,nums⟩,marks⟩,last⟩,l⟩ := f
  have l := leaves_ok l
  have old : (fact C k i).old = false := by simp only [fits,Bool.and_eq_true,Bool.not_eq_true'] at f1; exact f1.1
  obtain ⟨ready,t,d,e,ty⟩ := h.place f1
  have num := num_fit h.core h.bound n fn
  rw [e] at ty'
  cases d with
  | true => cases t <;> cases ty'
  | false =>
    cases t <;> first | (cases ty'; done) | skip
    rename_i room u
    cases hs : Shape.place (S p) k q with
    | none => rw [hs] at shape; cases shape
    | some z =>
      rw [hs] at shape
      obtain ⟨z,z1,z2⟩ := z
      cases z1 with
      | true => cases z <;> cases shape
      | false =>
        cases z <;> first | (cases shape; done) | skip
        rename_i room' u'
        have less := there_less okF
        have evals := (num_ready h.core.tab h.core.typ h.lives.settled num.1 ((num_ready_all (by exact old) n).imp fun _ h => h.less less) (less.cov h.core.cov) okN).2
        have evalSame : ∀ z s, n.eval st ρ = .ok (z,s) → Same st s := by
          intro z s hz
          rcases evals with e | ⟨_,_,hs,e,_⟩ <;> rw [e] at hz <;> cases hz
          exact hs
        have arena : ∀ z s a s', n.eval st ρ = .ok (z,s) → s.place ρ q = .ok (a,s') → a.way = [] → NoArenaAt s' a.o := by
          intro z s a s' hz hp hnil
          have same := evalSame z s hz
          have live := h.lives.toLiveBase.same same
          have same' := place_same hp
          have adr := place_adr live.fine.mem live.fine.env live.fine.glob (by rw [live.world]; exact hs) hp
          have hT : (g.T a.o).ty = .list room' u' := by
            have := adr.at_; rw [hnil] at this; simpa [tyAt] using this
          exact no_arena_ty (live.same same') hT ((Bool.not_eq_true' _).mp shape) pos (by simp [S])
        exact ⟨_,⟨{ toSiteOn := h.on a (way k i h.r (by simp [hw])), room, p := q, n, t := u, hw, hj := hw, hp := ready, hn := num_ready_all old n, ty, numTy := num.1
                    okFind := okF, okNum := okN, okWrites := l.1, hits := hits h hw
                    shapeSub := by
                      rintro m rfl
                      simp only [fewer,beq_self_eq_true,Bool.not_true,Bool.false_or] at few
                      exact more_fit few
                    arena
                    aside := by
                      intro z s a s' l0 old0 s'' hz hp hr z' hw'
                      have same : Same st s' := (evalSame z s hz).trans (place_same hp)
                      have ar := arena z s a s' hz hp
                      obtain ⟨ν,hν,hh⟩ := h.core.cov.nums
                      exact ⟨marks_same marks last ((count_write_frame hr hw' ar).marks (ns := (fact C k i).nums) (same.cov h.core.cov)),
                        ν,count_num hr hw' ar (by simpa only [numOf,same.var] using hν),Num.has_right nums hh⟩
                    okClean := l.2
                    clean := fun s => clean rest h.ih h.also k i ρ s g _ h.r h.ent }⟩⟩

end
end Ku.First
