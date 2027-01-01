import Ku.FirstDefSites

/-! # Names end and begin in an accepted program: `end_`, `turn`, `fail` and `begin_` -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {x : Nat}

/-- What is there when the slot of `x` has ended was there before, and `x` has nothing. -/
theorem ends_calmer : Calmer g g ρ ρ st (ρ.ends st [x]) (some x) := by
  refine calmer_of rfl (fun l v _ hl => .inr ⟨?_,ends_lies_back hl⟩) fun i b a hb ha => ?_
  · rintro y e rfl
    cases e
    obtain ⟨o,b,ho,hb,hli,_⟩ := hl
    have ho : ρ.lookup x = some o := ho
    rw [(ends_same_kill st ρ [x]).objs] at hb
    simp only [endKill,St.kill,List.getElem?_mapIdx] at hb
    cases h0 : st.objs[o]? with
    | none => simp [h0] at hb
    | some b0 =>
      simp only [h0,Option.map_some,Option.some.injEq,List.filterMap_cons,ho,List.filterMap_nil,List.contains_cons,beq_self_eq_true,Bool.true_or,ite_true] at hb
      rw [← hb] at hli; cases hli
  · obtain ⟨b0,h0,h1,_⟩ := ends_back hb
    exact ⟨b0,h0,h1 ▸ ha⟩

theorem ends_var {y : Nat} {v : Val} {l : List Nat} (h : (ρ.ends st l).var ρ y = .ok v) : st.var ρ y = .ok v := by
  obtain ⟨o,b,ho,hb,hl,rfl⟩ := Ku.Cover.var_ok ρ _ h
  obtain ⟨b0,h0,_,h2,h3⟩ := ends_back hb
  rw [h2]; exact var_of ho h0 (h3 hl)

theorem ends_num {ν : Num.Key → Int} {l : List Nat} (h : numOf ρ st ν) : numOf ρ (ρ.ends st l) ν :=
  ⟨fun y m hv => h.1 y m (ends_var hv),fun y o w wr i m b node hv => h.2 y o w wr i m b node (ends_var hv)⟩

/-- One after the other. -/
def endsFit (c : Cx) : List Nat → W → Bool
  | [],_ => true
  | x :: l,w =>
    let w' := ((endOneJ x c) w).2
    decide (Ok c w') && marksFit (some x) w.f w'.f && without x w.f.nums w'.f.nums && endsFit c l w'

theorem ends_rules {S : World} (typ : TypCore c g ρ st) (live : Live S g k ρ st d) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) :
    ∀ (l : List Nat) (s : St) (w : W), Cov g ρ s w.f → Tab c g ρ s → endsFit c l w = true → EndRules c g ρ l s w
  | [],_,_,_,_,_ => trivial
  | x :: l,s,w,cov,tab,fit => by
    simp only [endsFit,Bool.and_eq_true,decide_eq_true_eq] at fit
    obtain ⟨⟨⟨ok,marks⟩,nums⟩,more⟩ := fit
    obtain ⟨ν,h1,h2⟩ := cov.nums
    have ev : EndEvidence c g ρ s w x := ⟨fun o ho => ⟨lone_of typ live (solo x o ho) ho,tab⟩,marks_calmer ends_calmer cov marks,ν,ends_num h1,without_right h2 nums⟩
    exact ⟨ev,ends_rules typ live solo l _ _ (endOne_cov cov ok ev) (ends_tab tab) more⟩
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

def endFit (p : Loaded) (C : Cert) (k i : Nat) (l : List Nat) : Bool :=
  let c := cx p C k
  let w := ((cleanJ (mev p C k i).gone c) (start C k i)).2
  decide (Ok c w) && endsFit c l w

theorem end_sites (a : accepts p C = true) (clean : CleanOk p C G) (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → endName (Theorems.Do.name (mev p C k i).what) = true → endFit p C k i (ended (mev p C k i).what) = true) :
    EndSites (B p C G) (pr p C) := by
  intro rest ih also k i ρ st g m hk hm he live ent names
  have h : Here p C G rest k i ρ st g := ⟨ih,also,reached a hk live,live,ent,names⟩
  have hn := what_ev a hk hm
  subst hn
  have f := fit k i h.r he
  simp only [endFit,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨f1,f3⟩ := f
  have shape : (∃ l, (mev p C k i).what = .end_ l) ∨ (∃ l, (mev p C k i).what = .turn l) ∨ ∃ l, (mev p C k i).what = .fail l := by
    revert he; generalize (mev p C k i).what = e; intro he
    cases e <;> first | (cases he; done) | exact .inl ⟨_,rfl⟩ | exact .inr (.inl ⟨_,rfl⟩) | exact .inr (.inr ⟨_,rfl⟩)
  have nb : noBegin (mev p C k i).what = true := by rcases shape with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> rfl
  have nt : ∀ q, (mev p C k i).what ≠ .tag q := by intro q; rcases shape with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> simp
  have w' := way k i h.r nt
  refine ⟨at_ C k i,⟨{ toSiteStep := siteStep a h.r, l := ended (mev p C k i).what, matching := ?_, ok := f1, okEnd := after_ok a h.r
                       clean := clean rest ih also k i ρ st g _ h.r ent
                       rules := ?_, local_ := ?_, dead := ?_, guard := way_guard w' ρ, selected := way_selected w' ρ }⟩⟩
  · rcases shape with ⟨l,e⟩ | ⟨l,e⟩ | ⟨l,e⟩
    · have : (mev p C k i).what = .end_ (ended (mev p C k i).what) := by rw [e]; rfl
      exact .inl ⟨this,this⟩
    · have : (mev p C k i).what = .turn (ended (mev p C k i).what) := by rw [e]; rfl
      exact .inr (.inl ⟨this,this⟩)
    · have : (mev p C k i).what = .fail (ended (mev p C k i).what) := by rw [e]; rfl
      exact .inr (.inr ⟨this,this⟩)
  · intro g' v s gr _ ha hl
    exact ends_rules ha.typ hl (near k g' ρ (G.grow gr ent)).solo _ _ _ ha.cov ha.tab f3
  · intro g' gr x _ o ho
    have := ((near k g' ρ (G.grow gr ent)).rely.locals x o ho).1
    have e : 0 < g'.globs := by obtain ⟨_,rfl,_⟩ := gr; exact h.lives.globals_pos
    exact ⟨this,by omega⟩
  · intro t ht x hx
    refine dead_edges (G := G) a h.r t ht x ?_
    have : deadAfter (mev p C k i).what (dead C k i) = dead C k i ++ ended (mev p C k i).what := by
      rcases shape with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> rfl
    rw [this]; exact hx
end

/-! ## A name begins -/

mutual
/-- The two are the same and of numbers alone, or nothing. -/
def sameZero : Val → Val → Bool
  | .none,.none | .junk,.junk => true
  | .int n,.int m => n == m
  | .tup l,.tup r => sameZeros l r
  | .list l n,.list r m => sameZeros l r && n == m
  | .alt t l,.alt u r => t == u && sameZeros l r
  | .own k l,.own j r => k == j && sameZeros l r
  | _,_ => false
def sameZeros : List Val → List Val → Bool
  | [],[] => true
  | v :: l,u :: r => sameZero v u && sameZeros l r
  | _,_ => false
end

mutual
theorem sameZero_eq : ∀ v u : Val, sameZero v u = true → v = u
  | .none,u,h => by cases u <;> first | rfl | (simp [sameZero] at h)
  | .junk,u,h => by cases u <;> first | rfl | (simp [sameZero] at h)
  | .int n,u,h => by cases u <;> simp [sameZero] at h; rw [h]
  | .tup l,u,h => by cases u <;> simp [sameZero] at h; rw [sameZeros_eq l _ h]
  | .list l n,u,h => by cases u <;> simp [sameZero] at h; rw [sameZeros_eq l _ h.1,h.2]
  | .alt t l,u,h => by cases u <;> simp [sameZero] at h; rw [sameZeros_eq l _ h.2,h.1]
  | .own t l,u,h => by cases u <;> simp [sameZero] at h; rw [sameZeros_eq l _ h.2,h.1]
  | .ref .., u,h => by cases u <;> simp [sameZero] at h
  | .code .., u,h => by cases u <;> simp [sameZero] at h
  | .mark .., u,h => by cases u <;> simp [sameZero] at h
theorem sameZeros_eq : ∀ l r : List Val, sameZeros l r = true → l = r
  | [],r,h => by cases r <;> first | rfl | (simp [sameZeros] at h)
  | v :: l,r,h => by
    cases r with
    | nil => simp [sameZeros] at h
    | cons u r => simp only [sameZeros,Bool.and_eq_true] at h; rw [sameZero_eq v u h.1,sameZeros_eq l r h.2]
end

/-- No list of a variable says that it leads to where a variable is. -/
def noVars (f : Fact) : Bool := f.outs.all fun q => q.2.loans.all fun l => match l.loc with | .var _ => false | _ => true

def noCount : Val → Bool | .int _ | .ref .. => false | _ => true
theorem no_count {v : Val} (h : noCount v = true) : Uncounted v := by cases v <;> first | (cases h; done) | exact ⟨by simp,by simp⟩

section
variable (p : Loaded) (C : Cert) (k i x : Nat) (v : Val)
def beginW : W := ((beginJ x v (cx p C k)) (start C k i)).2
def beginConds : List (String × Bool) :=
  let c := cx p C k
  let w := start C k i
  let w' := beginW p C k i x v
  let t := handTy c x
  [("mine", c.f.mine.getD x true), ("value", sameZero v (beginValue c.D t)), ("zero", !(Mean.hasArray c.D t && !Mean.unmade c.D Defs.deep t) || zeroReady c.D Defs.deep t),
   ("slot", decide (x < w.f.vs.size)), ("variables", noVars w.f), ("plain", plainMarks w.f), ("number", noCount v), ("no mark", noMark v),
   ("ok", decide (Ok c w')), ("gone", (mev p C k i).gone.isEmpty), ("marks", marksFit (some x) w.f w'.f), ("numbers", without x w.f.nums w'.f.nums)]
def beginFit : Bool := (beginConds p C k i x v).all (·.2)
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

theorem begin_sites (a : accepts p C = true) (quiet : Quiet (B p C G))
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ x v, (mev p C k i).what = .begin_ x v → beginFit p C k i x v = true) :
    EventSites (B p C G) (pr p C) .begin_ (BeginSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨x,v,hw⟩ : ∃ x v, (mev p C k i).what = .begin_ x v := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r x v hw
  simp only [beginFit,beginConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.isEmpty_iff,Bool.or_eq_true] at f
  obtain ⟨mine,init,zero,slot,vars,plain,number,nm,ok,gone,marks,nums⟩ := f
  have init := sameZero_eq _ _ init
  have w' := way k i h.r (by simp [hw])
  have world : g.S.ty k x = handTy (cx p C k) x := by rw [h.lives.world]; rfl
  have D : g.S.D = (cx p C k).D := h.core.typ.D
  have init' : v = beginValue g.S.D (g.S.ty k x) := by rw [D,world]; exact init
  have refs0 : refs v = [] := by rw [init']; exact (begin_value_refs_codes _ _).1
  have bland : Bland st v := ⟨fun r hr => (by rw [refs0] at hr; cases hr),nm⟩
  have set := val_new (k := k) (x := x) h.lives bland
  obtain ⟨ν,h1,h2⟩ := h.core.cov.nums
  have old : Calmer g (newVarG g k x) ρ ρ st st none := calmer_of rfl (fun l v ht hl => .inr ⟨(fun _ e => by cases e),by cases l <;> first | exact hl | exact absurd rfl ht⟩) fun i b a hb ha => ⟨b,hb,ha⟩
  have outs : NoVarOuts (start C k i).f := by
    intro l v' hm a ha y e
    have := List.all_eq_true.mp (List.all_eq_true.mp vars _ hm) a ha
    rw [e] at this; cases this
  have okClean : Ok (cx p C k) ((cleanJ (mev p C k i).gone (cx p C k)) (beginW p C k i x v)).2 := by rw [gone]; exact ok
  have clean : ∀ d, CoreCleanRule (S p) (cx p C k) k rest (newVarG g k x) (newEnv ρ st x) (newSt st v) (beginW p C k i x v) (mev p C k i).gone d := by
    intro d; rw [gone]; exact clean_none quiet h.ih
  have dead_ : DeadEdges (B p C G).M.toForm k (mev p C k i) ((dead C k i).filter (· != x)) := by
    intro t ht y hy
    refine dead_edges (G := G) a h.r t ht y ?_
    rw [hw]; exact List.mem_append_left _ hy
  have oldAside : Aside (newVarG g k x) ρ st (start C k i).f := ⟨marks_calmer old h.core.cov (marksFit_same plain),ν,h1,h2⟩
  have aside : Aside (newVarG g k x) (newEnv ρ st x) (newSt st v) (beginW p C k i x v).f := ⟨marks_val set h.core.cov marks,ν,set.uncounted (no_count number) h1,without_right h2 nums⟩
  have zeroCheck : (Mean.hasArray g.S.D (g.S.ty k x) && !Mean.unmade g.S.D Defs.deep (g.S.ty k x)) = true → zeroReady g.S.D Defs.deep (g.S.ty k x) = true := by
    intro e; rw [D,world] at e ⊢; exact zero.resolve_left fun z => by rw [e] at z; cases z
  have mine : g.mine x = true := (h.core.typ.mine x).trans mine
  have guard := way_guard w' (newEnv ρ st x)
  have selected := way_selected w' (newEnv ρ st x)
  exact ⟨at_ C k i,⟨{ toSiteStep := siteStep a h.r, v, x, hw, hj := hw, init := init', world, mine, hx := slot, outs, zeroCheck, oldAside, ok, aside, okClean, clean := clean _, dead := dead_, guard, selected }⟩⟩
end
end Ku.First
