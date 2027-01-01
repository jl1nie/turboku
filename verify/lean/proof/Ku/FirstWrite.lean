import Ku.FirstSet

/-! # Something is written into a part of a thing: where marks are afterwards -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

theorem ownedL_mem {l : List Val} : m ∈ ownedL l ↔ ∃ v ∈ l, m ∈ v.owned := by
  induction l with
  | nil => simp [ownedL]
  | cons v l ih => simp [ownedL,ih]

/-- What is in it has to be cleaned up with it. -/
def opens : Val → Bool | .tup _ | .alt .. | .list .. => true | _ => false

theorem mark_kids {v : Val} (h : .mark j a s ∈ v.owned) : v = .mark j a s ∨ opens v = true ∧ ∃ u ∈ Val.kids v, .mark j a s ∈ u.owned := by
  cases v <;> simp only [Val.owned,List.not_mem_nil,List.mem_singleton,reduceCtorEq] at h
  case mark => exact .inl h.symm
  all_goals exact .inr ⟨rfl,ownedL_mem.mp h⟩

theorem kids_mark {v u : Val} (o : opens v = true) (hu : u ∈ Val.kids v) (h : m ∈ u.owned) : m ∈ v.owned := by
  cases v <;> simp only [opens,Bool.false_eq_true] at o <;> exact ownedL_mem.mpr ⟨u,hu,h⟩

theorem set_opens (hs : Val.set v (s :: w) x = .ok v') : opens v' = opens v ∧ ∀ j a z, v' ≠ .mark j a z := by
  cases v <;> cases s <;> simp only [Val.set] at hs <;> try simp at hs
  all_goals first
    | (obtain ⟨_,_,hs⟩ := Got.bind_ok hs; obtain ⟨_,_,hs⟩ := Got.bind_ok hs; cases hs; exact ⟨rfl,by simp⟩)
    | (split at hs
       · obtain ⟨_,_,hs⟩ := Got.bind_ok hs; obtain ⟨_,_,hs⟩ := Got.bind_ok hs; cases hs; exact ⟨rfl,by simp⟩
       · split at hs
         · cases hs; exact ⟨rfl,by simp⟩
         · cases hs)

theorem spoilt_mark : ∀ n (v : Val), sizeOf v ≤ n → .mark j a s ∈ v.spoilt.owned → .mark j a s ∈ v.owned := by
  intro n
  induction n with
  | zero => intro v hs; cases v <;> simp at hs
  | succ n ih =>
    intro v hs h
    cases v with
    | tup l =>
      simp only [Val.spoilt] at h
      obtain ⟨u,hu,h⟩ := ownedL_mem.mp h
      obtain ⟨i,hi⟩ := List.getElem?_of_mem hu
      obtain ⟨q,h3,rfl⟩ := spoiltL_get hi
      have hq := List.mem_of_getElem? h3
      have := List.sizeOf_lt_of_mem hq
      exact ownedL_mem.mpr ⟨q,hq,ih q (by simp at hs; omega) h⟩
    | int => cases h
    | _ => exact h

theorem set_mark {x v v' : Val} (nx : noMark x = true) (hs : Val.set v w x = .ok v') (h : .mark j a s ∈ v'.owned) : .mark j a s ∈ v.owned := by
  induction w generalizing v v' with
  | nil => cases hs; exact absurd h (owned_noMark nx _ _ _)
  | cons z w ih =>
    obtain ⟨o,n⟩ := set_opens hs
    rcases mark_kids h with h | ⟨o',u,hu,h⟩
    · exact absurd h (n _ _ _)
    · rw [o] at o'
      rcases set_kids hs with ⟨y,y',_,h2,h3,_,_,h4,_⟩ | ⟨t,l,rfl,rfl⟩
      · rcases h4 u hu with h4 | rfl
        · exact kids_mark o' h4 h
        · exact kids_mark o' (List.mem_of_getElem? h3) (ih h2 h)
      · obtain ⟨i,hi⟩ := List.getElem?_of_mem hu
        obtain ⟨q,h3,rfl⟩ := spoiltL_get hi
        exact ownedL_mem.mpr ⟨q,List.mem_of_getElem? h3,spoilt_mark _ q (Nat.le_refl _) h⟩

theorem spoilt_get_mark {v y : Val} (hs : v.spoilt.get k = .ok y) (h : .mark j a s ∈ y.owned) : ∃ u, v.get k = .ok u ∧ .mark j a s ∈ u.owned := by
  induction k generalizing v y with
  | nil => cases hs; exact ⟨v,rfl,spoilt_mark _ v (Nat.le_refl _) h⟩
  | cons z k ih =>
    obtain ⟨u,h1,h2⟩ := Got.bind_ok hs
    cases v with
    | tup l =>
      have : ∃ u0 : Val, Val.sel (.tup l) z = .ok u0 ∧ u = u0.spoilt := by
        cases z <;> simp only [Val.spoilt,Val.sel] at h1 ⊢ <;> try simp at h1
        all_goals (obtain ⟨q,h3,h4⟩ := spoiltL_get (nth_ok h1); exact ⟨q,by unfold nth; rw [h3],h4⟩)
      obtain ⟨u0,h3,rfl⟩ := this
      obtain ⟨w,h4,h5⟩ := ih h2 h
      exact ⟨w,by simp only [Val.get,h3]; exact h4,h5⟩
    | int n => simp [Val.spoilt,Val.sel] at h1
    | _ => exact ⟨y,hs,h⟩

/-- A mark that is in a part of it behind a write was in that part before. -/
theorem get_set_mark {x v v' u' : Val} (nx : noMark x = true) (hs : Val.set v w x = .ok v') (hg : v'.get k = .ok u') (h : .mark j a s ∈ u'.owned) : ∃ u, v.get k = .ok u ∧ .mark j a s ∈ u.owned := by
  induction w generalizing v v' k with
  | nil => cases hs; exact absurd h (owned_noMark (get_noMark nx hg) _ _ _)
  | cons s0 w ih =>
    cases k with
    | nil => cases hg; exact ⟨v,rfl,set_mark nx hs h⟩
    | cons z k =>
      obtain ⟨q,h1,h2⟩ := Got.bind_ok hg
      have junk : ∀ j' : Shp, q = j'.junk → False := by
        rintro j' rfl; exact owned_noMark (get_noMark (junk_noMark j') h2) _ _ _ h
      rcases set_kids hs with ⟨y,y',g1,g2,g3,g4,g5,_,_⟩ | ⟨t,l,rfl,rfl⟩
      · by_cases hz : pos z = pos s0
        · rcases g5 z q hz h1 with ⟨rfl,g6⟩ | ⟨j',e⟩
          · obtain ⟨u,g7,g8⟩ := ih g2 h2
            exact ⟨u,by simp only [Val.get,g6]; exact g7,g8⟩
          · exact (junk j' e).elim
        · rw [g4 z hz] at h1
          exact ⟨u',by simp only [Val.get,h1]; exact h2,h⟩
      · have : (∃ q0 : Val, Val.sel (.alt t l) z = .ok q0 ∧ q = q0.spoilt) ∨ ∃ j : Shp, q = j.junk := by
          cases z <;> simp only [Val.sel] at h1 ⊢ <;> try simp at h1
          · obtain ⟨q0,h3,h4⟩ := spoiltL_get (nth_ok h1); exact .inl ⟨q0,by unfold nth; rw [h3],h4⟩
          · split at h1
            · rename_i e; obtain ⟨q0,h3,h4⟩ := spoiltL_get (nth_ok h1); exact .inl ⟨q0,by rw [ite_eq_left e]; unfold nth; rw [h3],h4⟩
            · split at h1
              · cases h1; exact .inr ⟨_,rfl⟩
              · simp at h1
        rcases this with ⟨q0,h3,rfl⟩ | ⟨j',e⟩
        · obtain ⟨u,h4,h5⟩ := spoilt_get_mark h2 h
          exact ⟨u,by simp only [Val.get,h3]; exact h4,h5⟩
        · exact (junk j' e).elim

/-! ## The whole state -/

theorem write_lasts {st s : St} {a : Base.At} {x : Val} (hw : st.write a x = .ok s) (root : a.way = [] → NoArenaAt st a.o) : Lasts st s := by
  obtain ⟨o,w,z⟩ := a
  cases w with
  | nil => exact whole_write_lasts (o := o) hw (root rfl)
  | cons q w =>
    simp only [St.write,bind] at hw
    obtain ⟨c,h1,hw⟩ := Got.bind_ok hw
    obtain ⟨v,_,hw⟩ := Got.bind_ok hw
    cases hw
    have hc : st.objs[o]? = some c := by
      unfold St.obj at h1; split at h1
      · split at h1
        · cases h1; assumption
        · cases h1
      · cases h1
    intro i b b' hb hb'
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at hb'
    by_cases e : o = i
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1] at hb'
      rw [hc] at hb; cases hb; cases hb'; rfl
    · rw [List.getElem?_set_ne e,hb] at hb'; cases hb'; rfl

/-- What an object was before a write. -/
theorem write_back {st s : St} {a : Base.At} {x : Val} (hw : st.write a x = .ok s) (root : a.way = [] → NoArenaAt st a.o) {i : Nat} {b : Obj} (hb : s.objs[i]? = some b) :
    ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b.arena = b0.arena ∧ b.live = b0.live ∧ (i ≠ a.o ∧ b.val = b0.val ∨ i = a.o ∧ b0.val.set a.way x = .ok b.val) := by
  obtain ⟨len,keep⟩ := write_objs hw
  have hi : i < st.objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
  have h0 : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨b',h1,h2,h3⟩ := keep i _ h0
  rw [hb] at h1; cases h1
  exact ⟨_,h0,h2,write_lasts hw root i _ _ h0 hb,h3.imp id fun h => ⟨h.1,h.2.2⟩⟩

/-- Whatever leads to a node, and every mark, lay there before, when something bland is written. -/
theorem write_calmer {g : Call} {ρ : Env} {st s : St} {a : Base.At} {x : Val} (vb : Bland st x) (hw : st.write a x = .ok s) (root : a.way = [] → NoArenaAt st a.o) :
    Calmer g g ρ ρ st s none := by
  have whole : ∀ {i : Nat} {b : Obj}, s.objs[i]? = some b → b.live = true → ∃ b0 : Obj, st.objs[i]? = some b0 ∧ b.arena = b0.arena ∧ b0.live = true ∧
      (∀ r ∈ refs b.val, r ∈ refs b0.val ∨ r ∈ refs x) ∧ ∀ j c z, .mark j c z ∈ b.val.owned → .mark j c z ∈ b0.val.owned := by
    intro i b hb hl
    obtain ⟨b0,h0,h1,h2,h3⟩ := write_back hw root hb
    refine ⟨b0,h0,h1,h2 ▸ hl,?_⟩
    rcases h3 with ⟨_,h3⟩ | ⟨_,h3⟩
    · rw [h3]; exact ⟨fun _ h => .inl h,fun _ _ _ h => h⟩
    · exact ⟨fun r hr => coll_refs.set h3 hr,fun _ _ _ h => set_mark vb.2 h3 h⟩
  have main : ∀ l v, l ≠ .text → Lies g ρ s l v → (∀ r ∈ refs v, r ∈ refs x ∨ ∃ u, Lies g ρ st l u ∧ r ∈ refs u) ∧
      ∀ j c z, .mark j c z ∈ v.owned → ∃ u, Lies g ρ st l u ∧ .mark j c z ∈ u.owned := by
    intro l v ht hl
    cases l with
    | out y e =>
      obtain ⟨j,b,hj,hb,hli,hg⟩ := hl
      obtain ⟨b0,h0,_,h2,h3⟩ := write_back hw root hb
      have lies : ∀ {u}, b0.val.get j.way = .ok u → Lies g ρ st (.out y e) u := fun hu => ⟨j,b0,hj,h0,h2 ▸ hli,hu⟩
      rcases h3 with ⟨_,h3⟩ | ⟨_,h3⟩
      · exact ⟨fun r h => .inr ⟨v,lies (h3 ▸ hg),h⟩,fun _ _ _ h => ⟨v,lies (h3 ▸ hg),h⟩⟩
      · refine ⟨fun r hr => ?_,fun _ _ _ h => ?_⟩
        · rcases coll_refs.get_set h3 hg hr with ⟨u,hu,h⟩ | h
          · exact .inr ⟨u,lies hu,h⟩
          · exact .inl h.2
        · obtain ⟨u,hu,h⟩ := get_set_mark vb.2 h3 hg h
          exact ⟨u,lies hu,h⟩
    | node =>
      obtain ⟨i,b,⟨b1,hb1,ha⟩,hb,hli,rfl⟩ := hl
      rw [hb] at hb1; cases hb1
      obtain ⟨b0,h0,h1,h2,h3,h4⟩ := whole hb hli
      have lies : Lies g ρ st .node b0.val := ⟨i,b0,⟨b0,h0,h1 ▸ ha⟩,h0,h2,rfl⟩
      exact ⟨fun r hr => (h3 r hr).elim (fun h => .inr ⟨_,lies,h⟩) .inl,fun _ _ _ h => ⟨_,lies,h4 _ _ _ h⟩⟩
    | text => exact absurd rfl ht
    | _ =>
      obtain ⟨i,b,hi,hb,hli,rfl⟩ := hl
      obtain ⟨b0,h0,_,h2,h3,h4⟩ := whole hb hli
      exact ⟨fun r hr => (h3 r hr).elim (fun h => .inr ⟨_,⟨i,b0,hi,h0,h2,rfl⟩,h⟩) .inl,fun _ _ _ h => ⟨_,⟨i,b0,hi,h0,h2,rfl⟩,h4 _ _ _ h⟩⟩
  refine ⟨rfl,fun l v ht hl r hr no => ⟨(fun _ e => by cases e),?_⟩,fun l v ht hl => (main l v ht hl).2,fun i b c hb hc => ?_⟩
  · exact ((main l v ht hl).1 r hr).resolve_left fun h => absurd no (vb.1 r h)
  · obtain ⟨b0,h0,h1,_⟩ := write_back hw root hb
    exact ⟨b0,h0,h1 ▸ hc⟩

/-! ## Numbers -/

/-- None of the places is the variable that this name is for. -/
def keyOff (L : List Loan) (K : Num.Key) : Bool := L.all fun q => match q.loc,K with | .var y,.var z | .var y,.len z => y != z | _,_ => true

/-- What is known of numbers afterwards was known before, and is not about what was written. -/
def numsOff (L : List Loan) (f f' : Num.State) : Bool := f'.has f && f'.span.all (fun q => keyOff L q.1) && f'.gap.all fun q => keyOff L q.1.1 && keyOff L q.1.2

/-- `ν`, but what the variables really have. -/
def seen (ρ : Env) (s : St) (ν : Num.Key → Int) : Num.Key → Int
  | .var y => match s.var ρ y with | .ok (.int n) => n | _ => ν (.var y)
  | .len y => match s.var ρ y with | .ok (.ref _ _ _ (some (_,n)) _ _) => (n : Int) | _ => ν (.len y)

theorem seen_num {ρ : Env} {s : St} {ν : Num.Key → Int} : numOf ρ s (seen ρ s ν) := by
  refine ⟨fun y m hv => ?_,fun y o w wr i m b node hv => ?_⟩ <;> simp only [seen,hv]

theorem write_nums {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st s : St} {d : List Nat} {f f' : Num.State} {L : List Loan} {q : Loan} {a : Base.At} {x : Val} {ν : Num.Key → Int}
    (ht : TypCore c g ρ st) (live : Live S g k ρ st d) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (hw : st.write a x = .ok s) (root : a.way = [] → NoArenaAt st a.o)
    (hq : q ∈ L) (way : Way g ρ q false a.o a.way) (fit : numsOff L f f' = true) (h : numOf ρ st ν) (hh : Num.Holds f ν) : ∃ ν, numOf ρ s ν ∧ Num.Holds f' ν := by
  simp only [numsOff,Bool.and_eq_true,List.all_eq_true] at fit
  obtain ⟨⟨has,spans⟩,gaps⟩ := fit
  have old : ∀ y v, s.var ρ y = .ok v → st.var ρ y = .ok v ∨ q.loc = .var y := by
    intro y v hv
    obtain ⟨i,b,hi,hb,hl,rfl⟩ := Ku.Cover.var_ok ρ s hv
    obtain ⟨b0,h0,_,h2,h3⟩ := write_back hw root hb
    rcases h3 with ⟨_,h3⟩ | ⟨e,_⟩
    · exact .inl (by rw [h3]; exact var_of hi h0 (h2 ▸ hl))
    · obtain ⟨k0,_,_,h1,h2,_⟩ := way
      let r : Ref := ⟨i,[],false,none,0,false⟩
      have from_ : From g ρ (.var y) r := ⟨hi,rfl,rfl⟩
      exact .inr (mine_from_unique ht live (solo y i hi) from_ h1 (h2.trans e.symm))
  have same : ∀ K, keyOff L K = true → seen ρ s ν K = ν K := by
    intro K hK
    have hK := List.all_eq_true.mp hK q hq
    cases K with
    | var y =>
      cases hv : s.var ρ y with
      | ok v =>
        rcases old y v hv with e | e
        · cases v <;> simp only [seen,hv]; exact (h.1 y _ e).symm
        · rw [e] at hK; simp at hK
      | _ => simp only [seen,hv]
    | len y =>
      cases hv : s.var ρ y with
      | ok v =>
        rcases old y v hv with e | e
        · cases v with
          | ref o w wr z b nd =>
            cases z with
            | none => simp only [seen,hv]
            | some z => simp only [seen,hv]; exact (h.2 y _ _ _ _ _ _ _ e).symm
          | _ => simp only [seen,hv]
        · rw [e] at hK; simp at hK
      | _ => simp only [seen,hv]
  have hh := Num.has_right has hh
  refine ⟨_,seen_num (ν := ν),fun p hp => ?_,fun p hp => ?_⟩
  · rw [same _ (spans p hp)]; exact hh.1 p hp
  · have := gaps p hp
    rw [same _ this.1,same _ this.2]; exact hh.2 p hp

end Ku.First
