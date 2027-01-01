import Ku.EventIntCall
import Ku.FSwapMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-! # `old := replace(&mut y, x)` of whole numbers

The judge looks at it with nothing in `y` for a moment (`swapGhost`); what it says then, and behind it, is shown from what is known of
the numbers before the event. -/

/-- Nothing that this call can see leads anywhere. -/
def Plainly (g : Call) (ρ : Env) (st : St) : Prop :=
  ∀ l v, l ≠ .text → Lies g ρ st l v → refs v = [] ∧ (l.mark ≠ none → v.owned = [])

theorem IntSet.plainly (h : IntSet g g' ρ ρ' st s x n) (old : Plainly g ρ st) : Plainly g' ρ' s := by
  intro l v ht hl
  rcases h.back l v ht hl with ⟨h1,h2⟩ | ⟨_,h1⟩
  · exact ⟨h1,fun _ => h2⟩
  · exact old l v ht h1

theorem Plainly.aside (h : Plainly g ρ st) {f : Fact} (made : ∃ m ∈ f.marks, m.var = START) (last : f.last = [])
    (nums : ∃ ν, numOf ρ st ν ∧ Num.Holds f.nums ν) : Aside g ρ st f := by
  obtain ⟨m,hm,e⟩ := made
  refine ⟨⟨?_,⟨m,hm,e,fun l v _ ht hl r hr => by (rw [(h l v ht hl).1] at hr; cases hr),fun l x v hn hl _ r hr => ?_⟩,
    fun l v a _ ht hl r hr => by (rw [(h l v ht hl).1] at hr; cases hr),.inl last⟩,nums⟩
  · intro l n v k a s hm hl ho
    have ht : l ≠ .text := by rintro rfl; cases hm
    rw [(h l v ht hl).2 (by rw [hm]; simp)] at ho; cases ho
  · have ht : l ≠ .text := by rintro rfl; cases hn
    rw [(h l v ht hl).1] at hr; cases hr

/-- Nothing leads to a variable of this call. -/
theorem int_lone {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {y o : Nat} (ht : TypCore c g ρ st)
    (live : Live S g k ρ st d) (outs : ∀ x d r, ¬ g.outs x d r) (mine : g.mine y = true) (ho : ρ.lookup y = some o) : Lone g ρ y o := by
  have high : g.globs ≤ o := by
    have := live.locals y o ho
    rw [mine] at this; exact Nat.le_trans live.globals_le this
  have text := (live.fine.env y o ho).2.2
  have node := (ht.vars y o ho).2
  have firm : ∀ r, Firm g r → r.o ≠ o := by
    rintro r ⟨h | h | h,_⟩ rfl
    · omega
    · rw [text] at h; cases h
    · rw [node] at h; cases h
  refine ⟨ho,fun lt => absurd lt (by have := live.locals y o ho; rw [mine] at this; exact Nat.not_lt.mpr this),fun z hz => live.injective z y o hz ho,?_,firm⟩
  intro l r _ hf e
  cases l with
  | var z => rw [live.injective z y o (e ▸ hf.1) ho]
  | glob n => obtain ⟨h1,h2,_⟩ := hf; omega
  | text => have := hf.1; rw [e,text] at this; cases this
  | out x d =>
    rcases hf with h | ⟨_,_,_,_,h⟩
    · exact (outs _ _ _ h).elim
    · exact (firm r h e).elim
  | node => have := hf.1; rw [e,node] at this; cases this
  | raw => exact hf.elim

theorem ghost_plainly {ρ : Env} {st : St} {o : Nat} {b : Obj} (h : Plainly g ρ st) : Plainly g ρ (swapGhost st o b) := by
  have at_ : ∀ {i : Nat} {u : Obj}, (swapGhost st o b).objs[i]? = some u → u.val = .none ∨ st.objs[i]? = some u := by
    intro i u hu
    simp only [swapGhost,List.getElem?_set] at hu
    split at hu
    · split at hu
      · cases hu; exact .inl rfl
      · cases hu
    · exact .inr hu
  have none_ : ∀ {w : List Sel} {v : Val}, Val.none.get w = .ok v → refs v = [] ∧ v.owned = [] := by
    intro w v hv
    cases w with
    | nil => cases hv; exact ⟨rfl,rfl⟩
    | cons a w => cases a <;> simp [Val.get,Val.sel,bind,Got.bind] at hv
  intro l v ht hl
  cases l with
  | text => exact absurd rfl ht
  | out x d =>
    obtain ⟨r,u,h1,h2,h3,h4⟩ := hl
    rcases at_ h2 with e | h2
    · rw [e] at h4; have := none_ h4; exact ⟨this.1,fun _ => this.2⟩
    · exact h _ _ ht ⟨r,u,h1,h2,h3,h4⟩
  | node =>
    obtain ⟨i,u,⟨u',h0,h1⟩,h2,h3,rfl⟩ := hl
    rw [h2] at h0; cases h0
    rcases at_ h2 with e | h2
    · rw [e]; exact ⟨rfl,fun _ => rfl⟩
    · exact h .node _ ht ⟨i,u,⟨u,h2,h1⟩,h2,h3,rfl⟩
  | var x =>
    obtain ⟨i,u,h1,h2,h3,rfl⟩ := hl
    rcases at_ h2 with e | h2
    · rw [e]; exact ⟨rfl,fun _ => rfl⟩
    · exact h (.var x) _ ht ⟨i,u,h1,h2,h3,rfl⟩
  | glob x =>
    obtain ⟨i,u,h1,h2,h3,rfl⟩ := hl
    rcases at_ h2 with e | h2
    · rw [e]; exact ⟨rfl,fun _ => rfl⟩
    · exact h (.glob x) _ ht ⟨i,u,h1,h2,h3,rfl⟩
  | raw => obtain ⟨_,_,h,_⟩ := hl; exact h.elim

theorem ghost_num {ρ : Env} {st : St} {o : Nat} {b : Obj} (h : numOf ρ st ν) : numOf ρ (swapGhost st o b) ν := by
  have back : ∀ {x : Nat} {v : Val}, (swapGhost st o b).var ρ x = .ok v → v = .none ∨ st.var ρ x = .ok v := by
    intro x v hv
    obtain ⟨i,u,h1,h2,h3,rfl⟩ := Ku.Cover.var_ok ρ _ hv
    simp only [swapGhost,List.getElem?_set] at h2
    split at h2
    · split at h2
      · cases h2; exact .inl rfl
      · cases h2
    · exact .inr (var_of h1 h2 h3)
  refine ⟨fun x n hv => ?_,fun x o w wr i n b s hv => ?_⟩
  · rcases back hv with e | hv
    · cases e
    · exact h.1 x n hv
  · rcases back hv with e | hv
    · cases e
    · exact h.2 x o w wr i n b s hv

abbrev Began (f : Fact) : Prop := (∃ m ∈ f.marks, m.var = START) ∧ f.last = []

abbrev SwapInt (B : ScopedBoundary) (pr : Prog) (k i : Nat) (w : W) (old y x : Nat) : Prop :=
  let c := B.M.cx k
  let w0 := reset w i
  let H := swapHandW c w0 x
  let Th := swapThereW c w0 x ⟨.var y,[]⟩
  let Was := swapWasWholeW c w0 x y
  let Rep := swapReplacedW c Was.2 y old H.1 Was.1
  let Mid := swapMidWholeW c w0 old x y
  let End := (gets old (swapWholeOld y old Was.1) c Rep).2
  B.M.pending k i = none ∧ c.f.gone.map (·.getD i []) = some [] ∧ IntFun c ∧ NoLoans c ∧
  y ∈ B.bound k i ∧ y ∉ B.M.dead k i ∧ old ∉ B.M.dead k i ∧ c.f.mine.getD y true = true ∧ c.f.mine.getD old true = true ∧
  old ≠ y ∧ pr.solo k x = false ∧ c.D.own (handTy c x) = false ∧ SameNum (handTy c x) (handTy c y) ∧
  SameNum (B.M.S.ty k old) (handTy c y) ∧ SameNum (handTy c old) (handTy c y) ∧
  arenaTy c.D Th.1.ty = false ∧ arenaTy c.D (handTy c y) = false ∧
  Ok c H.2 ∧ Ok c Th.2 ∧ Ok c Was.2 ∧ Ok c Rep ∧ Ok c Mid ∧ Ok c (cleanJ [] c Mid).2 ∧
  Was.1.v.loans = [] ∧ Was.1.marks.contains y = false ∧ old < Rep.f.vs.size ∧
  Began Was.2.f ∧ Began Rep.f ∧ Began End.f ∧ keepsNums w.f.nums Was.2.f.nums = true ∧
  carriesNums y (.same x) w.f.nums Rep.f.nums = true ∧
  (w.f.nums.span.any fun q => q.1 == .var y && carriesNums old (.range q.2.1 q.2.2) Rep.f.nums End.f.nums) = true

theorem swap_int_site {B : ScopedBoundary} {pr : Prog} {k i : Nat} {fn : Fun} {e : Base.Ev} {w : W} {old y x : Nat}
    (q : Quiet B) (outs : ∀ g ρ, B.entry k g ρ → ApartEntry (B.M.cx k) g ∧ ∀ x d q, ¬ g.outs x d q)
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e) (hw : e.what = .swap old ⟨.var y,[]⟩ x) (fresh : e.anew = false)
    (hj : ((B.M.cx k).f.evs.getD i default).what = .swap old ⟨.var y,[]⟩ x)
    (fact : w.f = B.M.F k i) (next : Leads B k i e w) (h : SwapInt B pr k i w old y x) :
    ∀ rest, B.inv.does rest → ∀ ρ st g,
      LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i) → B.entry k g ρ →
      B.Names k i ρ st → Nonempty (SwapSite B pr rest k i ρ st g w) := by
  intro rest ih ρ st g live ent names
  obtain ⟨pend,gone,ints,none_,bound,notDead,notDeadOld,mineY,mineOld,ne,solo,own,same0,worldO,tyO,arena,plain,okHand,okThere,okWas,okRep,okMid,
    okClean,loans,noMark,size,began1,began2,began3,nums1,nums2,nums3⟩ := h
  have hg : e.gone = [] := next.gone
  have ha : AtCore (B.M.cx k) g ρ st w.f := by
    have := live.1; rw [pend] at this; rw [fact]; exact this
  obtain ⟨entry,outs⟩ := outs g ρ ent
  have L := live.2.1
  have plainly : Plainly g ρ st := fun l v ht h => int_seen ha ints none_ outs ht h
  obtain ⟨o,ho⟩ := names.bound y bound
  have mine : ∀ {z}, (B.M.cx k).f.mine.getD z true = true → g.mine z = true := fun h => (ha.typ.mine _).trans h
  have lone := int_lone ha.typ L outs (mine mineY) ho
  have tyY := (ha.typ.vars y o ho).1
  have arenaO : arenaTy g.S.D (g.T o).ty = false := by rw [ha.typ.D,tyY]; exact plain
  have noA := L.no_arena ho arenaO
  have owned : ∀ v, st.var ρ x = .ok v → v.owned = [] := by
    intro v hv
    obtain ⟨a,b,h1,h2,_,rfl⟩ := Ku.Cover.var_ok ρ st hv
    exact (int_slot ha ints h1 h2).plain.2.2
  have hand_ : ∀ {v s}, st.hand ρ x (pr.solo k x) = .ok (v,s) → st.var ρ x = .ok v ∧ s = st := by
    intro v s h
    obtain ⟨_,us,e1,len,all⟩ := hand_all (own := pr.solo k) [x] (l := []) (vs := [v]) (s := s)
      (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact ⟨solo,owned⟩)
      (by simp only [List.foldlM_cons,List.foldlM_nil,argE,h,bind,Got.bind,List.nil_append]; rfl)
    obtain ⟨u,h1,h2⟩ := all 0 x rfl
    rw [List.nil_append] at e1; subst e1
    cases h1
    exact ⟨h2,by assumption⟩
  have read_ : ∀ {s a u}, readP st ρ ⟨.var y,[]⟩ = .ok (a,s,u) → s = st ∧ st.var ρ y = .ok u := by
    intro s a u h
    have hp : st.place ρ ⟨.var y,[]⟩ = .ok ({o := o},st) := by
      simp [St.place,St.at_,Env.obj,ho,bind,Got.bind]
    simp only [readP,hp,bind,Got.bind] at h
    obtain ⟨v,hv,h⟩ := Got.bind_ok h
    cases h
    exact ⟨rfl,by simpa only [St.var,Env.obj,ho,bind,Got.bind] using hv⟩
  have numX : numeric (handTy (B.M.cx k) x) := same0.num
  have numY : numeric (handTy (B.M.cx k) y) := same0.eq ▸ numX
  have isInt : ∀ {z : Nat} {v : Val}, st.var ρ z = .ok v → v ≠ .none → numeric (handTy (B.M.cx k) z) → ∃ n, v = .int n := by
    intro z v hv nn hn
    obtain ⟨a,b,h1,h2,_,rfl⟩ := Ku.Cover.var_ok ρ st hv
    have ty := (ha.typ.vars z a h1).1
    have fit := (ha.typ.typed.fits a b h2).resolve_left nn
    rw [ty] at fit
    rcases numeric_val fit hn with e | h
    · refine absurd (e ▸ hv) (L.settled z a h1 ?_)
      rw [ty]; exact hn
    · exact h
  refine ⟨.wholeSwap {
    fn, e, x, old, y, fact, pending := pend, hf, he, hw, fresh, hj, gone := by rw [hg]; exact gone
    agree := solo.trans own.symm, move := fun h => by rw [solo] at h; cases h
    okHand, mine := mineY, arena, sameTy := same0.eq
    typeRead := ⟨⟨o,ho⟩,rfl,fun i hi => by cases hi⟩
    okThere, okWas, ghostRule := ?_, okGet := okRep, okBind := okMid, side := ?_
    okClean := by rw [hg]; exact okClean
    clean := fun g' r s _ _ _ _ => by rw [hg]; exact clean_none q ih
    dead := next.dead, guard := next.guard, selected := next.selected, facts := next.facts, next := next.next }⟩
  · intro s0 s v u a hh hr _ _
    obtain ⟨_,rfl⟩ := hand_ hh
    obtain ⟨rfl,_⟩ := read_ hr
    refine ⟨fun o' ho' => ?_,?_,fun o' b ho' hb => ?_⟩
    · rw [ho] at ho'; cases ho'; exact lone
    · intro l hl
      have hl : l ∈ (swapWasWholeW (B.M.cx k) (reset w i) x y).1.v.loans := hl
      rw [loans] at hl; cases hl
    · rw [ho] at ho'; cases ho'
      obtain ⟨ν,h1,h2⟩ := nums_keep ha.cov.nums nums1
      exact (ghost_plainly plainly).aside began1.1 began1.2 ⟨ν,ghost_num h1,h2⟩
  · intro s0 s o' b v u hh hr ho' hb ghost liveG fitV fitB _ _
    obtain ⟨hx,rfl⟩ := hand_ hh
    obtain ⟨rfl,hy⟩ := read_ hr
    rw [ho] at ho'; cases ho'
    obtain ⟨_,b',h1,h2,hl,e1⟩ := Ku.Cover.var_ok ρ s hy
    rw [ho] at h1; cases h1
    rw [hb] at h2; cases h2
    have nn : ∀ {v : Val} {t : Ty}, Fits g.S false g.T v t → v ≠ .none := by
      rintro v t h rfl
      cases h with
      | none h => cases h
    obtain ⟨n,rfl⟩ := isInt hx (nn fitV) numX
    obtain ⟨m,hm⟩ := isInt hy (e1 ▸ nn fitB) numY
    have hm : b.val = .int m := e1 ▸ hm
    have hy : s.var ρ y = .ok (.int m) := hm ▸ e1 ▸ hy
    have step : ∀ {t}, s.write {o := o} (.int n) = .ok t → IntSet g g ρ ρ s t y n := fun hw =>
      int_write noA L.injective ⟨rfl,rfl,rfl,rfl,rfl⟩ ho hw
    have numsT : ∀ {t}, s.write {o := o} (.int n) = .ok t → _ := fun hw => nums_int (step hw) ha.cov.nums (.same x) hx nums2
    have apart := fun {z} (h : (B.M.cx k).f.mine.getD z true = true) =>
      apart_mine (es := turns g.S.D (handTy (B.M.cx k) z)) ha.typ L (mine h) entry
    refine ⟨swapRename_core_plain noMark,⟨⟨o,ho⟩,notDead,fun o' ho' => ?_,apart mineY⟩,
      fun t hw => ((step hw).plainly plainly).aside began2.1 began2.2 (numsT hw),by rw [L.world]; exact worldO.eq,
      by rw [L.world]; exact worldO.eq.trans tyO.eq.symm,fun t hw => ?_⟩
    · rw [ho] at ho'; cases ho'; exact liveG.no_arena ho arenaO
    · obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp nums3
      simp only [Bool.and_eq_true,beq_iff_eq] at hq
      obtain ⟨hk,hq⟩ := hq
      have says : p.2.1 ≤ m ∧ m ≤ p.2.2 := by
        obtain ⟨ν,h1,h2,_⟩ := ha.cov.nums
        have := h2 p hp
        rw [hk,h1.1 y m hy] at this; exact this
      have pl := (step hw).plainly plainly
      have len : t.objs.length = s.objs.length := (write_objs hw).1
      have boundT : ∀ z a, ρ.lookup z = some a → a < t.objs.length := fun z a h => len ▸ L.var_bound h
      have noT : ∀ {a}, ρ.lookup old = some a → NoArenaAt t a := by
        intro a hoa j d hd
        cases hda : d.arena with
        | none => rfl
        | some r =>
          obtain ⟨d0,h1,h2⟩ := (step hw).arena j d r hd hda
          have := L.no_arena hoa (by rw [ha.typ.D,(ha.typ.vars old a hoa).1]; exact (congrArg (arenaTy _) tyO.eq).trans plain) j d0 h1
          rw [h2] at this; exact this
      rw [hm]
      have final : ∀ {g' ρ' u}, IntSet g g' ρ ρ' t u old m → Aside g' ρ' u (gets old (swapWholeOld y old _) (B.M.cx k) _).2.f := fun h =>
        (h.plainly pl).aside began3.1 began3.2 (nums_int h (numsT hw) (.range p.2.1 p.2.2) says hq)
      refine ⟨mine mineOld,?_,fun hn => ?_,fun hn => final (int_fresh boundT hn),fun u hs => ?_⟩
      · cases hoa : ρ.lookup old with
        | none => exact .inr ⟨rfl,size⟩
        | some a => exact .inl ⟨⟨a,hoa⟩,notDeadOld,fun a' ha' => by (rw [hoa] at ha'; cases ha'; exact noT hoa),apart mineOld⟩
      · exact Plainly.aside (fun l v ht h => pl l v ht (by cases l <;> first | exact h | exact absurd rfl ht)) began2.1 began2.2 (numsT hw)
      · cases hoa : ρ.lookup old with
        | none =>
          simp only [Base.set,hoa,Ku.Base.new] at hs
          have := congrArg (fun p => match p with | .ok (_,(r : Env)) => r.length | _ => 0) hs
          simp at this
        | some a =>
          simp only [Base.set,hoa,bind] at hs
          obtain ⟨_,_,hs⟩ := Got.bind_ok hs
          obtain ⟨s',hw',e⟩ := Got.bind_ok hs
          cases e
          exact final (int_write (noT hoa) L.injective same_loses hoa hw')

end Ku.Event.Revised
