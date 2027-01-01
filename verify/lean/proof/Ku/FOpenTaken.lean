import Ku.FOpen

/-! # `open_`, parts of a variable with one owner are taken out of it

The machine takes one part after the other and gives it to its name at once, and then what is left is given up. In between, the variable has a
value with holes in it, of which no fact is true. So the judge is followed in another order (`openTakenW`): all parts are looked at, what is left
is given up, the names get theirs. Memory comes out the same but for the times of the writes (`Owes`, EventAlikeOrder.lean); that the facts
come out the same is asked of the program. -/

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

/-- The same of a part that is taken out, when it is found and not yet taken. -/
def OpenTakenRule (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Place) (mv : Bool) (t : Ty) (w : W) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Ok c (part (.take q mv) true c w).2 →
  Safe (st.find ρ (some (p,a)) q) fun (b,s) => Same st s ∧ ∃ v, s.read b = .ok v ∧ v ≠ .none ∧
    AtCore c g ρ s (part (.take q mv) true c w).2.f ∧ Said g ρ s v t (part (.take q mv) true c w).1.v ∧
      Fits g.S false g.T v t ∧ ScalarReady t v ∧ (part (.take q mv) true c w).1.v.has = .full


theorem at_fixed {st : St} {ρ : Env} {l : List Step} {a : Base.At} (h : l.all fixedStep = true) :
    ∃ b, st.at_ ρ false a l = .ok (b,st) ∧ b.o = a.o ∧ b.way = a.way ++ selsOf l := by
  induction l generalizing a with
  | nil => exact ⟨a,rfl,rfl,by simp [selsOf]⟩
  | cons s l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    cases s with
    | part n =>
      obtain ⟨b,h1,h2,h3⟩ := ih (a := {a with way := a.way ++ [.part n],s := .none}) h.2
      exact ⟨b,h1,h2,by simp [h3,selsOf]⟩
    | in_ t n raw =>
      obtain ⟨b,h1,h2,h3⟩ := ih (a := {a with way := a.way ++ [.in_ t n raw],s := .none}) h.2
      exact ⟨b,h1,h2,by simp [h3,selsOf]⟩
    | _ => simp [fixedStep] at h

theorem selsOf_ne {l : List Step} (ne : l ≠ []) (h : l.all fixedStep = true) : selsOf l ≠ [] := by
  cases l with
  | nil => exact (ne rfl).elim
  | cons s l => cases s <;> simp_all [selsOf,fixedStep]

theorem Alike.said {g : Call} {ρ : Env} {st s : St} {v : Val} {t : Ty} {A : VF} (a : Alike st s) (h : Said g ρ st v t A) : Said g ρ s v t A := by
  refine ⟨⟨h.val.empty,h.val.full,h.val.loans,fun k hk => ⟨(h.val.codes k hk).1,fun nb p hp => ?_⟩,fun e r hr => ?_⟩,h.node⟩
  · obtain ⟨l,h1,h2⟩ := (h.val.codes k hk).2 nb p hp
    exact ⟨l,h1,a.is.mpr h2⟩
  · obtain ⟨l,h1,h2,h3⟩ := h.val.good e r hr
    exact ⟨l,h1,h2,fun z => a.there.mpr (h3 z)⟩

theorem set_no_stop {st : St} {ρ : Env} {x : Nat} {v : Val} (h : Base.set st ρ x v = .stop) : False := by
  have obj : ∀ (s : St) o, s.obj o ≠ .stop := by
    intro s o h; unfold St.obj at h; split at h
    · split at h <;> cases h
    · cases h
  unfold Base.set at h
  cases hx : ρ.lookup x with
  | none => rw [hx] at h; cases h
  | some o =>
    rw [hx] at h
    simp only [St.var,Env.obj,hx,St.read,St.write,bind,Got.bind] at h
    cases h1 : st.obj o with
    | stop => exact obj _ _ h1
    | bad _ => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h
      simp only [Val.get] at h
      cases h2 : (st.loses b.val).obj o with
      | stop => exact obj _ _ h2
      | bad _ => rw [h2] at h; cases h
      | ok b' => rw [h2] at h; simp [Val.set] at h

/-! ## All parts are looked at -/

/-- The same of a number that is read there. -/
def OpenTakenNum (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Place) (lo hi : Int) (t : Ty) (w : W) : Prop :=
  AtCore c g ρ st w.f → Live S g k ρ st d → Ok c (part (.num (.cut lo hi (.at_ q))) true c w).2 →
  (t.int = true ∨ t = .bool) ∧ Safe (st.find ρ (some (p,a)) q) fun (b,s) => Same st s ∧
    (s.read b = .ok .junk ∨ ∃ n, s.read b = .ok (.int n)) ∧ AtCore c g ρ s (part (.num (.cut lo hi (.at_ q))) true c w).2.f

def OpenTakeRule (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St)
    (p : Place) (a : Base.At) (q : Place) (h : How) (t : Ty) (w : W) : Prop :=
  match h with
  | .out => OpenTakenRule S c g k d ρ st p a q true t w
  | .copy => OpenTakenRule S c g k d ρ st p a q false t w
  | .num lo hi => OpenTakenNum S c g k d ρ st p a q lo hi t w

/-- The parts, each from the fact that the ones before it left, all in the memory in which none was taken out. -/
def OpenTakenParts (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (ρ : Env) (st : St) (p : Place) (a : Base.At) : List Take → W → Prop
  | [],_ => True
  | (x,q,h)::l,w => Ok c (part (h.part q) true c w).2 ∧ OpenTakeRule S c g k d ρ st p a q h (handTy c x) w ∧
      OpenTakenParts S c g k d ρ st p a l (part (h.part q) true c w).2

/-- What a name can be given: a place of its own in `y`. -/
structure TakePlace (c : Cx) (ρ : Env) (y : Nat) (x : Take) : Prop where
  other : x.1 ≠ y
  root : x.2.1.root = .var y
  way : x.2.1.way ≠ [] ∧ x.2.1.way.all fixedStep = true
  copy : x.2.2 = .copy → c.D.own (handTy c x.1) = false

/-- What a name gets is known beforehand, or it is a number: of bytes that say nothing, any number may come. -/
def Comes (o : Option Val) (v : Val) : Prop := match o with | some u => v = u | none => ∃ n, v = .int n

/-- The values, on their way: what the judge says of each is so. -/
def TakenSaid (c : Cx) (g : Call) (ρ : Env) (st : St) : List (Nat × Judge.Got) → List (Option Val) → Prop
  | [],[] => True
  | (x,G)::l,o::vs => (∀ v, Comes o v → Said g ρ st v (handTy c x) G.v ∧ Fits g.S false g.T v (handTy c x) ∧ ScalarReady (handTy c x) v ∧ G.v.has = .full) ∧
      TakenSaid c g ρ st l vs
  | _,_ => False

/-- What is read where a part is. -/
def Lain (h : How) (o : Option Val) (u : Val) : Prop := match h, o with
  | .num .., none => u = .junk ∨ ∃ n, u = .int n
  | .out, some v | .copy, some v => u = v ∧ v ≠ .none
  | _, _ => False

/-- The values lie where the parts are. -/
def TakenThere (o : Nat) (st : St) : List Take → List (Option Val) → Prop
  | [],[] => True
  | (_,q,h)::l,v::vs => (∀ b : Base.At, b.o = o → b.way = selsOf q.way → ∃ u, st.read b = .ok u ∧ Lain h v u) ∧ TakenThere o st l vs
  | _,_ => False

theorem num_said {g : Call} {ρ : Env} {st : St} {n : Int} {t : Ty} : Said g ρ st (.int n) t ({} : Judge.Got).v :=
  ⟨⟨by simp,by simp,by simp [refs],by simp [codesOf],by simp [refs]⟩,by simp [refs]⟩

theorem part_num_got {c : Cx} {q : Place} {lo hi : Int} {w : W} : (part (.num (.cut lo hi (.at_ q))) true c w).1 = {} := by
  unfold part
  simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
  cases there q true c w <;> rfl

theorem find_take {st : St} {ρ : Env} {y : Nat} {a : Base.At} {q : Place} (root : q.root = .var y) (aw : a.way = [])
    (way : q.way.all fixedStep = true) :
    ∃ b, st.find ρ (some (⟨.var y,[]⟩,a)) q = .ok (b,st) ∧ b.o = a.o ∧ b.way = selsOf q.way := by
  obtain ⟨b,h1,h2,h3⟩ := at_fixed (st := st) (ρ := ρ) (a := a) way
  refine ⟨b,?_,h2,by rw [h3,aw]; rfl⟩
  unfold St.find
  dsimp only
  rw [ite_eq_left ⟨root.symm,by simp⟩]
  simpa using h1

theorem read_at {st : St} {a b : Base.At} (o : a.o = b.o) (w : a.way = b.way) : st.read a = st.read b := by
  simp only [St.read,o,w]

theorem taken_parts_core {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {ρ : Env} {st : St} {y : Nat} {a : Base.At}
    {l : List Take} {w : W} (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (aw : a.way = [])
    (places : ∀ x ∈ l, TakePlace c ρ y x) (rules : OpenTakenParts S c g k d ρ st ⟨.var y,[]⟩ a l w) :
    ∃ vs, AtCore c g ρ st (takenPartsW c l w).2.f ∧ TakenSaid c g ρ st (takenPartsW c l w).1 vs ∧ TakenThere a.o st l vs := by
  induction l generalizing w with
  | nil => exact ⟨[],h,trivial,trivial⟩
  | cons z l ih =>
    obtain ⟨x,q,how⟩ := z
    obtain ⟨ok,rule,more⟩ := rules
    have pl := places _ (List.mem_cons_self ..)
    obtain ⟨b,find,bo,bw⟩ := find_take (st := st) (ρ := ρ) pl.root aw pl.way.2
    have one : ∃ o, AtCore c g ρ st (part (how.part q) true c w).2.f ∧
        (∀ v, Comes o v → Said g ρ st v (handTy c x) (part (how.part q) true c w).1.v ∧ Fits g.S false g.T v (handTy c x) ∧
          ScalarReady (handTy c x) v ∧ (part (how.part q) true c w).1.v.has = .full) ∧ ∃ u, st.read b = .ok u ∧ Lain how o u := by
      cases how with
      | num lo hi =>
        obtain ⟨ty,r⟩ := rule h live ok
        rw [find] at r
        obtain ⟨_,read,ha⟩ := r
        refine ⟨none,ha,?_,?_⟩
        · rintro v ⟨n,rfl⟩
          show Said _ _ _ _ _ (part (.num (.cut lo hi (.at_ q))) true c w).1.v ∧ _ ∧ _ ∧ (part (.num (.cut lo hi (.at_ q))) true c w).1.v.has = .full
          rw [part_num_got]
          exact ⟨num_said,.int (ty.imp_right .inl),scalar_ready_int _,rfl⟩
        · rcases read with r | ⟨n,r⟩
          · exact ⟨_,r,.inl rfl⟩
          · exact ⟨_,r,.inr ⟨n,rfl⟩⟩
      | _ =>
        have r := rule h live ok
        rw [find] at r
        obtain ⟨_,v,read,ne,ha,said,fit,scalar,full⟩ := r
        exact ⟨some v,ha,fun _ e => by cases e; exact ⟨said,fit,scalar,full⟩,v,read,rfl,ne⟩
    obtain ⟨o,ha,said,u,read,lain⟩ := one
    obtain ⟨vs,h1,h2,h3⟩ := ih ha (fun x hx => places x (List.mem_cons_of_mem _ hx)) more
    exact ⟨o::vs,h1,⟨said,h2⟩,⟨fun b' e w => ⟨u,(read_at (e.trans bo.symm) (w.trans bw.symm)).trans read,lain⟩,h3⟩⟩

theorem takenMarks_core {c : Cx} {g : Call} {ρ : Env} {st : St} {r : Found} {marks : List Nat} {l : List Take} {w : W}
    (h : AtCore c g ρ st w.f) : AtCore c g ρ st (takenMarksW c r marks l w).f := by
  induction l generalizing w with
  | nil => exact h
  | cons x l ih => exact ih (openMarksW_core h)

theorem TakenSaid.map {c : Cx} {g g' : Call} {ρ ρ' : Env} {st st' : St} {l : List (Nat × Judge.Got)} {vs : List (Option Val)}
    (h : TakenSaid c g ρ st l vs) (f : ∀ z ∈ l, ∀ v, Said g ρ st v (handTy c z.1) z.2.v → Fits g.S false g.T v (handTy c z.1) →
      Said g' ρ' st' v (handTy c z.1) z.2.v ∧ Fits g'.S false g'.T v (handTy c z.1)) : TakenSaid c g' ρ' st' l vs := by
  induction l generalizing vs with
  | nil => cases vs <;> exact h
  | cons z l ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      obtain ⟨h1,h5⟩ := h
      refine ⟨fun u e => ?_,ih h5 fun z hz => f z (List.mem_cons_of_mem _ hz)⟩
      obtain ⟨h1,h2,h3,h4⟩ := h1 u e
      have r := f z (List.mem_cons_self ..) u h1 h2
      exact ⟨r.1,r.2,h3,h4⟩

theorem TakenSaid.named {c : Cx} {g : Call} {ρ : Env} {st : St} {l : List (Nat × Judge.Got)} {vs : List (Option Val)} {f : Judge.Got → Judge.Got}
    (h : TakenSaid c g ρ st l vs) (e : ∀ G, (f G).v = G.v) : TakenSaid c g ρ st (l.map fun x => (x.1,f x.2)) vs := by
  induction l generalizing vs with
  | nil => exact h
  | cons z l ih =>
    cases vs with
    | nil => exact h
    | cons v vs => exact ⟨fun u hu => by rw [e]; exact h.1 u hu,ih h.2⟩

theorem TakenThere.map {o : Nat} {st st' : St} {l : List Take} {vs : List (Option Val)} (h : TakenThere o st l vs)
    (f : ∀ z ∈ l, ∀ v, ∀ b : Base.At, b.o = o → b.way = selsOf z.2.1.way → st.read b = .ok v → st'.read b = .ok v) : TakenThere o st' l vs := by
  induction l generalizing vs with
  | nil => cases vs <;> exact h
  | cons z l ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      obtain ⟨h2,h3⟩ := h
      exact ⟨fun b o w => by obtain ⟨u,r,e⟩ := h2 b o w; exact ⟨u,f z (List.mem_cons_self ..) u b o w r,e⟩,ih h3 fun z hz => f z (List.mem_cons_of_mem _ hz)⟩

/-! ## The names get theirs -/

/-- What the names need, each in the memory that the ones before it left. All but the last one have to be bound already: so no name leads
elsewhere while there are values on their way. -/
def TakenGetsRules (S : World) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (m : Fun) (e : Ev) (ρ : Env) :
    List (Nat × Judge.Got) → List (Option Val) → W → St → Prop
  | (x,G)::l,o::vs,w,st =>
    (x ∈ writesSlot e.what ∧ g.S.ty k x = handTy c x ∧ Ok c (gets x (openGot c x G) c w).2 ∧
      (assignSiteCheck c.f m e d w.f = true ∧ arenaNamesCheck w.f = true)) ∧
    (∀ v, Comes o v → AtCore c g ρ st w.f → Live S g k ρ st d → AssignAfterContracts c g k ρ st w x v (openGot c x G)) ∧
    (l = [] ∨ (∃ o, ρ.lookup x = some o) ∧ ∀ z ∈ l, Free c {loc := .var x} (turns g.S.D (handTy c x)) z.2.v.loans) ∧
    ∀ v s, Comes o v → Base.set st ρ x v = .ok (s,ρ) → TakenGetsRules S c g k d m e ρ l vs (gets x (openGot c x G) c w).2 s
  | _,_,_,_ => True

theorem make_take {s : St} {ρ : Env} {y : Nat} {a b : Base.At} {q : Place} {h : How} {o : Option Val} {u : Val}
    (find : s.find ρ (some (⟨.var y,[]⟩,a)) q = .ok (b,s)) (read : s.read b = .ok u) (lain : Lain h o u)
    (copy : h = .copy → ∀ v, Comes o v → v.owned = []) :
    ∃ v s2, Comes o v ∧ (h.part q).make s ρ (some (⟨.var y,[]⟩,a)) = .ok (v,s2) ∧ (h = .out ∧ s.write b .none = .ok s2 ∨ h ≠ .out ∧ Same s s2) := by
  cases h with
  | num lo hi =>
    cases o with
    | some _ => exact lain.elim
    | none =>
      rcases lain with rfl | ⟨n,rfl⟩
      · exact ⟨.int (lo + (s.any.1 - lo) % (hi - lo + 1)),s.any.2.saw b,⟨_,rfl⟩,by simp only [How.part,Part.make,find,read,bind,Got.bind,St.num],.inr ⟨by simp,(same_any (st := s)).trans same_saw⟩⟩
      · exact ⟨.int (lo + (n - lo) % (hi - lo + 1)),s.saw b,⟨_,rfl⟩,by simp only [How.part,Part.make,find,read,bind,Got.bind,St.num],.inr ⟨by simp,same_saw⟩⟩
  | out =>
    cases o with
    | none => exact lain.elim
    | some v =>
      obtain ⟨rfl,ne⟩ := lain
      obtain ⟨s2,hw⟩ := read_write_exists read .none
      refine ⟨u,s2,rfl,?_,.inl ⟨rfl,hw⟩⟩
      simp only [How.part,Part.make,find,read,bind,Got.bind]
      cases u <;> simp_all
  | copy =>
    cases o with
    | none => exact lain.elim
    | some v =>
      obtain ⟨rfl,ne⟩ := lain
      have own := copy rfl u rfl
      refine ⟨u,s.saw b,rfl,?_,.inr ⟨by simp,same_saw⟩⟩
      simp only [How.part,Part.make,find,read,bind,Got.bind]
      cases u <;> simp_all

/-- `s`: the memory of the machine, in which the variable still has what is left. `t`: where that has been given up. -/
theorem taken_gets_core {S : World} {c : Cx} {g : Call} {k : Nat} {d : List Nat} {m : Fun} {e : Ev} {ρ : Env} {y : Nat} {a : Base.At}
    {l : List Take} {gs : List (Nat × Judge.Got)} {vs : List (Option Val)} {w : W} {s t : St}
    (he : e ∈ m.evs) (h : AtCore c g ρ t w.f) (live : Live S g k ρ t d) (D : g.S.D = c.D) (aw : a.way = [])
    (owes : Owes a.o s t) (off : ∀ x o, x ≠ y → ρ.lookup x = some o → o ≠ a.o)
    (names : gs.map (·.1) = l.map (·.1)) (places : ∀ x ∈ l, TakePlace c ρ y x)
    (ways : l.Pairwise fun a b => a.2.2 = .out → partWays (selsOf a.2.1.way) (selsOf b.2.1.way) = true)
    (said : TakenSaid c g ρ t gs vs) (there_ : TakenThere a.o s l vs)
    (more : w.f.more = none) (rules : TakenGetsRules S c g k d m e ρ gs vs w t) :
    Safe ((takes l).foldlM (openE ⟨.var y,[]⟩ a) (s,ρ)) fun (s',ρ') =>
      ∃ g' t', Grown g g' ∧ AtCore c g' ρ' t' (takenGetsW c gs w).f ∧ Live S g' k ρ' t' d ∧ Owes a.o s' t' ∧ (takenGetsW c gs w).f.more = none := by
  induction l generalizing gs vs w s t with
  | nil =>
    cases gs with
    | nil => exact ⟨g,t,Grown.refl g,h,live,owes,more⟩
    | cons => simp at names
  | cons z l ih =>
    obtain ⟨x',q,how⟩ := z
    cases gs with
    | nil => simp at names
    | cons z' gs =>
    obtain ⟨x,G⟩ := z'
    simp only [List.map_cons,List.cons.injEq] at names
    obtain ⟨rfl,names⟩ := names
    cases vs with
    | nil => exact said.elim
    | cons o vs =>
    obtain ⟨comes,said⟩ := said
    obtain ⟨at_,there_⟩ := there_
    obtain ⟨⟨hx,world,ok,check⟩,assign,last,next⟩ := rules
    have pl := places _ (List.mem_cons_self ..)
    obtain ⟨b,find,bo,bw⟩ := find_take (st := s) (ρ := ρ) pl.root aw pl.way.2
    obtain ⟨u,read,lain⟩ := at_ b bo bw
    have copy : how = .copy → ∀ v, Comes o v → v.owned = [] := fun e v hv => plain_no_owned (comes v hv).2.1 (by rw [D]; exact pl.copy e)
    obtain ⟨v,s2,hv,make,how_⟩ := make_take find read lain copy
    obtain ⟨sv,fit,scalar,full⟩ := comes v hv
    obtain ⟨ways1,ways2⟩ := List.pairwise_cons.mp ways
    -- the part is out
    have step : Owes a.o s2 t ∧ TakenThere a.o s2 l vs := by
      rcases how_ with ⟨rfl,hw⟩ | ⟨_,same⟩
      · refine ⟨bo ▸ (Owes.take (b := b) (bo.symm ▸ owes) (by rw [bw]; exact selsOf_ne pl.way.1 pl.way.2) hw),?_⟩
        exact there_.map fun z hz v b' o w' r => read_write_apart (bo.trans o.symm) (by rw [bw,w']; exact ways1 z hz rfl) hw r
      · exact ⟨owes.same same,there_.map fun _ _ _ _ _ _ r => same.read.trans r⟩
    obtain ⟨owes2,there2⟩ := step
    have nx : ∀ o, ρ.lookup x = some o → o ≠ a.o := fun o ho => off x o pl.other ho
    have moreNext : (gets x (openGot c x G) c w).2.f.more = none := by
      rw [gets_more_fact ok]
      unfold getsMore
      split
      · exact more
      · rfl
    have eq : (takes ((x,q,how)::l)).foldlM (openE ⟨.var y,[]⟩ a) (s,ρ) =
        (Base.set s2 ρ x v).bind fun sr => (takes l).foldlM (openE ⟨.var y,[]⟩ a) sr := by
      unfold takes
      rw [List.map_cons,List.foldlM_cons]
      simp only [openE,bind,make,Got.bind]
    rw [eq]
    have contract := assign v hv h live
    rcases last with rfl | ⟨⟨ox,bound⟩,free⟩
    · -- the last one
      have e0 : l = [] := by cases l <;> simp_all
      subst e0
      have set := assign_checked_grow_core (G := openGot c x G) h live (world.symm ▸ fit) (world.symm ▸ scalar) world sv full he hx check contract ok
      cases hset : Base.set t ρ x v with
      | stop => exact (set_no_stop hset).elim
      | bad why => rw [hset] at set; exact set.elim
      | ok sr =>
        obtain ⟨t2,ρ'⟩ := sr
        rw [hset] at set
        obtain ⟨g',hg,_,hat,hlt⟩ := set
        obtain ⟨s3,h3,owes3,_⟩ := owes2.set nx hset
        rw [h3]
        exact ⟨g',t2,hg,hat,hlt,owes3,moreNext⟩
    · have set := assign_checked_keep_core (G := openGot c x G) h live (world.symm ▸ fit) (world.symm ▸ scalar) world sv full he hx check contract ok bound
      cases hset : Base.set t ρ x v with
      | stop => exact (set_no_stop hset).elim
      | bad why => rw [hset] at set; exact set.elim
      | ok sr =>
        obtain ⟨t2,ρ'⟩ := sr
        rw [hset] at set
        obtain ⟨er,hat,hlt,keep⟩ := set
        rw [er] at hset
        obtain ⟨s3,h3,owes3,bare⟩ := owes2.set nx hset
        rw [h3]
        exact ih (gs := gs) (vs := vs) (w := (gets x (openGot c x G) c w).2) hat hlt owes3 names (fun z hz => places z (List.mem_cons_of_mem _ hz)) ways2
          (said.map fun z hz v h1 h2 => ⟨keep v _ _ h2 h1 (free z hz),h2⟩)
          (there2.map fun _ _ _ b' o _ r => read_bareAt (by rw [o]; exact bare) r) moreNext (next v t2 hv hset)

theorem takenParts_names (c : Cx) (l : List Take) (w : W) : (takenPartsW c l w).1.map (·.1) = l.map (·.1) := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih => obtain ⟨x,q,mv⟩ := x; simp only [takenPartsW,List.map_cons,ih]

/-! ## The event -/

/-- What the names need whose parts are taken out of `y`. -/
structure OpenTakenReady (S : World) (pr : Prog) (c : Cx) (g : Call) (k : Nat) (d : List Nat) (fn : Fun) (e : Ev) (ρ : Env) (st : St)
    (y : Nat) (l : List Take) (apart : Bool) (w : W) : Prop where
  /-- the order in which what is left is given up first comes out at the same -/
  same : (openMidJ ⟨.var y,[]⟩ (takes l) apart c w).2.f = (openTakenW c y l apart w).f
  goes : ((l.any fun x => x.2.2.isOut) || apart && c.D.own (openHeadJ ⟨.var y,[]⟩ c w).1.1.ty) = true
  solo : pr.solo k y = true
  places : ∀ x ∈ l, TakePlace c ρ y x
  ways : l.Pairwise fun a b => a.2.2 = .out → partWays (selsOf a.2.1.way) (selsOf b.2.1.way) = true
  full : ((openTakenPartW c y l w).f.vs.getD y {}).has = .full
  okLeft : Ok c (openTakenLeftW c y l apart w)
  off : ∀ z ∈ openTakenGots c y l w, Off y z.2.v.loans
  parts : ∀ a s, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) →
    OpenTakenParts S c g k d ρ s ⟨.var y,[]⟩ a l (openHeadJ ⟨.var y,[]⟩ c w).2
  left : ∀ a s, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) →
    AtCore c g ρ s (openTakenPartW c y l w).f → GiveUpRule g ρ s (openTakenLeftW c y l apart w).f y
  gets : ∀ a s vs t, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) → TakenThere a.o s l vs → s.spend a = .ok t →
    TakenGetsRules S c g k d fn e ρ (openTakenGots c y l w) vs (openTakenLeftW c y l apart w) t

theorem event_open_taken_core {M : Form} {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {y : Nat} {l : List Take} {apart : Bool} {t : Ty} {b : Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨.var y,[]⟩ (takes l) apart)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨.var y,[]⟩ (takes l) apart)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (type : ReadType (M.cx k) g ρ ⟨.var y,[]⟩ t b)
    (okThere : Ok (M.cx k) (there ⟨.var y,[]⟩ false (M.cx k) (reset w i)).2)
    (start : OpenStartReady pr g k ρ st ⟨.var y,[]⟩ (there ⟨.var y,[]⟩ false (M.cx k) (reset w i)).1 t b)
    (ready : OpenTakenReady M.S pr (M.cx k) g k (M.dead k i) fn e ρ st y l apart (reset w i))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openMidJ ⟨.var y,[]⟩ (takes l) apart (M.cx k) (reset w i)).2).2)
    (clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openMidJ ⟨.var y,[]⟩ (takes l) apart (M.cx k) (reset w i)).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', CoreGuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', CoreSelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', CoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  rw [open_names_machine hf he hw]
  refine Safe.bind (open_start_core_live (w := reset w i) h live (.inl (by simp)) type okThere start)
    fun (a,s) hp ⟨ha,hl,_,right⟩ => ?_
  dsimp only
  rw [right]
  have spent : pr.spent k ⟨.var y,[]⟩ (takes l) apart = true := by
    have e0 : ∀ f : Nat × Part → Bool, (∀ x h q, f (x,How.part q h) = h.isOut) → (takes l).any f = l.any fun x => x.2.2.isOut := by
      intro f h; unfold takes; rw [List.any_map]; congr 1; funext x; exact h ..
    have gs : ((l.any fun x => x.2.2.isOut) || apart) = true := by
      have gs := ready.goes
      cases apart <;> simp_all
    simp only [Prog.spent,ready.solo,Bool.true_and]
    rw [e0 _ (fun _ h _ => by cases h <;> rfl),Bool.or_comm]; exact gs
  rw [spent]
  have at_ : ρ.lookup y = some a.o ∧ a.way = [] := by
    have solo := ready.solo
    simp only [St.right,solo,ite_true,Env.obj,bind] at right
    cases el : ρ.lookup y with
    | none => rw [el] at right; cases right
    | some o =>
      rw [el] at right
      simp only [Got.bind] at right
      split at right
      · rename_i hh; exact ⟨by rw [hh.1],hh.2⟩
      · cases right
  obtain ⟨vs,ha1,said,there_⟩ := taken_parts_core ha hl at_.2 ready.places (ready.parts a s hp)
  replace said : TakenSaid (M.cx k) g ρ s (openTakenGots (M.cx k) y l (reset w i)) vs := said.named fun _ => openName_v
  -- the judge's order
  have ha2 : AtCore (M.cx k) g ρ s (openTakenPartW (M.cx k) y l (reset w i)).f := takenMarks_core ha1
  have give := ready.left a s hp ha2
  have moved := (tri_openRest (c := M.cx k) (r := (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.1) (y := y)
    (asked := (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.2.2.2) (names := takes l) (took := l.any fun x => x.2.2.isOut)
    (apart := apart && (M.cx k).D.own (openHeadJ ⟨.var y,[]⟩ (M.cx k) (reset w i)).1.1.ty)
    (f := (openTakenPartW (M.cx k) y l (reset w i)).f) ready.goes).spec _ rfl ready.okLeft
  have given := give_up_core (y := y) ha2 hl ready.full at_.1 at_.2 moved.1 moved.2 give
  obtain ⟨c,hc,clive⟩ : ∃ c, s.objs[a.o]? = some c ∧ c.live = true := by
    obtain ⟨o,c,h1,h2,h3⟩ := ha2.cov.there y ready.full
    rw [at_.1] at h1; cases h1; exact ⟨c,h2,h3⟩
  have plain := var_no_arena_core ha hl at_.1 hc
  cases hspend : s.spend a with
  | stop =>
    exfalso
    have : ∃ t, s.spend a = .ok t := by
      rw [spend_eq at_.2]
      have read : s.read a = .ok c.val := by simp [St.read,St.obj,hc,clive,at_.2,bind,Got.bind,Val.get]
      rw [read]
      have same : Same s (c.val.left.foldl St.loses s) := same_foldl (fun _ _ => same_loses) _
      exact write_ok (by rw [same.objs]; exact hc) clive
    rw [hspend] at this; obtain ⟨_,h⟩ := this; cases h
  | bad why => rw [hspend] at given; exact given.elim
  | ok t1 =>
    rw [hspend] at given
    obtain ⟨ht1,hl1,t0,hw0,al⟩ := given
    have left := write_left hw0 (hand_write_lasts hw0 (give.arena _ at_.1))
    have said1 := said.map (g' := g) (ρ' := ρ) (st' := t1) fun z hz v h1 h2 =>
      ⟨al.said (said_after_move h1 left (give.lone _ at_.1) ha.tab (ready.off z hz)),h2⟩
    have names := taken_gets_core (List.mem_of_getElem? he) ht1 hl1 ha.typ.D at_.2 (Owes.start hc clive plain hw0 al)
      (fun x o ne ho e => ne (hl.injective x y a.o (e ▸ ho) at_.1)) (by unfold openTakenGots; rw [List.map_map]; exact takenParts_names ..) ready.places ready.ways said1 there_ moved.2
      (ready.gets a s vs t1 hp there_ hspend)
    show Safe (((takes l).foldlM (openE ⟨.var y,[]⟩ a) (s,ρ)).bind _) _
    refine Safe.bind names fun (s3,ρ') hfold ⟨g',t2,hg,hat,hlt,owes,more⟩ => ?_
    obtain ⟨s4,h4,al2⟩ := owes.spend at_.2
    show Safe ((s3.spend a).bind fun s => doneE rest k e s ρ') _
    rw [h4]
    have after := congrArg W.f (open_judge_mid (w := w) hj gone).symm
    exact done_core_live_dead (w := w) (i := i) (mid := (openMidJ ⟨.var y,[]⟩ (takes l) apart (M.cx k) (reset w i)).2)
      hg (ready.same.symm ▸ hat.alike al2 more) (hlt.alike al2) okClean (clean g' s4 ρ' hg (hw ▸ EnvStep.open_ _ hfold)) after dead (guard ρ') (selected ρ') (edge ρ')
      (by intro r hr; rw [hw] at hr; cases hr)

/-! ## The sites -/

/-- Names for what lies there, for copies and for what is lent; `apart`: the rest of the variable is given up. -/
structure NamesOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBind B pr k i w where
  p : Place
  names : List (Nat × Part)
  apart : Bool
  t : Ty
  b : Bool
  hw : e.what = .open_ p names apart
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ p names apart
  hP : FindReady (B.M.cx k) g ρ st (reset w i).f p
  type : ReadType (B.M.cx k) g ρ p t b
  okThere : Ok (B.M.cx k) (there p false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st p (there p false (B.M.cx k) (reset w i)).1 t b
  ready : OpenNamesReady B.M.S pr (B.M.cx k) g k (B.M.dead k i) fn e ρ st p names apart (reset w i)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openMidJ p names apart (B.M.cx k) (reset w i)).2).2
  clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (openMidJ p names apart (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)

theorem namesOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : NamesOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_ h
  have edge := fun ρ' => site.edge (ρ := ρ') ih ent scope (g := g)
  exact event_open_names_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.hP site.type site.okThere site.start site.ready site.okClean site.clean site.dead site.guard site.selected edge

/-- Parts of a variable with one owner go to names: what is left is given up. -/
structure TakenOpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteBind B pr k i w where
  y : Nat
  takes_ : List Take
  apart : Bool
  t : Ty
  b : Bool
  hw : e.what = .open_ ⟨.var y,[]⟩ (takes takes_) apart
  hj : ((B.M.cx k).f.evs.getD i default).what = .open_ ⟨.var y,[]⟩ (takes takes_) apart
  type : ReadType (B.M.cx k) g ρ ⟨.var y,[]⟩ t b
  okThere : Ok (B.M.cx k) (there ⟨.var y,[]⟩ false (B.M.cx k) (reset w i)).2
  start : OpenStartReady pr g k ρ st ⟨.var y,[]⟩ (there ⟨.var y,[]⟩ false (B.M.cx k) (reset w i)).1 t b
  ready : OpenTakenReady B.M.S pr (B.M.cx k) g k (B.M.dead k i) fn e ρ st y takes_ apart (reset w i)
  okClean : Ok (B.M.cx k) (cleanJ e.gone (B.M.cx k) (openMidJ ⟨.var y,[]⟩ (takes takes_) apart (B.M.cx k) (reset w i)).2).2
  clean : ∀ g' s ρ', Grown g g' → EnvStep (binds e.what) ρ ρ' → CoreCleanRule B.M.S (B.M.cx k) k rest g' ρ' s (openMidJ ⟨.var y,[]⟩ (takes takes_) apart (B.M.cx k) (reset w i)).2 e.gone (B.M.dead k i)

theorem takenOpen_induction {B : ScopedBoundary} {pr : Prog} {rest : Rest}
    {n k i : Nat} {ρ : Env} {st : St} {g : Call} {w : W}
    (ih : (B.near ρ).does rest) (ent : B.entry k g ρ) (scope : k ∈ B.scope)
    (h : LiveMaskedCore B.M.S (B.M.cx k) g k ρ st (B.M.F k i) (B.M.pending k i) (B.M.dead k i))
    (site : TakenOpenSite B pr rest k i ρ st g w) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => B.M.Ret k g v s := by
  have ha := site.at_ h
  have edge := fun ρ' => site.edge (ρ := ρ') ih ent scope (g := g)
  exact event_open_taken_core site.hf site.he site.hw site.hj site.gone ha h.2.1 site.type site.okThere site.start site.ready site.okClean site.clean site.dead site.guard site.selected edge

/-- That every `open_` that is reached is one of these is for I to show: `EventForms.lean` runs it. -/
inductive OpenSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) : Type
  | names : NamesOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w
  | taken : TakenOpenSite B pr rest k i ρ st g w → OpenSite B pr rest k i ρ st g w

theorem open_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .open_ (OpenSite B pr)) : B.Keeps pr .open_ := by
  apply site_name_event steady sites
  intro rest n k i ρ st g w ih ent scope h site
  cases site with
  | names site => exact namesOpen_induction ih ent scope h site
  | taken site => exact takenOpen_induction ih ent scope h site

end Ku.Event.Revised
