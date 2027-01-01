import Ku.FirstOpenNames

/-! # Each `open_` of a variable of which no part is taken out has its site, in an accepted program -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable (p : Loaded) (C : Cert) (k i y : Nat) (names : List (Nat × Part)) (apart : Bool)

def openHead : (Found × Option Nat × List Nat × Option (Place × List Nat × List Loc)) × W := openHeadJ ⟨.var y,[]⟩ (cx p C k) (start C k i)
def openMid : W := (openMidJ ⟨.var y,[]⟩ names apart (cx p C k) (start C k i)).2
def openSerial : W := (openSerialJ ⟨.var y,[]⟩ names apart (cx p C k) (start C k i)).2
def openNamed' : W := openNamesW (cx p C k) (openHead p C k i y).1.1 (openHolds (cx p C k) (names.map (·.1))) (openHead p C k i y).1.2.2.1 names (openHead p C k i y).2

/-- An enum was asked for its variant, and then where it is is known from there: that this is so is known too. -/
def askFit : Bool := match Shape.place (S p) k ⟨.var y,[]⟩ with
  | some (.enum ..,false,_) => match (fact C k i).asked with | some (q,_,[.var z]) => q == ⟨.var y,[]⟩ && z == y | _ => false
  | _ => true

def openStart : List (String × Bool) :=
  let c := cx p C k
  [("place", fits p C k i ⟨.var y,[]⟩ && match tyOf c ⟨.var y,[]⟩ with | some (_,false) => true | _ => false), ("asked", askFit p C k i y),
   ("full", ((fact C k i).vs.getD y {}).has == .full), ("there", decide (Ok c (Ku.Judge.there ⟨.var y,[]⟩ false c (start C k i)).2))]

def openGives : Bool := apart && (cx p C k).D.own (openHead p C k i y).1.1.ty

/-- What is given up. -/
def leftConds (w w' : W) : List (String × Bool) :=
  let c := cx p C k
  [("solo", (mfun p C k).solo.contains y), ("mine", c.f.mine.getD y true), ("left full", (w.f.vs.getD y {}).has == .full), ("left arena", !arenaTy c.D (handTy c y)),
   ("left marks", marksFit (some y) w.f w'.f), ("left numbers", without y w.f.nums w'.f.nums)]

def openConds : List (String × Bool) :=
  let c := cx p C k
  let H := openHead p C k i y
  openStart p C k i y ++
  [("out", !names.any fun x => tookPart x.2), ("order", decide ((openMid p C k i y names apart).f = (openSerial p C k i y names apart).f)), ("complaint", decide (Ok c (openSerial p C k i y names apart))),
   ("names", namesFit (S p) c k (mfun p C k) (mev p C k i) (dead C k i) y H.1.1 (openHolds c (names.map (·.1))) H.1.2.2.1 names H.2),
   ("clean", decide (Ok c ((cleanJ (mev p C k i).gone c) (openMid p C k i y names apart)).2))] ++
  (if openGives p C k i y apart then ("which", decide (H.1.2.1 = some y)) :: leftConds p C k y (openNamed' p C k i y names) (openSerial p C k i y names apart)
   else if apart then [("stays", !(mfun p C k).solo.contains y)] else [])

def openFit : Bool := (openConds p C k i y names apart).all (·.2)
end

section
variable {p : Loaded} {C : Cert} {G : Calls} {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call} {y : Nat}

/-- Where the variable is, and how it was asked for. -/
structure Began (p : Loaded) (C : Cert) (k i : Nat) (ρ : Env) (st : St) (g : Call) (y o : Nat) : Prop where
  at_ : ρ.lookup y = some o
  asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}
  find : ∀ a s, st.find ρ (knownE st ⟨.var y,[]⟩) ⟨.var y,[]⟩ = .ok (a,s) → a = {o} ∧ s = st
  there : Ok (cx p C k) (Ku.Judge.there ⟨.var y,[]⟩ false (cx p C k) (start C k i)).2
  ready : FindReady (cx p C k) g ρ st (start C k i).f ⟨.var y,[]⟩
  type : ∃ t, ReadType (cx p C k) g ρ ⟨.var y,[]⟩ t false ∧ OpenStartReady (pr p C) g k ρ st ⟨.var y,[]⟩ (Ku.Judge.there ⟨.var y,[]⟩ false (cx p C k) (start C k i)).1 t false

theorem began (h : Here p C G rest k i ρ st g) (f : (openStart p C k i y).all (·.2) = true) : ∃ o, Began p C k i ρ st g y o := by
  simp only [openStart,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at f
  obtain ⟨⟨f1,ty'⟩,ask,full,ok⟩ := f
  obtain ⟨ready,t,d,e,ty⟩ := h.place f1
  rw [e] at ty'
  cases d with
  | true => cases ty'
  | false =>
  obtain ⟨o,b,ho,_,_⟩ := h.core.cov.there y full
  have place : st.place ρ ⟨.var y,[]⟩ = .ok ({o},st) := by simp [St.place,Env.obj,ho,St.at_,bind,Got.bind]
  have askedIs : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o} ∧ ∃ tags, (start C k i).f.asked = some (⟨.var y,[]⟩,tags,[rootLoc (.var y)]) := by
    intro a ha
    obtain ⟨⟨i0,ts,m,hs⟩,hr⟩ := h.lives.asked_shape _ a ha
    rw [h.lives.world] at hs
    have hs : Shape.place (S p) k ⟨.var y,[]⟩ = some (.enum i0 ts,false,m) := hs
    unfold askFit at ask
    rw [hs] at ask
    dsimp only at ask
    split at ask
    · rename_i q tags z hq
      simp only [Bool.and_eq_true,beq_iff_eq] at ask
      obtain ⟨rfl,rfl⟩ := ask
      have obj := cached_root_object_core (w := start C k i) h.core hq ha
      dsimp only at obj
      rw [ho] at obj; cases obj
      obtain ⟨r1,r2,r3⟩ := hr rfl
      refine ⟨?_,tags,hq⟩
      obtain ⟨_,_,_,_⟩ := a
      cases r1; cases r2; cases r3; rfl
    · cases ask
  refine ⟨o,ho,fun a ha => (askedIs a ha).1,fun a s hf => ?_,ok,ready,t,ty,?_⟩
  · unfold knownE at hf
    split at hf
    · rename_i q a' hq
      split at hf
      · rename_i e; subst e
        have := (askedIs a' hq).1; subst this
        simp [St.find,St.at_] at hf; exact ⟨hf.1.symm,hf.2.symm⟩
      · have hf : st.place ρ ⟨.var y,[]⟩ = _ := hf
        rw [place] at hf; cases hf; exact ⟨rfl,rfl⟩
    · have hf : st.place ρ ⟨.var y,[]⟩ = _ := hf
      rw [place] at hf; cases hf; exact ⟨rfl,rfl⟩
  · cases hk : knownE st ⟨.var y,[]⟩ with
    | none => exact open_start_ready_uncached_core (w := start C k i) h.core ready ty ok hk
    | some z =>
      unfold knownE at hk
      split at hk
      · rename_i q a hq
        split at hk
        · rename_i e; subst e
          obtain ⟨rfl,tags,ht⟩ := askedIs a hq
          exact open_start_ready_cached_root_core (w := start C k i) h.core ty ok ht hq ⟨rfl,rfl,rfl⟩
        · cases hk
      · cases hk

/-- What is given up after the event has looked at it. -/
theorem give_up {w w' : W} {g' : Call} {ρ' : Env} {s : St} {d : List Nat} (f : (leftConds p C k y w w').all (·.2) = true) (ha : AtCore (cx p C k) g' ρ' s w.f) (live : Live (S p) g' k ρ' s d) :
    GiveUpRule g' ρ' s w'.f y := by
  simp only [leftConds,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at f
  obtain ⟨_,mine,_,arena,marks,nums⟩ := f
  have noA : ∀ o, ρ'.lookup y = some o → NoArenaAt s o := fun o ho => live.no_arena ho (by rw [ha.typ.D,(ha.typ.vars y o ho).1]; exact arena)
  refine ⟨fun o ho => lone_of ha.typ live ((ha.typ.mine y).trans mine) ho,noA,fun o s' ho hw => ?_⟩
  exact set_aside (val_write bland_none (live.local_bound ho) (noA o ho) live.injective Same.rfl_ ho hw) ha.cov marks (.inl ⟨⟨by simp,by simp⟩,nums⟩)

/-- Every name of the event is one of the function. -/
theorem names_near (a : accepts p C = true) (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) {q : Place} {names : List (Nat × Part)} {apart : Bool} (hw : (mev p C k i).what = .open_ q names apart) :
    ∀ ρ', (∀ z, z ∉ names.map (·.1) → ρ'.lookup z = ρ.lookup z) → ∀ g', Grown g g' → NearOk (cx p C k) g' ρ' := fun ρ' same g' gr =>
  near k g' ρ' (env_ (pr_fn (fun_ok a h.r.fun_).1) (fun x hx => same x fun hb => hx (binds_mine (ev_at h.r.lt) (by rw [hw]; exact hb))) (G.grow gr h.ent))

theorem names_itself {c : Cx} {S : World} {m : Fun} {e : Ev} {d : List Nat} {r : Found} {holds marks : List Nat} {l : List (Nat × Part)} {w : W}
    (h : namesFit S c k m e d y r holds marks l w = true) : ∀ x ∈ l, y ≠ x.1 := by
  induction l generalizing w with
  | nil => intro x hx; cases hx
  | cons z l ih =>
    intro x hx
    obtain ⟨z,q⟩ := z
    simp only [namesFit,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := h.1
      simp only [nameConds,boundConds,List.all_append,List.all_cons,Bool.and_eq_true,bne_iff_ne,ne_eq] at h
      exact fun e => h.2.1 e.symm
    · exact ih h.2 x hx

theorem solo_is (a : accepts p C = true) (r : Reached p C k i) : (pr p C).solo k y = (mfun p C k).solo.contains y := by
  simp only [Prog.solo,pr_fn (fun_ok a r.fun_).1]; rfl

theorem openHead_eq : openHeadJ ⟨.var y,[]⟩ (cx p C k) (start C k i) = openHead p C k i y := rfl

theorem world_ty (x : Nat) : (S p).ty k x = handTy (cx p C k) x := rfl

theorem open_names_ready {o : Nat} {names : List (Nat × Part)} {apart : Bool} (h : Here p C G rest k i ρ st g) (b : Began p C k i ρ st g y o)
    (near : ∀ ρ', (∀ z, z ∉ names.map (·.1) → ρ'.lookup z = ρ.lookup z) → ∀ g', Grown g g' → NearOk (cx p C k) g' ρ')
    (solo : (pr p C).solo k y = (mfun p C k).solo.contains y)
    (out : (names.any fun x => tookPart x.2) = false) (order : (openMid p C k i y names apart).f = (openSerial p C k i y names apart).f) (okS : Ok (cx p C k) (openSerial p C k i y names apart))
    (named : namesFit (S p) (cx p C k) k (mfun p C k) (mev p C k i) (dead C k i) y (openHead p C k i y).1.1 (openHolds (cx p C k) (names.map (·.1))) (openHead p C k i y).1.2.2.1 names (openHead p C k i y).2 = true)
    (f3 : (if openGives p C k i y apart then ("which", decide ((openHead p C k i y).1.2.1 = some y)) :: leftConds p C k y (openNamed' p C k i y names) (openSerial p C k i y names apart)
      else if apart then [("stays", !(mfun p C k).solo.contains y)] else []).all (·.2) = true) :
    OpenNamesReady (S p) (pr p C) (cx p C k) g k (dead C k i) (mfun p C k) (mev p C k i) ρ st ⟨.var y,[]⟩ names apart (start C k i) := by
  have itself := names_itself named
  refine ⟨out,order,okS,fun a s hf => ?_,fun gives => ?_,fun ap own => ?_⟩
  · obtain ⟨rfl,rfl⟩ := b.find a s hf
    have R := names_rules (w := (openHead p C k i y).2) (L := names.map (·.1)) world_ty near (fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩) (fun _ _ => rfl) named b.at_ b.asked
    exact R
  · rw [openHead_eq] at gives ⊢
    have gives : openGives p C k i y apart = true := gives
    rw [gives] at f3
    simp only [ite_true,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at f3
    obtain ⟨which,f3⟩ := f3
    have f4 := f3
    simp only [leftConds,List.all_cons,Bool.and_eq_true,beq_iff_eq] at f4
    obtain ⟨f5,_,f6,_⟩ := f4
    have give := fun (g' : Call) (ρ' : Env) (s' : St) ha live => give_up (g' := g') (ρ' := ρ') (s := s') (d := dead C k i) f3 ha live
    unfold openNamed' at f6 give
    unfold openSerial at give
    exact ⟨y,rfl,solo.trans f5,which,itself,f6,fun a s g' s' ρ' _ _ _ ha live => give g' ρ' s' ha live⟩
  · rw [openHead_eq] at own
    have gives : openGives p C k i y apart = false := by simp only [openGives,Bool.and_eq_false_iff]; exact .inr own
    rw [gives,ap] at f3
    simp only [Bool.false_eq_true,ite_false,ite_true,List.all_cons,List.all_nil,Bool.and_true,Bool.not_eq_true'] at f3
    refine ⟨fun z e => by cases e; exact solo.trans f3,fun a s hf => ?_⟩
    obtain ⟨rfl,rfl⟩ := b.find a s hf
    exact ⟨rfl,fun x hx e => itself x hx (h.lives.injective y x.1 o b.at_ e)⟩

theorem open_names_site (a : accepts p C = true) (clean : CleanOk p C G)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true)
    {names : List (Nat × Part)} {apart : Bool} (hw : (mev p C k i).what = .open_ ⟨.var y,[]⟩ names apart) (fit : openFit p C k i y names apart = true) :
    Nonempty (NamesOpenSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  simp only [openFit,openConds,List.all_append,Bool.and_eq_true] at fit
  obtain ⟨⟨f1,f2⟩,f3⟩ := fit
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f2
  obtain ⟨out,order,okS,named,okC⟩ := f2
  obtain ⟨o,b⟩ := began h f1
  have ready := open_names_ready h b (names_near a env_ near h hw) (solo_is a h.r) out order okS named f3
  obtain ⟨t,type,start_⟩ := b.type
  exact ⟨{
    toSiteBind := ⟨siteStep a h.r,fun _ ht y hy => dead_edges' (G := G) a h.r (by simp [hw,noBegin]) _ ht y hy, way_guard way,way_selected way⟩
    p := ⟨.var y,[]⟩, names, apart, t, b := false, hw, hj := hw, hP := b.ready, type, okThere := b.there, start := start_
    ready := ready
    okClean := okC
    clean := fun g' s ρ' gr env => clean rest h.ih h.also k i ρ' s g' _ h.r (env_entry a env_ h.r env (G.grow gr h.ent)) }⟩

end
end Ku.First
