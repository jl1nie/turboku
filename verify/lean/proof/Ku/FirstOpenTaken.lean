import Ku.FirstOpenSites

/-! # Each `open_` that takes parts out of a variable has its site, in an accepted program -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit false

section
variable {S : World} {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {d : List Nat} {y o : Nat}

/-! ## The parts -/

def takenFit (c : Cx) (y : Nat) : List Take → W → Bool
  | [],_ => true
  | (x,q,h)::l,w => decide (Ok c (part (h.part q) true c w).2) && (match h with | .out => openTake c w y q true (handTy c x) | .copy => openTake c w y q false (handTy c x) | .num .. => openNum c w y q (handTy c x)) &&
      takenFit c y l (part (h.part q) true c w).2

theorem below_place {w : W} {r : Place} {u : Ty} (h : below c w y r = some u) : r.root = .var y ∧ r.way ≠ [] ∧ r.way.all fixedStep = true := by
  obtain ⟨root,way⟩ := r
  cases root with
  | glob n => cases h
  | var z =>
  rcases way with _ | ⟨s,_ | ⟨s2,way⟩⟩
  · cases h
  · simp only [below] at h
    split at h
    · rename_i e
      obtain ⟨rfl,_,b⟩ := e
      refine ⟨rfl,by simp,?_⟩
      unfold fieldStep at b; split at b <;> first | (cases b; done) | rfl
    · cases h
  · cases h

theorem taken_places {l : List Take} {w : W} (h : takenFit c y l w = true) (other : ∀ x ∈ l, x.1 ≠ y) : ∀ x ∈ l, TakePlace c ρ y x := by
  induction l generalizing w with
  | nil => intro x hx; cases hx
  | cons z l ih =>
    intro x hx
    obtain ⟨z,q,how⟩ := z
    simp only [takenFit,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have take : ∀ {mv}, openTake c w y q mv (handTy c z) = true → (q.root = .var y ∧ q.way ≠ [] ∧ q.way.all fixedStep = true) ∧ (mv = false → c.D.own (handTy c z) = false) := by
        intro mv h
        simp only [openTake,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨see,own⟩,_⟩,_⟩,_⟩,_⟩ := h
        cases e : below c w y q with
        | none => rw [e] at see; cases see
        | some u => exact ⟨below_place e,fun m => own.resolve_left (by simp [m])⟩
      have h := h.1.2
      cases how with
      | out => obtain ⟨⟨a,b⟩,_⟩ := take h; exact ⟨other _ (List.mem_cons_self ..),a,b,by simp⟩
      | copy => obtain ⟨⟨a,b⟩,e⟩ := take h; exact ⟨other _ (List.mem_cons_self ..),a,b,fun _ => e rfl⟩
      | num lo hi =>
        simp only [openNum,Bool.and_eq_true] at h
        cases e : below c w y q with
        | none => rw [e] at h; cases h.1
        | some u => exact ⟨other _ (List.mem_cons_self ..),(below_place e).1,(below_place e).2,by simp⟩
    · exact ih h.2 (fun x hx => other x (List.mem_cons_of_mem _ hx)) x hx

theorem taken_rules {l : List Take} {w : W} (h : takenFit c y l w = true) (ho : ρ.lookup y = some o) (asked : ∀ a, st.asked = some (⟨.var y,[]⟩,a) → a = {o}) :
    OpenTakenParts S c g k d ρ st ⟨.var y,[]⟩ {o} l w := by
  induction l generalizing w with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨x,q,how⟩ := z
    simp only [takenFit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ok,f⟩,rest⟩ := h
    refine ⟨ok,?_,ih rest⟩
    cases how with
    | out => exact open_take f ho asked
    | copy => exact open_take f ho asked
    | num lo hi =>
      intro ha live ok'
      obtain ⟨u,h1,h2,h3⟩ := open_num f ho asked ok' ha
      exact open_taken_num_rule h3 h1 h2 ha live ok'

theorem there_same {o : Nat} {l : List Take} {vs vs' : List (Option Val)} (h : TakenThere o st l vs) (h' : TakenThere o st l vs') : vs = vs' := by
  induction l generalizing vs vs' with
  | nil => cases vs <;> cases vs' <;> first | rfl | exact h.elim | exact h'.elim
  | cons z l ih =>
    obtain ⟨x,q,how⟩ := z
    cases vs with
    | nil => exact h.elim
    | cons v vs =>
    cases vs' with
    | nil => exact h'.elim
    | cons v' vs' =>
    obtain ⟨h1,h2⟩ := h
    obtain ⟨h1',h2'⟩ := h'
    obtain ⟨u,e1,l1⟩ := h1 {o := o,way := selsOf q.way} rfl rfl
    obtain ⟨u',e2,l2⟩ := h1' {o := o,way := selsOf q.way} rfl rfl
    rw [e1] at e2; cases e2
    rw [ih h2 h2']
    congr 1
    cases how <;> cases v <;> cases v' <;> first | rfl | exact l1.elim | exact l2.elim | (rw [← l1.1,← l2.1])

/-! ## The names get theirs -/

section
variable (c) (m : Fun) (e : Ev) (d : List Nat) (b : List Nat) (y : Nat)

def getConds (x : Nat) (G : Judge.Got) (l : List (Nat × Judge.Got)) (w : W) : List (String × Bool) :=
  let next := (gets x (openGot c x G) c w).2
  [("complaint", decide (Ok c next)), ("bound", l.isEmpty || b.contains x), ("leads", l.all fun z => z.2.v.loans.all (·.loc != .var x))] ++ boundConds c m e d y x .new G.v w next

def getsFit : List (Nat × Judge.Got) → W → Bool
  | [],_ => true
  | (x,G)::l,w => (getConds c m e d b y x G l w).all (·.2) && getsFit l (gets x (openGot c x G) c w).2

def getsWhy : List (Nat × Judge.Got) → W → List String
  | [],_ => []
  | (x,G)::l,w => ((getConds c m e d b y x G l w).filter (!·.2)).map ("get " ++ ·.1) ++ getsWhy l (gets x (openGot c x G) c w).2
end

/-- The values on their way lead to no node and have no mark in them. -/
def TakenBland (c : Cx) (g : Call) (st : St) : List (Nat × Judge.Got) → List (Option Val) → Prop
  | [],[] => True
  | (x,_)::l,o::vs => (∀ v, Comes o v → Bland st v ∧ Fits g.S false g.T v (handTy c x) ∧ ScalarReady (handTy c x) v) ∧ TakenBland c g st l vs
  | _,_ => False

theorem taken_bland {m : Fun} {e : Ev} {b : List Nat} {gs : List (Nat × Judge.Got)} {vs : List (Option Val)} {w : W} (typ : TypCore c g ρ st) (near : NearOk c g ρ)
    (said : TakenSaid c g ρ st gs vs) (fit : getsFit c m e d b y gs w = true) : TakenBland c g st gs vs := by
  induction gs generalizing vs w with
  | nil => cases vs <;> first | trivial | exact said.elim
  | cons z gs ih =>
    obtain ⟨x,G⟩ := z
    cases vs with
    | nil => exact said.elim
    | cons v vs =>
    simp only [getsFit,Bool.and_eq_true] at fit
    refine ⟨fun v hv => ?_,ih said.2 fit.2⟩
    obtain ⟨h1,h2,h3,h4⟩ := said.1 v hv
    have f := fit.1
    simp only [getConds,boundConds,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at f
    obtain ⟨_,_,_,_,mark,loans,_⟩ := f
    exact ⟨bland_of typ near h2 h1 h4 mark loans,h2,h3⟩

theorem write_calm {s s' : St} {a : Base.At} {v : Val} (h : s.write a v = .ok s') : ∀ r, OfNode s' r → OfNode s r := by
  rintro r ⟨b,hb,ha⟩
  obtain ⟨len,keep⟩ := write_objs h
  have hi : r.o < s.objs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
  have h0 : s.objs[r.o]? = some s.objs[r.o] := List.getElem?_eq_getElem hi
  obtain ⟨b',h1,h2,_⟩ := keep _ _ h0
  rw [hb] at h1; cases h1
  exact ⟨_,h0,h2 ▸ ha⟩

theorem same_calm {s s' : St} (h : Same s s') : ∀ r, OfNode s' r → OfNode s r := by rintro r ⟨b,hb,ha⟩; exact ⟨b,h.objs ▸ hb,ha⟩

theorem spend_calm {s s' : St} {a : Base.At} (h : s.spend a = .ok s') : ∀ r, OfNode s' r → OfNode s r := by
  unfold St.spend at h
  obtain ⟨v,_,h⟩ := Got.bind_ok h
  exact fun r hr => same_calm (same_foldl (fun _ _ => same_loses) _) r (write_calm h r hr)

theorem set_calm {s s' : St} {ρ ρ' : Env} {x : Nat} {v : Val} (h : Base.set s ρ x v = .ok (s',ρ')) : ∀ r, OfNode s' r → OfNode s r := by
  cases ho : ρ.lookup x with
  | some o =>
    simp only [Base.set,ho,bind] at h
    obtain ⟨_,_,h⟩ := Got.bind_ok h
    obtain ⟨_,hw,h⟩ := Got.bind_ok h
    cases h
    exact fun r hr => same_calm same_loses r (write_calm hw r hr)
  | none =>
    simp only [Base.set,ho] at h; cases h
    rintro r ⟨b,hb,ha⟩
    dsimp only at hb
    rw [List.getElem?_append] at hb
    split at hb
    · exact ⟨b,hb,ha⟩
    · rename_i h
      cases e : r.o - s.objs.length with
      | zero => rw [e] at hb; simp at hb; subst hb; cases ha
      | succ m => rw [e] at hb; simp at hb

theorem gets_rules {m : Fun} {e : Ev} {b : List Nat} {gs : List (Nat × Judge.Got)} {vs : List (Option Val)} {w : W} {s0 : St} (world : ∀ x, g.S.ty k x = handTy c x) (near : NearOk c g ρ)
    (names : ∀ x ∈ b, ∃ o, ρ.lookup x = some o) (calm : ∀ r, OfNode st r → OfNode s0 r) (vals : TakenBland c g s0 gs vs) (fit : getsFit c m e d b y gs w = true) :
    TakenGetsRules S c g k d m e ρ gs vs w st := by
  induction gs generalizing vs w st with
  | nil => trivial
  | cons z gs ih =>
    obtain ⟨x,G⟩ := z
    cases vs with
    | nil => exact vals.elim
    | cons v vs =>
    simp only [getsFit,Bool.and_eq_true] at fit
    obtain ⟨f,rest⟩ := fit
    simp only [getConds,List.all_append,Bool.and_eq_true] at f
    obtain ⟨f1,f2⟩ := f
    have f2' := f2
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,boundConds,Bool.or_eq_true,List.isEmpty_iff,List.contains_iff_mem] at f1 f2'
    obtain ⟨ok,bound_,leads⟩ := f1
    obtain ⟨_,⟨⟨slot,site⟩,arena⟩,_⟩ := f2'
    refine ⟨⟨slot,world x,ok,site,arena⟩,fun v hv ha live => ?_,?_,fun v s hv hs => ih (fun r hr => calm r (set_calm hs r hr)) vals.2 rest⟩
    · obtain ⟨b,fits,ready⟩ := vals.1 v hv
      exact bound_after (q := .new) ha live near ⟨fun r hr hn => b.1 r hr (calm r hn),b.2⟩ ready fits (fun _ _ _ e => by cases e) f2
    · rcases bound_ with h | h
      · exact .inl h
      · refine .inr ⟨names x h,fun z hz l hl e => ?_⟩
        have := List.all_eq_true.mp (List.all_eq_true.mp leads z hz) l hl
        rw [e] at this; simp at this
end

/-! ## The site -/

section
variable (p : Loaded) (C : Cert) (k i y : Nat) (l : List Take) (apart : Bool)

def takenLeft : W := openTakenLeftW (cx p C k) y l apart (start C k i)

def takenConds : List (String × Bool) :=
  let c := cx p C k
  let w := start C k i
  let gs := openTakenGots c y l w
  openStart p C k i y ++ leftConds p C k y (openTakenPartW c y l w) (takenLeft p C k i y l apart) ++
  [("taken order", decide ((openMid p C k i y (takes l) apart).f = (openTakenW c y l apart w).f)), ("goes", (l.any fun x => x.2.2.isOut) || openGives p C k i y apart),
   ("itself", l.all (·.1 != y)), ("ways", decide (l.Pairwise fun a b => a.2.2 = .out → partWays (selsOf a.2.1.way) (selsOf b.2.1.way) = true)),
   ("taken complaint", decide (Ok c (takenLeft p C k i y l apart))), ("off", gs.all fun z => z.2.v.loans.all (·.loc != .var y)),
   ("taken part", takenFit c y l (openHead p C k i y).2), ("gets", getsFit c (mfun p C k) (mev p C k i) (dead C k i) (bound C k i) y gs (takenLeft p C k i y l apart)),
   ("clean", decide (Ok c ((cleanJ (mev p C k i).gone c) (openMid p C k i y (takes l) apart)).2))]

def openTakenFit : Bool := (takenConds p C k i y l apart).all (·.2)
end

section
variable {p : Loaded} {C : Cert} {G : Calls} {rest : Rest} {k i : Nat} {ρ : Env} {st : St} {g : Call} {y : Nat}

theorem open_taken_site (a : accepts p C = true) (clean : CleanOk p C G)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ) (h : Here p C G rest k i ρ st g) (way : wayOk p C k i = true)
    {l : List Take} {apart : Bool} (hw : (mev p C k i).what = .open_ ⟨.var y,[]⟩ (takes l) apart) (fit : openTakenFit p C k i y l apart = true) :
    Nonempty (TakenOpenSite (B p C G) (pr p C) rest k i ρ st g (at_ C k i)) := by
  simp only [openTakenFit,takenConds,List.all_append,Bool.and_eq_true] at fit
  obtain ⟨⟨f1,f3⟩,f2⟩ := fit
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at f2
  obtain ⟨order,goes,other,ways,okL,off,parts,gets_,okC⟩ := f2
  obtain ⟨o,b⟩ := began h f1
  have f4 := f3
  simp only [leftConds,List.all_cons,Bool.and_eq_true,beq_iff_eq] at f4
  obtain ⟨solo,_,full,_⟩ := f4
  have places := taken_places (ρ := ρ) parts fun x hx => by simpa using List.all_eq_true.mp other x hx
  have rules : OpenTakenParts (S p) (cx p C k) g k (dead C k i) ρ st ⟨.var y,[]⟩ {o} l (openHead p C k i y).2 := taken_rules parts b.at_ b.asked
  have ready : OpenTakenReady (S p) (pr p C) (cx p C k) g k (dead C k i) (mfun p C k) (mev p C k i) ρ st y l apart (start C k i) := by
    refine ⟨order,?_,(solo_is a h.r).trans solo,places,ways,full,okL,fun z hz q hq e => ?_,fun a' s hf => ?_,fun a' s hf ha => ?_,fun a' s vs t hf ht hs => ?_⟩
    · rw [openHead_eq]; exact goes
    · have := List.all_eq_true.mp (List.all_eq_true.mp off z hz) q hq
      rw [e] at this; simp at this
    · obtain ⟨rfl,rfl⟩ := b.find a' s hf
      rw [openHead_eq]; exact rules
    · obtain ⟨rfl,rfl⟩ := b.find a' s hf
      exact give_up f3 ha h.lives
    · obtain ⟨rfl,rfl⟩ := b.find a' s hf
      have start_ := open_start_core_live (pr := pr p C) (w := start C k i) h.core h.lives b.ready b.type.choose_spec.1 b.there b.type.choose_spec.2
      have head : AtCore (cx p C k) g ρ s (openHead p C k i y).2.f := by
        cases e : s.find ρ (knownE s ⟨.var y,[]⟩) ⟨.var y,[]⟩ with
        | ok q => rw [hf] at e; cases e; rw [hf] at start_; exact start_.1
        | _ => rw [hf] at e; cases e
      obtain ⟨vs',h1,h2,h3⟩ := taken_parts_core (a := {o}) head h.lives rfl places rules
      have e := there_same ht h3
      subst e
      have near' := near k g ρ h.ent
      have said : TakenSaid (cx p C k) g ρ s (openTakenGots (cx p C k) y l (start C k i)) vs := by
        unfold openTakenGots; rw [openHead_eq]
        exact h2.named fun _ => openName_v
      exact gets_rules (world := fun x => by rw [h.lives.world]; rfl) near' h.bound (spend_calm hs) (taken_bland h.core.typ near' said gets_) gets_
  obtain ⟨t,type,start_⟩ := b.type
  exact ⟨{
    toSiteBind := ⟨siteStep a h.r,fun _ ht y hy => dead_edges' (G := G) a h.r (by simp [hw,noBegin]) _ ht y hy, way_guard way,way_selected way⟩
    y, takes_ := l, apart, t, b := false, hw, hj := hw, type, okThere := b.there, start := start_
    ready := ready
    okClean := okC
    clean := fun g' s ρ' gr env => clean rest h.ih h.also k i ρ' s g' _ h.r (env_entry a env_ h.r env (G.grow gr h.ent)) }⟩

theorem takes_of {names : List (Nat × Part)} {l : List Take} (h : takesOf names = some l) : takes l = names := by
  induction names generalizing l with
  | nil => cases h; rfl
  | cons z names ih =>
    obtain ⟨x,q⟩ := z
    unfold takesOf at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e
      obtain ⟨l',h1,rfl⟩ := Option.map_eq_some_iff.mp h
      show _ :: takes l' = _
      rw [ih h1]; rename Bool => mv; cases mv <;> rfl
    · rename_i e; cases e
      obtain ⟨l',h1,rfl⟩ := Option.map_eq_some_iff.mp h
      show _ :: takes l' = _
      rw [ih h1]; rfl
    · cases h

/-- Names for what is in a variable. What is at another place is not among them yet. -/
def anyOpenFit (p : Loaded) (C : Cert) (k i : Nat) (q : Place) (names : List (Nat × Part)) (apart : Bool) : Bool := match q with
  | ⟨.var y,[]⟩ => if names.any (fun x => tookPart x.2) then (match takesOf names with | some l => openTakenFit p C k i y l apart | none => false) else openFit p C k i y names apart
  | _ => false

theorem open_sites (a : accepts p C = true) (clean : CleanOk p C G)
    (env_ : ∀ {k f g ρ ρ'}, (pr p C).funs[k]? = some f → (∀ x, x ∉ f.mine → ρ'.lookup x = ρ.lookup x) → G.entry k g ρ → G.entry k g ρ')
    (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q names apart, (mev p C k i).what = .open_ q names apart → anyOpenFit p C k i q names apart = true) :
    EventSites (B p C G) (pr p C) .open_ (OpenSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,names,apart,hw⟩ : ∃ q names apart, (mev p C k i).what = .open_ q names apart := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,_,rfl⟩
  have f := fit k i h.r q names apart hw
  have w' := way k i h.r (by simp [hw])
  unfold anyOpenFit at f
  split at f
  · split at f
    · split at f
      · rename_i l e
        obtain ⟨site⟩ := open_taken_site a clean env_ near h w' (by rw [hw,takes_of e]) f
        exact ⟨_,⟨.taken site⟩⟩
      · cases f
    · obtain ⟨site⟩ := open_names_site a clean env_ near h w' hw f
      exact ⟨_,⟨.names site⟩⟩
  · cases f

end
end Ku.First
