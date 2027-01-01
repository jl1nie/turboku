import Ku.EventJoin
import Ku.EventRead
import Ku.Runs

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- Values reachable by the deep read. Unlike Cover.Reach, this follows
ordinary lent references and all counted elements, not shared nodes.
It is a semantic memory relation, not a statement about St.whole. -/
inductive DeepFrom (st : St) (roots : List Val) : Val → Prop
  | root : v ∈ roots → DeepFrom st roots v
  | tup : DeepFrom st roots (.tup l) → v ∈ l → DeepFrom st roots v
  | alt : DeepFrom st roots (.alt t l) → v ∈ l → DeepFrom st roots v
  | own : DeepFrom st roots (.own k l) → v ∈ l → DeepFrom st roots v
  | list : DeepFrom st roots (.list l k) → v ∈ l.take k → DeepFrom st roots v
  | lent : DeepFrom st roots (.ref o w wr none b false) →
      st.read {o := o, way := w} = .ok v → DeepFrom st roots v
  | slice : DeepFrom st roots (.ref o w wr (some (i,k)) b false) →
      j < k → st.read {o := o, way := w ++ [.idx (i+j)]} = .ok v →
      DeepFrom st roots v

/-- All values reached by the deep read are present; ordinary reference
targets are readable. G/I still have to provide this from Judge.deep
and the typed memory relation. Shared references are not followed. -/
structure DeepReady (st : St) (roots : List Val) : Prop where
  present : ∀ v, DeepFrom st roots v → v ≠ .none
  lent : ∀ o w wr b, DeepFrom st roots (.ref o w wr none b false) →
    ∃ v, st.read {o := o, way := w} = .ok v
  slice : ∀ o w wr b i k, DeepFrom st roots (.ref o w wr (some (i,k)) b false) →
    ∀ j < k, ∃ v, st.read {o := o, way := w ++ [.idx (i+j)]} = .ok v

local instance : LawfulMonad Base.Got :=
  LawfulMonad.mk' Base.Got (by intro α x; cases x <;> rfl) (by intros; rfl)
    (by intro α β γ x f g; cases x <;> rfl)

theorem mapM_ok_deep {α β : Type} {l : List α} {m : α → Base.Got β}
    {P : α → β → Prop}
    (h : ∀ a ∈ l, ∃ b, m a = .ok b ∧ P a b) :
    ∃ bs, l.mapM m = .ok bs ∧ ∀ b ∈ bs, ∃ a ∈ l, P a b := by
  induction l with
  | nil => exact ⟨[],rfl,by intro y hy; cases hy⟩
  | cons a l ih =>
    obtain ⟨b,hb,hP⟩ := h a (by simp)
    obtain ⟨bs,hbs,hPs⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨b::bs,?_,?_⟩
    · rw [List.mapM_cons,hb,hbs]; rfl
    ·
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a,by simp,hP⟩
      · obtain ⟨a,ha,hP⟩ := hPs y hy
        exact ⟨a,List.mem_cons_of_mem _ ha,hP⟩

theorem whole_safe_of_ready {st : St} {roots : List Val} (h : DeepReady st roots) :
    ∀ (n : Nat) (l : List Val), (∀ v ∈ l, DeepFrom st roots v) →
      Safe (st.whole n l) (fun _ => True) := by
  intro n
  induction n with
  | zero => intro l hl; trivial
  | succ n ih =>
    intro l hl
    cases l with
    | nil => trivial
    | cons v rest =>
      have hv := hl v (by simp)
      have hrest : ∀ v ∈ rest, DeepFrom st roots v := fun v hv => hl v (List.mem_cons_of_mem _ hv)
      cases v with
      | none => exact (h.present _ hv rfl).elim
      | junk | int | code | mark => exact ih rest hrest
      | tup l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .tup hv hm; exact hrest v hm)
      | alt t l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .alt hv hm; exact hrest v hm)
      | own k l =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .own hv hm; exact hrest v hm)
      | list l k =>
        exact ih _ (fun v hm => by rcases List.mem_append.mp hm with hm | hm; exact .list hv hm; exact hrest v hm)
      | ref o w wr ss b node =>
        cases node with
        | true => exact ih rest hrest
        | false =>
          cases ss with
          | none =>
            obtain ⟨v,hv'⟩ := h.lent o w wr b hv
            simp only [St.whole,bind,Base.Got.bind,hv']
            exact ih _ (fun u hu => by rcases List.mem_cons.mp hu with rfl|hu; exact .lent hv hv'; exact hrest u hu)
          | some z =>
            obtain ⟨i,k⟩ := z
            obtain ⟨vs,hvs,hall⟩ := mapM_ok_deep
              (l := List.range k) (m := fun j => st.read {o := o,way := w ++ [.idx (i+j)]})
              (P := fun j v => j < k ∧ st.read {o := o,way := w ++ [.idx (i+j)]} = .ok v)
              (fun j hj => by
                have hj' := List.mem_range.mp hj
                obtain ⟨v,hv'⟩ := h.slice o w wr b i k hv j hj'
                exact ⟨v,hv',hj',hv'⟩)
            simp only [St.whole,bind,Base.Got.bind,hvs]
            refine ih _ fun v hv' => ?_
            rcases List.mem_append.mp hv' with hm | hm
            · obtain ⟨j,_,hj,hr⟩ := hall v hm
              exact .slice hv hj hr
            · exact hrest v hm

theorem whole_ready {st : St} {v : Val} (h : DeepReady st [v]) (n : Nat) :
    Safe (st.whole n [v]) (fun _ => True) :=
  whole_safe_of_ready h n [v] fun _ h => .root h

theorem tri_onward_f {c : Cx} {f : Fact} {next : Loc → J (List Loc)}
    (hn : ∀ a, Tri c (fun w => w.f = f) (next a) fun _ w => w.f = f) :
    ∀ n l, Tri c (fun w => w.f = f) (onward next n l) fun _ w => w.f = f := by
  intro n
  induction n with
  | zero =>
    intro l
    exact tri_bind (Q := fun _ _ => False) tri_err fun _ => tri_pure fun _ h => h.elim
  | succ n ih =>
    intro l
    unfold onward
    refine tri_bind (tri_mapM (Z := fun _ _ => True) fun a _ => (hn a).post fun _ _ h => ⟨h,trivial⟩) fun r => ?_
    refine tri_ite (fun _ => tri_pure fun _ h => h.1) fun _ => (ih _).pre fun _ h => h.1

theorem tri_deep_f {c : Cx} {f : Fact} {l : List Loan} :
    Tri c (fun w => w.f = f) (deep l) fun _ w => w.f = f := by
  unfold deep
  refine by_seq (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
  refine tri_onward_f (fun a => ?_) n _
  cases a
  · exact by_seq (tri_usable.post fun _ _ h => h.1) fun _ => by_vf fun v => tri_pure fun _ h => h.2
  all_goals exact tri_pure fun _ h => h

def deepTail (r : Found) : J Unit := do
  for a in r.at_ do
    if ← ofD fun D => views D r.ty then
      let (l,_) ← inLoc a.loc
      discard <| deep l

def deepLookJ (p : Place) : J Unit := do
  let r ← there p
  deepTail r

theorem tri_deepTail_f {c : Cx} {f : Fact} {r : Found} :
    Tri c (fun w => w.f = f) (deepTail r) fun _ w => w.f = f := by
  unfold deepTail
  refine tri_bind (tri_for (I := fun _ w => w.f = f) fun a _ _ => ?_) fun _ => tri_pure fun _ h => h
  refine by_look ⟨_,fun _ => rfl⟩ fun b => tri_ite (fun _ => ?_) fun _ => tri_pure fun _ h => h
  refine tri_bind (tri_inLoc_f.post fun _ _ h => h.1) fun (lo,_) => ?_
  exact by_seq (tri_bind tri_deep_f fun _ => tri_pure fun _ h => h) fun _ => tri_pure fun _ h => h

theorem deepLook_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .look p true) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do deepLookJ p; cleanJ l) := by
  unfold Ku.Judge.does deepLookJ deepTail cleanJ
  rw [h]
  simp only [bind_assoc]
  rfl

theorem deepLook_read {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) => Cov g ρ (s.sees a v) ((deepLookJ p c) w).2.f := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  have fact : ((deepLookJ p c) w).2.f = w'.f := ht.spec w' rfl ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr hty hi).spec w h.cov ok'
  exact (readP_safe h.typ hfind).map fun (a,s,v) hs => by
    rw [fact]
    exact (hs.trans same_sees).cov hc

/-- G/I: the judge's successful deep walk has a matching memory witness.
The structural witness DeepReady is sufficient for every fuel value;
whole_ready proves the actual recursive machine check. -/
def DeepRule (st : St) (ρ : Env) (p : Place) : Prop :=
    ∀ a s v, readP st ρ p = .ok (a,s,v) → DeepReady s [v]

theorem event_look_deep {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w : W} {t : Ty} {b : Bool} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true) (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CleanRule c rest g ρ (s.sees a v) ((deepLookJ p c) w).2 e.gone)
    (guard : ∀ s, GuardRule ρ s e)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) ((deepLookJ p c) w).2).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [step_ev hf he]
  have eq : evE pr rest n k e ρ st =
    (readP st ρ p).bind fun (a,s,v) => (s.whole n [v]).bind fun _ =>
      doneE rest k e (s.sees a v) ρ := by
    simp only [evE,hw,readP,ite_true]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a,s⟩ := a; cases hs : s.read a <;> simp [bind,Base.Got.bind,hs,pure]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind (deepLook_read h ty ok) fun (a,s,v) he hc =>
    Safe.bind (whole_ready (ready a s v he) n) fun _ _ _ =>
      done_cov hc okClean (clean a s v) guard edge (by intro p hp; rw [hw] at hp; cases hp)

#print axioms tri_onward_f
#print axioms tri_deep_f
#print axioms tri_deepTail_f
#print axioms deepLook_judge
#print axioms deepLook_read
#print axioms event_look_deep

#print axioms mapM_ok_deep
#print axioms whole_safe_of_ready
#print axioms whole_ready
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
theorem deepLook_read_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) => At c g ρ (s.sees a v) ((deepLookJ p c) w).2.f := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  have fact : ((deepLookJ p c) w).2.f = w'.f := ht.spec w' rfl ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr hty hi).spec w h.cov ok'
  exact (readP_safe h.typ hfind).map fun (a,s,v) hs => by
    rw [fact]
    exact ⟨(hs.trans same_sees).cov hc,(hs.trans same_sees).typ h.typ,(hs.trans same_sees).tab h.tab⟩

theorem event_look_deep {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} {b : Bool} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : At c g ρ st w0.f)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((deepLookJ p c) w0).2)
    (ready : DeepRule st ρ p)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      LocalCleanRule c rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone)
    (guard : GuardRule c ρ e (judgeAfter c i w).f)
    (selected : SelectedAtRule c i w ρ e)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [step_ev hf he]
  have eq : evE pr rest n k e ρ st =
    (readP st ρ p).bind fun (a,s,v) => (s.whole n [v]).bind fun _ =>
      doneE rest k e (s.sees a v) ρ := by
    simp only [evE,hw,readP,ite_true]
    cases hp : st.place ρ p with
    | ok a => obtain ⟨a,s⟩ := a; cases hs : s.read a <;> simp [bind,Base.Got.bind,hs,pure]
    | stop => rfl
    | bad z => rfl
  rw [eq]
  exact Safe.bind (deepLook_read_at h ty ok) fun (a,s,v) he hc =>
    Safe.bind (whole_ready (ready a s v he) n) fun _ _ _ =>
      done_cov (w := w) (i := i) hc okClean (clean a s v) (by
        unfold judgeAfter
        rw [gone,deepLook_judge hj]
        rfl) guard selected edge (by intro p hp; rw [hw] at hp; cases hp)
#print axioms deepLook_read_at
#print axioms event_look_deep
end Ku.Event.Revised
