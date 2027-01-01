import Ku.EventCarry
import Ku.EventRead
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def tagJ (p : Place) : J Unit := do
  let c ← read
  let r ← there p
  let n := match r.ty with | .enum i a => (c.D.variants i a).length | _ => 0
  modify fun w => { w with many := n, f := { w.f with asked := some (p, [], un r.via (r.at_.map (·.loc))) } }

theorem tag_judge {node : Ku.Mean.Node} {p : Place}
    (h : node.what = .tag p) (l : List (Nat × Bool)) :
    Ku.Judge.does node (some l) = (do tagJ p; cleanJ l) := by
  unfold Ku.Judge.does tagJ cleanJ
  rw [h]
  funext c w
  rfl

theorem tag_machine {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) :
    step pr rest n (.ev k i ρ) st =
      (readP st ρ p).bind fun (a, s, _) => doneE rest k e { s with asked := some (p, a) } ρ := by
  rw [step_ev hf he]
  simp only [evE, hw, readP]
  cases hp : st.place ρ p with
  | ok a => obtain ⟨a, s⟩ := a; cases hs : s.read a <;> simp [bind, Base.Got.bind, hs, pure]
  | stop => rfl
  | bad z => rfl

/-- E certifies the actual read before recording the discriminant address. -/
theorem tag_read {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} {b : Bool} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p t b) (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (_, s, _) => Cov g ρ s ((there p false c) w).2.f := by
  obtain ⟨hr, hp, hi⟩ := ty
  obtain ⟨hc, hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  exact (readP_safe h.typ hfind).map fun (_, s, _) hs => hs.cov hc

/-- The existing find proof retains only the facts; retain the touch
witness as well, so constructing Asked need not assume it. -/
theorem tag_find_seen {c : Cx} {p : Place} {f : Fact} :
    Tri c (fun w => w.f = f) (find p false) fun r w =>
      w.f = f ∧ ∀ a ∈ r.at_, Seen c a.loc := by
  unfold find
  exact by_seq begun_f fun _ => by_read
    (by_seq steps_f fun r => tri_bind forM_touch fun _ => tri_pure fun _ h => h)

theorem tag_there_seen {c : Cx} {p : Place} {w : W}
    (ok : Ok c ((there p false c) w).2) :
    ∀ a ∈ ((there p false c) w).1.at_, Seen c a.loc := by
  have h : Tri c (fun w' => w'.f = w.f) (there p false) fun r _ =>
      ∀ a ∈ r.at_, Seen c a.loc := by
    unfold there
    refine tri_bind tag_find_seen fun r => ?_
    have htail : Tri c (fun _ => True)
        (r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) fun _ _ => True :=
      reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r.at_.forM fun a => do usableAt a.loc; act a .read r.by_) >>= fun _ => pure r)
        (fun _ _ => True) := by_seq htail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := ∀ a ∈ r.at_, Seen c a.loc) tail0
      (fun h => by_seq htail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial, h.2⟩
  exact h.spec w rfl ok

/-- Changing the recorded question changes only the Asked field of Cov. -/
theorem tag_record {g : Call} {ρ : Env} {st : St} {f : Fact}
    {p : Place} {a : Base.At} {v : List Loc}
    (hc : Cov g ρ st f)
    (h : ∃ l : Loan, l.loc ∈ v ∧ g.hot l.loc ∧ Way g ρ l false a.o a.way) :
    Cov g ρ {st with asked := some (p,a)} {f with asked := some (p,[],v)} := by
  let s := { st with asked := some (p,a) }
  have hi : ∀ l o, Is g ρ s l o ↔ Is g ρ st l o := by intro l o; cases l <;> rfl
  have hl : ∀ l v, Lies g ρ s l v ↔ Lies g ρ st l v := by intro l v; cases l <;> rfl
  have hr : ∀ r, There s r ↔ There st r := by
    intro r
    exact ⟨fun x k hk => x k (Same.reach (show s.objs = st.objs from rfl) hk),
      fun x k hk => x k (Same.reach (show st.objs = s.objs from rfl) hk)⟩
  have hv : ∀ v a, Val' g ρ st v a → Val' g ρ s v a := by
    intro v a h
    exact ⟨h.empty, h.full, h.loans, by simp only [hi]; exact h.codes,
      by simp only [hr]; exact h.good⟩
  have hm : ∀ m a t, Mark' g ρ st m a t → Mark' g ρ s m a t := by
    intro m a t h
    exact ⟨by simp only [hi]; exact h.arena, by simp only [hl]; exact h.young,
      by simp only [hl]; exact h.sure⟩
  change Cov g ρ s {f with asked := some (p,[],v)}
  refine ⟨hc.size, hc.there, fun x o b hx hb hli => hv _ _ (hc.vars x o b hx hb hli),
    by simp only [hl, hr]; exact hc.outs, ?_,
    by simp only [hl]; exact hc.made, by simp only [hl, hi]; exact hc.classes,
    hc.flags, by simp only [hl, hr]; exact hc.stale, hc.nums,
    by simp only [hi]; exact hc.last, ⟨a, rfl, h, by simp⟩⟩
  intro l n v k a t e hl' hk
  obtain ⟨m, h1, h2, h3⟩ := hc.marks l n v k a t e ((hl _ _).mp hl') hk
  exact ⟨m, h1, h2, hm _ _ _ h3⟩

/-- A properly typed enum read is nonempty and has a real discriminant. -/
theorem tag_enum {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {i : Nat} {ts : List Ty}
    (h : FoundZ g ρ st a r (.enum i ts) false) :
    ∃ v l, st.read a = .ok (.alt v l) ∧
      ∃ q ∈ r.at_, Way g ρ q false a.o a.way := by
  rcases h with h | ⟨h, _⟩
  · obtain ⟨v, hv, hn, hh⟩ := h.here
    cases hs : a.s with
    | some z => simp [hs] at hh
    | none =>
      simp only [hs] at hh
      obtain ⟨_, fit⟩ := hh
      cases fit with
      | alt e e' hfit => exact ⟨_, _, hv, h.loan⟩
      | none h => cases h
      | int h => simp [Ty.int] at h
      | junk h => simp [Ty.int] at h
      | code h => simp at h
  · cases h

theorem tag_fact (c : Cx) (w : W) (p : Place) :
    ((tagJ p c) w).2.f =
      let (r, w') := (there p false c) w
      { w'.f with asked := some (p, [], un r.via (r.at_.map (·.loc))) } := by rfl

/-- Real tag prefix: the typed enum read is safe and the observed address
and the judge's recorded question satisfy Cov, with Seen from the judge. -/
theorem tag_prefix {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {i : Nat} {ts : List Ty} (h : Before c g ρ st w)
    (ty : ReadType c g ρ p (.enum i ts) false)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      Cov g ρ {s with asked := some (p,a)} ((tagJ p c) w).2.f ∧
        ∃ t l, v = .alt t l ∧ s.read a = .ok (.alt t l) := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  have hseen := tag_there_seen ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop, bind, Base.Got.bind, Safe]
  · obtain ⟨t,l,hr, q,hq,hw⟩ := tag_enum hfound
    simp only [he, bind, Base.Got.bind, hr]
    refine ⟨?_, t, l, rfl, hr⟩
    rw [tag_fact]
    exact tag_record (hs.cov hc) ⟨q, mem_un.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)),
      h.typ.hot _ (hseen _ hq), hw⟩

/-- H/I/G: a cleanup between reading a discriminant and selecting its
edge must not invalidate that discriminant or its cached address. This
is a property of .vars, not a postcondition of the event. -/
def TagCleanRule (rest : Rest) (ρ : Env) (st : St)
    (gone : List (Nat × Bool)) (p : Place) (a : Base.At) : Prop :=
  ∀ (v : Nat) (l : List Val) (u : Val) (s : St),
    st.asked = some (p,a) → st.read a = .ok (.alt v l) →
    rest (.vars gone ρ) st = .ok (u,s) →
    s.asked = some (p,a) ∧ s.read a = .ok (.alt v l)

theorem tag_select {rest : Rest} {k : Nat} {e : Ev} {g : Call}
    {ρ : Env} {st : St} {f : Fact} {Q : Val × St → Prop}
    {p : Place} {a : Base.At} {ls : List (List Nat)} {t : Nat} {l : List Val}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l))
    (hc : Cov g ρ st f) (edge : EdgeRule rest k e g ρ f Q) :
    Safe (onE rest k e st ρ) Q := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  exact go_cov hc edge

theorem event_tag {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w : W} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {Q : Val × St → Prop}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (h : Before c g ρ st w) (ty : ReadType c g ρ p (.enum j ts) false)
    (ok : Ok c ((there p false c) w).2)
    (okClean : Ok c ((cleanJ e.gone c) ((tagJ p c) w).2).2)
    (clean : ∀ (a : Base.At) (s : St), CleanRule c rest g ρ {s with asked := some (p,a)} ((tagJ p c) w).2 e.gone)
    (keep : ∀ (a : Base.At) (s : St), TagCleanRule rest ρ {s with asked := some (p,a)} e.gone p a)
    (edge : ∀ g', EdgeRule rest k e g' ρ ((cleanJ e.gone c) ((tagJ p c) w).2).2.f Q) :
    Safe (step pr rest n (.ev k i ρ) st) Q := by
  rw [tag_machine hf he hw]
  exact Safe.bind (tag_prefix h ty ok) fun (a,s,v) _ ⟨hc,t,l,_,hr⟩ => by
    unfold doneE
    exact Safe.bind (clean a s hc okClean) fun (u,s') he' ⟨g',hcov⟩ => by
      obtain ⟨ha,hr'⟩ := keep a s t l u s' rfl hr he'
      exact tag_select hw hb ha hr' hcov (edge g')

#print axioms tag_select
#print axioms event_tag

#print axioms tag_fact
#print axioms tag_prefix

#print axioms tag_find_seen
#print axioms tag_there_seen
#print axioms tag_record
#print axioms tag_enum

#print axioms tag_judge
#print axioms tag_machine
#print axioms tag_read
end Ku.Event

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem typ_asked {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Option (Place × Base.At)}
    (h : Typ c g ρ st) : Typ c g ρ {st with asked := a} :=
  ⟨h.mine,h.inner,h.hot,h.D,⟨h.typed.fits,h.typed.node,h.typed.text⟩,
   h.vars,h.full,h.first,h.globTy,h.text,h.globs,h.outs⟩

theorem tab_asked {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Option (Place × Base.At)}
    (h : Tab c g ρ st) : Tab c g ρ {st with asked := a} :=
  ⟨h.globs,h.nodes,h.only,h.onlyN⟩

theorem tag_prefix_at {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {i : Nat} {ts : List Ty} (h : At c g ρ st w.f)
    (ty : ReadType c g ρ p (.enum i ts) false)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      At c g ρ {s with asked := some (p,a)} ((tagJ p c) w).2.f ∧
        ∃ t l, v = .alt t l ∧ s.read a = .ok (.alt t l) := by
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨hc,hfind⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  have hseen := tag_there_seen ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop, bind, Base.Got.bind, Safe]
  · obtain ⟨t,l,hr,q,hq,hw⟩ := tag_enum hfound
    simp only [he, bind, Base.Got.bind, hr]
    refine ⟨⟨?_,typ_asked (hs.typ h.typ),tab_asked (hs.tab h.tab)⟩,t,l,rfl,hr⟩
    rw [tag_fact]
    exact tag_record (hs.cov hc) ⟨q, mem_un.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)),
      h.typ.hot _ (hseen _ hq), hw⟩

/-- The tag selection's I obligation only: actual discriminant and actual
edge in goes, including refinement of asked and the free field. -/
def TagSelectedAtRule (c : Cx) (i : Nat) (w : W) (ρ : Env)
    (e : Ev) (p : Place) (ls : List (List Nat)) : Prop :=
  ∀ g st a t l j, At c g ρ st (judgeAfter c i w).f →
    st.asked = some (p,a) → st.read a = .ok (.alt t l) →
    e.to[(ls.findIdx? (·.contains t)).getD ls.length]? = some j →
    ∃ f, (j,f) ∈ (goes c i w).2 ∧ At c g ρ st f

def TagSelectedRule (c : Cx) (i : Nat) (w : W) (ρ : Env)
    (e : Ev) (p : Place) (ls : List (List Nat)) : Prop :=
  ∀ g st a t l j, At c g ρ st (judgeAfter c i w).f →
    Settled g ρ st → st.asked = some (p,a) → st.read a = .ok (.alt t l) →
    e.to[(ls.findIdx? (·.contains t)).getD ls.length]? = some j →
    ∃ f, (j,f) ∈ (goes c i w).2 ∧ At c g ρ st f

theorem tag_select {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {a : Base.At}
    {ls : List (List Nat)} {t : Nat} {l : List Val}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l))
    (grown : Grown g g') (h : At (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (selected : TagSelectedAtRule (M.cx k) i w ρ e p ls)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  change Safe (goE rest k ρ e st ((ls.findIdx? (·.contains t)).getD ls.length)) _
  cases he : e.to[(ls.findIdx? (·.contains t)).getD ls.length]? with
  | none => simp only [goE,he,Safe]
  | some j =>
    simp only [goE,he]
    obtain ⟨f,hm,hf⟩ := selected g' st a t l j h ha hr he
    exact edge g' st j f grown hm hf

theorem event_tag {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (ty : ReadType c g ρ p (.enum j ts) false)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((tagJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) t l,
      CarryCleanRule c rest g ρ {s with asked := some (p,a)} e.gone ((tagJ p c) w0).2.f
        ((cleanJ e.gone c) ((tagJ p c) w0).2).2
        (fun _ st => st.asked = some (p,a) ∧ st.read a = .ok (.alt t l)))
    (selected : TagSelectedAtRule c i w ρ e p ls)
    (edge : LocalEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [tag_machine hf he hw]
  exact Safe.bind (tag_prefix_at h ty ok) fun (a,s,v) _ ⟨hc,t,l,_,hr⟩ => by
    unfold doneE
    have after : ((cleanJ e.gone (M.cx k)) ((tagJ p (M.cx k)) (reset w i)).2).2.f =
        (judgeAfter (M.cx k) i w).f := by
      unfold judgeAfter
      rw [gone,tag_judge hjNode]
      rfl
    exact Safe.bind (clean a s t l hc ⟨rfl,hr⟩ okClean) fun (_,s') _ ⟨g',hg,hcov,ha,hr'⟩ =>
      tag_select hw hb ha hr' hg (after ▸ hcov) selected edge

#print axioms typ_asked
#print axioms tab_asked
#print axioms tag_prefix_at
#print axioms tag_select
#print axioms event_tag
end Ku.Event.Revised
