import Ku.EventFInduction
import Ku.EventJoin
import Ku.EventMoreJudge
import Ku.EventOpenCacheShape
import Ku.EventNumCore
import Ku.EventRead

/-! # `tag`: the variant at a place is asked for -/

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
    by simp only [hi]; exact hc.last, ⟨a, rfl, h, by simp⟩,
    hc.since.keep (fun o b _ _ h1 h2 => ⟨b, h2, h1, rfl, rfl⟩) (fun _ u hu => ⟨u, hu, fun _ h => h, fun w hw => ⟨w, hw⟩⟩) fun _ _ _ h => h⟩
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

end Ku.Event
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem tab_asked {c : Cx} {g : Call} {ρ : Env} {st : St} {a : Option (Place × Base.At)}
    (h : Tab c g ρ st) : Tab c g ρ {st with asked := a} :=
  ⟨h.globs,h.nodes,h.only,h.onlyN, h.far⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem readP_place {st s : St} {a : Base.At}
    (h : readP st ρ p = .ok (a,s,v)) : st.place ρ p = .ok (a,s) := by
  simp only [readP,bind] at h
  obtain ⟨⟨a',s'⟩,h1,h⟩ := Got.bind_ok h
  obtain ⟨v',_,h⟩ := Got.bind_ok h
  cases h
  exact h1

/-- A tag only records the already typed address. Neither the memory
nor the lifetime or number of any variable changes. -/
theorem Live.tag {S : World} {g : Call} {k : Nat} {ρ : Env} {st s : St}
    {d : List Nat} {p : Place} {a : Base.At} {q : Ty × Bool × Bool}
    (h : Live S g k ρ st d) (hs : st.place ρ p = .ok (a,s))
    (shape : Shape.place g.S k p = some q) (enum : ∃ i ts m, q = (.enum i ts,false,m)) :
    Live S g k ρ {s with asked := some (p,a)} d := by
  have h0 := h.same (place_same hs)
  have adr := place_adr h.fine.mem h.fine.env h.fine.glob shape hs
  have fine : Fine g.S g.T k ρ {s with asked := some (p,a)} :=
    ⟨⟨h0.fine.mem.size,h0.fine.mem.first,h0.fine.mem.plain,h0.fine.mem.fits,h0.fine.mem.node,h0.fine.mem.text,h0.fine.mem.bare⟩,h0.fine.env,h0.fine.glob,by
      intro p' a' he q' hq'
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [shape] at hq'; cases hq'; exact adr⟩
  refine ⟨{h0.toLiveBase with fine := fine,asked_shape := ?_,arenas := ⟨h0.arenas.nodes,h0.arenas.last⟩},h0.injective,h0.alive⟩
  intro p' a' he
  simp only [Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨i,ts,m,rfl⟩ := enum
  exact ⟨⟨i,ts,m,shape⟩,fun e => by
    obtain ⟨r,way⟩ := p
    cases e
    exact root_place_shape hs⟩

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem typ_core_asked {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Option (Place × Base.At)} (h : TypCore c g ρ st) :
    TypCore c g ρ {st with asked := a} :=
  ⟨h.mine,h.inner,h.hot,h.asks,h.D,⟨h.typed.fits,h.typed.node,h.typed.text⟩,
   h.vars,h.full,h.first,h.globTy,h.rooms,h.text,h.globs,h.entry⟩

theorem found_tag_bound {g : Call} {ρ : Env} {st : St} {a : Base.At}
    {r : Found} {i : Nat} {ts : List Ty} {t : Nat} {l : List Val}
    (h : FoundZ g ρ st a r (.enum i ts) false) (hr : st.read a = .ok (.alt t l)) :
    r.ty = .enum i ts ∧ t < (g.S.D.variants i ts).length := by
  rcases h with h | ⟨h,_⟩
  · refine ⟨h.ty,?_⟩
    obtain ⟨v,hv,hn,hh⟩ := h.here
    rw [hr] at hv
    cases hv
    cases hs : a.s with
    | some z => simp [hs] at hh
    | none =>
      simp only [hs] at hh
      obtain ⟨_,fit⟩ := hh
      cases fit with
      | alt he _ _ => exact (List.getElem?_eq_some_iff.mp he).1
  · cases h

/-- Actual discriminant read under the revised reader, retaining More
and recording the same address as the machine. -/
theorem tag_prefix_core {c : Cx} {g : Call} {ρ : Env}
    {st : St} {w : W} {p : Place} {i : Nat} {ts : List Ty}
    (h : AtCore c g ρ st w.f)
    (hp : FindReady c g ρ st w.f p)
    (ty : ReadType c g ρ p (.enum i ts) false)
    (ok : Ok c ((there p false c) w).2) :
    Safe (readP st ρ p) fun (a,s,v) =>
      AtCore c g ρ {s with asked := some (p,a)} ((tagJ p c) w).2.f ∧
        ∃ t l, v = .alt t l ∧ s.read a = .ok (.alt t l) ∧ t < ((tagJ p c) w).2.many := by
  obtain ⟨hr,hp',hi⟩ := ty
  obtain ⟨hc,hfind⟩ := there_ready h.tab h.typ hr hp' hi hp h.cov ok
  have hseen := tag_there_seen ok
  have hm := (tri_there_more (c := c) (p := p) (m := w.f.more)).spec w rfl ok
  unfold readP
  rcases hfind with hstop | ⟨a,s,hs,he,hfound⟩
  · simp [hstop, bind, Base.Got.bind, Safe]
  · obtain ⟨t,l,hr,q,hq,hw⟩ := tag_enum hfound
    obtain ⟨ht,hbound⟩ := found_tag_bound hfound hr
    have hb : t < ((tagJ p c) w).2.many := by
      change t < (match ((there p false c) w).1.ty with | .enum i a => (c.D.variants i a).length | _ => 0)
      rw [ht,← h.typ.D]
      exact hbound
    simp only [he, bind, Base.Got.bind, hr]
    refine ⟨⟨?_,typ_core_asked (h.typ.same hs),tab_asked (hs.tab h.tab),?_⟩,t,l,rfl,hr,hb⟩
    · rw [tag_fact]
      exact tag_record (hs.cov hc) ⟨q, mem_un.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)),
        h.typ.hot _ (hseen _ hq), hw⟩
    · intro p' hmore
      rw [tag_fact] at hmore
      change ((there p false c) w).2.f.more = some p' at hmore
      exact h.more.same_objects hs.objs p' (hm.symm.trans hmore)

/-- The I tag-edge contract carries Cov only: TypCore, Tab, More and
Live are preserved independently from the actual selected edge. -/
def TagSelectedCoreRule (c : Cx) (i : Nat) (w : W) (ρ : Env)
    (e : Ev) (p : Place) (ls : List (List Nat)) : Prop :=
  ∀ g st a t l j, AtCore c g ρ st (judgeAfter c i w).f →
    Settled g ρ st → st.asked = some (p,a) → st.read a = .ok (.alt t l) → t < (judgeAfter c i w).many →
    e.to[(ls.findIdx? (·.contains t)).getD ls.length]? = some j →
    ∃ f, (j,f) ∈ (goes c i w).2 ∧ Cov g ρ st f

theorem tag_select_core {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {a : Base.At}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {d : List Nat}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l)) (many : t < (judgeAfter (M.cx k) i w).many)
    (grown : Grown g g') (h : AtCore (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (selected : TagSelectedCoreRule (M.cx k) i w ρ e p ls)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  change Safe (goE rest k ρ e st ((ls.findIdx? (·.contains t)).getD ls.length)) _
  cases he : e.to[(ls.findIdx? (·.contains t)).getD ls.length]? with
  | none => simp only [goE,he,Safe]
  | some j =>
    simp only [goE,he]
    obtain ⟨f,hm,hf⟩ := selected g' st a t l j h live.settled ha hr many he
    have more : More g' ρ st f := fun p hp => h.more p ((goes_more hm).symm.trans hp)
    exact edge g' st j f grown hm ⟨hf,h.typ,h.tab,more⟩ (live.weaken (dead j (List.mem_of_getElem? he)))

/-- Cleaning up nothing changes nothing. A run that is out of steps stops there, so no more is said. -/
def EmptyVarsRule (rest : Rest) : Prop :=
  ∀ ρ st, Safe (rest (.vars [] ρ) st) fun (_,s) => s = st

theorem event_tag_core_of {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {q : Ty × Bool × Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hp : FindReady c g ρ st w0.f p)
    (ty : ReadType c g ρ p (.enum j ts) false)
    (shape : Shape.place M.S k p = some q) (enum : ∃ i ts m, q = (.enum i ts,false,m))
    (ok : Ok c ((there p false c) w0).2)
    (empty : e.gone = []) (restEmpty : EmptyVarsRule rest)
    (dead : DeadEdges M k e (M.dead k i))
    (selected : TagSelectedCoreRule c i w ρ e p ls)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [tag_machine hf he hw]
  refine Safe.bind (tag_prefix_core h hp ty ok) fun (a,s,v) hs ⟨hc,t,l,_,hr,hbound⟩ => ?_
  have hl := live.tag (readP_place hs) (by rw [live.world]; exact shape) enum
  unfold doneE
  dsimp only
  rw [empty]
  refine Safe.bind (restEmpty ρ _) fun (_,s') _ same => ?_
  cases same
  have after : ((tagJ p (M.cx k)) (reset w i)).2.f = (judgeAfter (M.cx k) i w).f := by
    unfold judgeAfter
    rw [gone,tag_judge hjNode,empty]
    rfl
  have many : ((tagJ p (M.cx k)) (reset w i)).2.many = (judgeAfter (M.cx k) i w).many := by
    unfold judgeAfter
    rw [gone,tag_judge hjNode,empty]
    rfl
  exact tag_select_core hw hb rfl hr (many ▸ hbound) (.refl _) (after ▸ hc) hl dead selected edge

end Ku.Event.Revised
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 3000000

structure TagSite (B : ScopedBoundary) (pr : Prog) (rest : Rest)
    (k i : Nat) (ρ : Env) (st : St) (g : Call) (w : W) extends SiteStep B pr k i w where
  p : Place
  j : Nat
  ts : List Ty
  ls : List (List Nat)
  q : Ty × Bool × Bool
  hw : e.what = .tag p
  hb : e.by_ = .tag ls
  hjNode : ((B.M.cx k).f.evs.getD i default).what = .tag p
  hp : FindReady (B.M.cx k) g ρ st (reset w i).f p
  ty : ReadType (B.M.cx k) g ρ p (.enum j ts) false
  shape : Shape.place B.M.S k p = some q
  enum : ∃ i ts m, q = (.enum i ts,false,m)
  ok : Ok (B.M.cx k) ((there p false (B.M.cx k)) (reset w i)).2
  empty : e.gone = []
  restEmpty : EmptyVarsRule rest
  dead : DeadEdges B.M.toForm k e (B.M.dead k i)
  selected : TagSelectedCoreRule (B.M.cx k) i w ρ e p ls

theorem tag_name_event {B : ScopedBoundary} {pr : Prog} (steady : Steady B pr)
    (sites : EventSites B pr .tag (TagSite B pr)) : B.Keeps pr .tag := by
  apply site_name_event steady sites
  intro rest fuel k i ρ st g w ih ent scope h site
  have ha := site.at_ h
  have edge := site.edge ih ent scope (g := g) (ρ := ρ)
  exact event_tag_core_of (w := w) (w0 := reset w i) site.hf site.he site.hw site.hb rfl rfl site.hjNode site.gone ha h.2.1 site.hp site.ty site.shape site.enum site.ok site.empty site.restEmpty site.dead site.selected edge

end Ku.Event.Revised
