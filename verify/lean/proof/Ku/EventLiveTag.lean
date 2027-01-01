import Ku.EventTag
import Ku.EventLiveControl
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
    (shape : Shape.place g.S k p = some q) :
    Live S g k ρ {s with asked := some (p,a)} d := by
  have h0 := h.same (place_same hs)
  have adr := place_adr h.fine.mem h.fine.env h.fine.glob shape hs
  have fine : Fine g.S g.T k ρ {s with asked := some (p,a)} :=
    ⟨⟨h0.fine.mem.size,h0.fine.mem.first,h0.fine.mem.plain,h0.fine.mem.fits,h0.fine.mem.node,h0.fine.mem.text⟩,h0.fine.env,h0.fine.glob,by
      intro p' a' he q' hq'
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [shape] at hq'; cases hq'; exact adr⟩
  refine ⟨{h0.toLiveBase with fine := fine,asked_shape := ?_,arenas := ⟨h0.arenas.nodes,h0.arenas.last⟩},h0.injective,h0.alive⟩
  intro p' a' he
  simp only [Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨q,shape⟩

/-- H/G/I cleanup keeps the actual discriminant needed by the tag edge.
This is the ordinary Live cleanup plus the tag-specific read witness. -/
def TagLiveClean (S : World) (c : Cx) (k : Nat) (rest : Rest) (g : Call)
    (ρ : Env) (st : St) (w : W) (gone : List (Nat × Bool)) (d : List Nat)
    (p : Place) (a : Base.At) (t : Nat) (l : List Val) : Prop :=
  At c g ρ st w.f → Live S g k ρ st d →
  st.asked = some (p,a) → st.read a = .ok (.alt t l) →
  Ok c ((cleanJ gone c) w).2 →
  Safe (rest (.vars gone ρ) st) fun (_,s) =>
    ∃ g', Grown g g' ∧ At c g' ρ s ((cleanJ gone c) w).2.f ∧
      Live S g' k ρ s d ∧ s.asked = some (p,a) ∧ s.read a = .ok (.alt t l)

theorem tag_select_live {M : Form} {rest : Rest} {k i : Nat} {e : Ev} {g g' : Call}
    {ρ : Env} {st : St} {w : W} {p : Place} {a : Base.At}
    {ls : List (List Nat)} {t : Nat} {l : List Val} {d : List Nat}
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ha : st.asked = some (p,a)) (hr : st.read a = .ok (.alt t l))
    (grown : Grown g g') (h : At (M.cx k) g' ρ st (judgeAfter (M.cx k) i w).f)
    (live : Live M.S g' k ρ st d) (dead : DeadEdges M k e d)
    (selected : TagSelectedRule (M.cx k) i w ρ e p ls)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (onE rest k e st ρ) fun (v,s) => M.Ret k g v s := by
  simp only [onE, hw, hb, ha, St.find]
  simp [St.at_, bind, Base.Got.bind, hr]
  change Safe (goE rest k ρ e st ((ls.findIdx? (·.contains t)).getD ls.length)) _
  cases he : e.to[(ls.findIdx? (·.contains t)).getD ls.length]? with
  | none => simp only [goE,he,Safe]
  | some j =>
    simp only [goE,he]
    obtain ⟨f,hm,hf⟩ := selected g' st a t l j h live.settled ha hr he
    exact edge g' st j f grown hm hf (live.weaken (dead j (List.mem_of_getElem? he)))

theorem event_tag_live {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {j : Nat} {ts : List Ty}
    {ls : List (List Nat)} {q : Ty × Bool × Bool}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .tag p) (hb : e.by_ = .tag ls)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hjNode : (c.f.evs.getD i default).what = .tag p)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (h : At c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : ReadType c g ρ p (.enum j ts) false)
    (shape : Shape.place M.S k p = some q)
    (ok : Ok c ((there p false c) w0).2)
    (okClean : Ok c ((cleanJ e.gone c) ((tagJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) t l,
      TagLiveClean M.S c k rest g ρ {s with asked := some (p,a)} ((tagJ p c) w0).2 e.gone (M.dead k i) p a t l)
    (dead : DeadEdges M k e (M.dead k i))
    (selected : TagSelectedRule c i w ρ e p ls)
    (edge : EdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  subst c
  subst w0
  rw [tag_machine hf he hw]
  exact Safe.bind (tag_prefix_at h ty ok) fun (a,s,v) hs ⟨hc,t,l,_,hr⟩ => by
    have hl := live.tag (readP_place hs) (by rw [live.world]; exact shape)
    unfold doneE
    have after : ((cleanJ e.gone (M.cx k)) ((tagJ p (M.cx k)) (reset w i)).2).2.f =
        (judgeAfter (M.cx k) i w).f := by
      unfold judgeAfter
      rw [gone,tag_judge hjNode]
      rfl
    exact Safe.bind (clean a s t l hc hl rfl hr okClean) fun (_,s') _ ⟨g',hg,ha,hl',hq,hr'⟩ =>
      tag_select_live hw hb hq hr' hg (after ▸ ha) hl' dead selected edge

#print axioms Live.tag
#print axioms tag_select_live
#print axioms event_tag_live
end Ku.Event.Revised
