import Ku.EventPutRelations
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

def putAfterClean (c : Cx) (w : W) (p : Place) (G : Judge.Got) :=
  let (r,f) := find (lastPlace p) false c w
  let fw := putWritesW c r G (putPrepW c r f)
  let b := putBaseW c (lastPlace p) r fw
  (putMoreJ (lastPlace p) c (putStoresW c r G b.1 b.2)).2

theorem put_post_last {c : Cx} {w : W} {x : Nat} {gone : List (Nat × Bool)} {p : Place} :
    putPost c w x gone (lastPlace p) =
      putAfterClean c (putCleanW c w x gone) p (putHand c w x).1 := rfl

theorem put_last_after_clean {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place}
    {room : Nat} {t : Ty} {v : Val} {G : Judge.Got}
    (at_ : At c g ρ st w.f) (live : Live S g k ρ st d)
    (shape : MorePlace p) (ty : ReadType c g ρ p (.list room t) false)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (fit : Fits g.S false g.T v t) (nonnull : v ≠ .none)
    (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (rely : Rely c g ρ)
    (okFind : Ok c (find (lastPlace p) false c w).2)
    (arena : arenaTy c.D t = false)
    (okPrep : let (r,fw) := find (lastPlace p) false c w; Ok c (putPrepW c r fw))
    (okWrites : let (r,fw) := find (lastPlace p) false c w; Ok c (putWritesW c r G (putPrepW c r fw)))
    (okStores : let (r,fw) := find (lastPlace p) false c w
      let bw := putBaseW c (lastPlace p) r (putWritesW c r G (putPrepW c r fw))
      Ok c (putStoresW c r G bw.1 bw.2))
    (apart : ∀ q ∈ (find (lastPlace p) false c w).1.at_, Apart c g ρ q (turns g.S.D t))
    (node : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (outSafe : ∀ a s, st.place ρ (lastPlace p) true = .ok (a,s) →
      WriteOutSafe c g (s.loses (match s.read a with | .ok u => u | _ => .none)) a v)
    (aside : ∀ a s s', st.place ρ (lastPlace p) true = .ok (a,s) →
      (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
      Aside g ρ s' (putAfterClean c w p G).f) :
    Safe (do
      let (a,s) ← st.place ρ (lastPlace p) true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (putAfterClean c w p G).f ∧ Live S g k ρ s d := by
  refine Safe.bind (put_last_find at_ shape ty rootFull okFind) fun (b,s) hp hs => ?_
  obtain ⟨rfl,a,l,n,place,read,bound,aty,rfl,rty,q,hq,way⟩ := hs
  let r := (find (lastPlace p) false c w).1
  let fw := (find (lastPlace p) false c w).2
  have fweq : fw.f = w.f := (find_f (c := c) (p := lastPlace p) (f := w.f)).spec w rfl okFind
  have prep : putPrepW c r fw = fw := put_prep_plain (by rwa [rty]) okPrep
  let ww := putWritesW c r G (putPrepW c r fw)
  let bw := putBaseW c (lastPlace p) r ww
  have be : bw.2 = ww := put_base_unchanged
  let sw := putStoresW c r G bw.1 bw.2
  obtain ⟨acts,free⟩ := put_writes_relation (c := c) (r := r) (G := G) (w := putPrepW c r fw) okWrites
  have he : r = lastFound c (find p false c w).1 := by
    dsimp only [r]
    rw [find_last_eq shape rootFull]
  obtain ⟨store,kept⟩ := put_stores_weak (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2)
    (fun q hq => last_found_nonempty (he ▸ hq)) okStores
  have A := rty ▸ acts
  have hf : (putPrepW c r fw).f = w.f := by rw [prep,fweq]
  rw [hf,← at_.typ.D] at A
  have E := rty ▸ store
  have E' : Sto c r.at_ (fitG c.D t G).v false ww.f sw.f := by
    change Sto c r.at_ (fitG c.D t G).v false ww.f (putStoresW c r G bw.1 bw.2).f
    have e := congrArg W.f be
    rw [← e]
    exact E
  have fr := rty ▸ (free q hq).2
  have fr' : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by simpa only [at_.typ.D] using fr
  have hkept := rty ▸ kept q hq
  let b : Base.At := {a with way := a.way ++ [.idx n],s := none}
  let was := match s.read b with | .ok u => u | _ => .none
  let s0 := s.loses was
  have same : Same s s0 := same_loses
  have placed : s0.place ρ p = .ok (a,s0) := (more_place_replay shape same.objs place).1
  have read' : s0.read a = .ok (.list l n) := same.read.trans read
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit (Ku.Event.same_said same said)
  have endFact : (putAfterClean c w p G).f = {sw.f with more := some p} := by
    change (putMoreJ (lastPlace p) c sw).2.f = _
    rw [put_more_fact (by simp [lastPlace])]
    cases p
    simp [lastPlace]
  obtain ⟨s',write,hAt,hLive⟩ := put_last_suffix (at_.same same) (live.same same)
    placed shape read' bound aty fit nonnull way (apart q hq)
    (fun h r hr => ⟨same.there.mpr (node b s hp h r hr).1,(node b s hp h r hr).2⟩)
    rely hq fitted (hhas.trans full) A fr' E' hkept (outSafe b s hp)
    (fun s' hw => by
      have ha := aside b s s' hp hw
      rw [endFact] at ha
      exact ⟨⟨ha.1.marks,ha.1.made,ha.1.classes,ha.1.last⟩,ha.2⟩)
  change Safe (s0.write b v) _
  rw [write]
  exact ⟨endFact.symm ▸ hAt,hLive⟩

#print axioms put_post_last
#print axioms put_last_after_clean
end Ku.Event.Revised
