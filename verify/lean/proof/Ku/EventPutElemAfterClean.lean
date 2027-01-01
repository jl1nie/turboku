import Ku.EventPutElemFind
import Ku.EventPutOrdinary
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000

theorem elem_put_after_clean {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place}
    {t u : Ty} {i : Idx} {bare : Bool} {v : Val} {G : Judge.Got}
    (at_ : At c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t bare)
    (elemTy : stepTy g.S.D (t,bare) (.elem i) = some (u,false))
    (idxTy : okIdx c i) (ready : IdxReady w.f i) (notNear : i ≠ .near)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (fit : Fits g.S false g.T v u)
    (said : Said g ρ st v u G.v) (full : G.v.has = .full)
    (rely : Rely c g ρ)
    (okFind : Ok c (find p false c w).2)
    (arena : arenaTy c.D u = false)
    (okPrep : let (r,fw) := find (elemPlace p i) false c w; Ok c (putPrepW c r fw))
    (okWrites : let (r,fw) := find (elemPlace p i) false c w; Ok c (putWritesW c r G (putPrepW c r fw)))
    (okStores : let (r,fw) := find (elemPlace p i) false c w
      let bw := putBaseW c (elemPlace p i) r (putWritesW c r G (putPrepW c r fw))
      Ok c (putStoresW c r G bw.1 bw.2))
    (apart : ∀ q ∈ (find (elemPlace p i) false c w).1.at_, Apart c g ρ q (turns g.S.D u))
    (node : ∀ a s, st.place ρ (elemPlace p i) true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (outSafe : ∀ a s, st.place ρ (elemPlace p i) true = .ok (a,s) →
      WriteOutSafe c g (s.loses (match s.read a with | .ok u => u | _ => .none)) a v)
    (aside : ∀ a s s', st.place ρ (elemPlace p i) true = .ok (a,s) →
      (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
      Aside g ρ s' (ordinaryPutAfterClean c w (elemPlace p i) G).f) :
    Safe (do
      let (a,s) ← st.place ρ (elemPlace p i) true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (ordinaryPutAfterClean c w (elemPlace p i) G).f ∧ Live S g k ρ s d := by
  have eq := find_elem_eq rootFull ready notNear okFind
  have okElem : Ok c (find (elemPlace p i) false c w).2 := by rwa [eq]
  have fweq := (find_f (c := c) (p := elemPlace p i) (f := w.f)).spec w rfl okElem
  have notLast : (elemPlace p i).way.getLast? ≠ some (.elem .last) := by
    intro h
    have h' : i = .last := by simpa [elemPlace] using h
    subst i
    exact idxTy
  refine Safe.bind (put_elem_find at_ ty elemTy rootFull idxTy ready notNear okFind) fun (a,s) hp hs => ?_
  obtain ⟨hs,hnest,aty,⟨old,hread⟩,rty,q,hq,way⟩ := hs
  have nonempty : (find (elemPlace p i) false c w).1.at_ ≠ [] := by
    intro e; rw [e] at hq; cases hq
  let r := (find (elemPlace p i) false c w).1
  let fw := (find (elemPlace p i) false c w).2
  have prep : putPrepW c r fw = fw := put_prep_plain (by rwa [rty]) okPrep
  let ww := putWritesW c r G (putPrepW c r fw)
  let bw := putBaseW c (elemPlace p i) r ww
  have be : bw.2 = ww := put_base_unchanged
  let sw := putStoresW c r G bw.1 bw.2
  obtain ⟨acts,free⟩ := put_writes_relation (c := c) (r := r) (G := G) (w := putPrepW c r fw) okWrites
  obtain ⟨store,kept⟩ := put_stores_general (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
  have wrs := rty ▸ acts
  have hf : (putPrepW c r fw).f = w.f := by rw [prep]; exact fweq
  rw [hf,← at_.typ.D] at wrs
  have E := rty ▸ store
  have E' : Sto c r.at_ (fitG c.D u G).v (putStrong r) ww.f sw.f := by
    change Sto c r.at_ (fitG c.D u G).v (putStrong r) ww.f (putStoresW c r G bw.1 bw.2).f
    rw [← congrArg W.f be]; exact E
  have fr := rty ▸ (free q hq).2
  have fr' : Free c q (turns g.S.D u) (fitG c.D u G).v.loans := by simpa only [at_.typ.D] using fr
  have hkept := rty ▸ kept q hq
  have more : sw.f.more = none := by
    have sm := put_stores_more (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
    exact sm.trans ((congrArg (fun w : W => w.f.more) be).trans (put_writes_more_none (c := c) (r := r) (G := G) (w := putPrepW c r fw) nonempty okWrites))
  have endFact : (ordinaryPutAfterClean c w (elemPlace p i) G).f = sw.f :=
    congrArg W.f (put_more_none notLast)
  let s0 := s.loses old
  have same : Same st s0 := hs.trans same_loses
  have read' : s0.read a  = .ok old := (same_loses (st := s) (v := old)).read.trans hread
  obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit (Ku.Event.same_said same said)
  obtain ⟨s',write,hAt,hLive⟩ := put_nested_suffix (at_.same same) (live.same same)
    read' hnest aty fit way (apart q hq)
    (fun h r hr => ⟨same.there.mpr (node a s hp h r hr).1,(node a s hp h r hr).2⟩)
    rely hq fitted (hhas.trans full) wrs fr' E' hkept
    (by simpa only [hread] using outSafe a s hp)
    (fun s' hw => by
      have ha := aside a s s' hp (by simpa only [hread] using hw)
      rwa [endFact] at ha) more
  dsimp only
  rw [hread]
  change Safe (s0.write a v) _
  rw [write]
  exact ⟨endFact.symm ▸ hAt,hLive⟩

#print axioms elem_put_after_clean
end Ku.Event.Revised
