import Ku.EventPutNestedSuffix
import Ku.EventPutRootSuffix
import Ku.FPut
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1000000
theorem ordinary_put_after_clean_root {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {d : List Nat} {p : Place}
    {t : Ty} {v : Val} {G : Judge.Got}
    (at_ : At c g ρ st w.f) (live : Live S g k ρ st d)
    (ty : ReadType c g ρ p t false)
    (rootFull : ∀ x, p.root = .var x → (w.f.vs.getD x {}).has = .full)
    (fit : Fits g.S false g.T v t)
    (said : Said g ρ st v t G.v) (full : G.v.has = .full)
    (rely : Rely c g ρ)
    (placeEq : st.place ρ p true = st.place ρ p false)
    (notLast : p.way.getLast? ≠ some (.elem .last))
    (noArena : ∀ a s, st.place ρ p true = .ok (a,s) → a.way = [] →
      NoArenaAt s a.o)
    (ready : ∀ a s, st.place ρ p true = .ok (a,s) → a.way = [] →
      ∀ x, ρ.lookup x = some a.o → ScalarReady (g.T a.o).ty v)
    (okFind : Ok c (find p false c w).2)
    (arena : arenaTy c.D t = false)
    (okPrep : let (r,fw) := find p false c w; Ok c (putPrepW c r fw))
    (okWrites : let (r,fw) := find p false c w; Ok c (putWritesW c r G (putPrepW c r fw)))
    (okStores : let (r,fw) := find p false c w
      let bw := putBaseW c p r (putWritesW c r G (putPrepW c r fw))
      Ok c (putStoresW c r G bw.1 bw.2))
    (apart : ∀ q ∈ (find p false c w).1.at_, Apart c g ρ q (turns g.S.D t))
    (node : ∀ a s, st.place ρ p true = .ok (a,s) → (g.T a.o).node = true → ∀ r ∈ refs v, There st r ∧ Firm g r)
    (outSafe : ∀ a s, st.place ρ p true = .ok (a,s) →
      WriteOutSafe c g (s.loses (match s.read a with | .ok u => u | _ => .none)) a v)
    (aside : ∀ a s s', st.place ρ p true = .ok (a,s) →
      (s.loses (match s.read a with | .ok u => u | _ => .none)).write a v = .ok s' →
      Aside g ρ s' (ordinaryPutAfterClean c w p G).f) :
    Safe (do
      let (a,s) ← st.place ρ p true
      let was := match s.read a with | .ok u => u | _ => .none
      (s.loses was).write a v) fun s =>
        AtMore c g ρ s (ordinaryPutAfterClean c w p G).f ∧ Live S g k ρ s d := by
  obtain ⟨hr,ht,hi⟩ := ty
  obtain ⟨fweq,hfnd⟩ := (tri_find at_.tab at_.typ at_.cov hr ht hi rootFull).spec w rfl okFind
  rcases hfnd with stop | ⟨a,s,hs,hplace,found⟩
  · simp [placeEq,stop,bind,Got.bind,Safe]
  · have hp : st.place ρ p true = .ok (a,s) := placeEq.trans hplace
    simp only [hp,bind,Got.bind]
    rcases found with found | ⟨bad,_⟩
    · obtain ⟨u,hread,hnonempty,_⟩ := found.here
      have aty := here_ty found.here
      have rty := found.ty
      obtain ⟨q,hq,way⟩ := found.loan
      have nonempty : (find p false c w).1.at_ ≠ [] := by
        intro e; rw [e] at hq; cases hq
      let r := (find p false c w).1
      let fw := (find p false c w).2
      have prep : putPrepW c r fw = fw := put_prep_plain (by rwa [rty]) okPrep
      let ww := putWritesW c r G (putPrepW c r fw)
      let bw := putBaseW c p r ww
      have be : bw.2 = ww := put_base_unchanged
      let sw := putStoresW c r G bw.1 bw.2
      obtain ⟨acts,free⟩ := put_writes_relation (c := c) (r := r) (G := G) (w := putPrepW c r fw) okWrites
      obtain ⟨store,kept⟩ := put_stores_general (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
      have wrs := rty ▸ acts
      have hf : (putPrepW c r fw).f = w.f := by rw [prep]; exact fweq
      rw [hf,← at_.typ.D] at wrs
      have E := rty ▸ store
      have E' : Sto c r.at_ (fitG c.D t G).v (putStrong r) ww.f sw.f := by
        change Sto c r.at_ (fitG c.D t G).v (putStrong r) ww.f (putStoresW c r G bw.1 bw.2).f
        rw [← congrArg W.f be]; exact E
      have fr := rty ▸ (free q hq).2
      have fr' : Free c q (turns g.S.D t) (fitG c.D t G).v.loans := by simpa only [at_.typ.D] using fr
      have hkept := rty ▸ kept q hq
      have more : sw.f.more = none := by
        have sm := put_stores_more (c := c) (r := r) (G := G) (base := bw.1) (w := bw.2) okStores
        exact sm.trans ((congrArg (fun w : W => w.f.more) be).trans (put_writes_more_none (c := c) (r := r) (G := G) (w := putPrepW c r fw) nonempty okWrites))
      have endFact : (ordinaryPutAfterClean c w p G).f = sw.f :=
        congrArg W.f (put_more_none notLast)
      let s0 := s.loses u
      have same : Same st s0 := hs.trans same_loses
      have read' : s0.read a = .ok u := (same_loses (st := s) (v := u)).read.trans hread
      obtain ⟨fitted,hhas⟩ := said_fit at_.typ.D fit (Ku.Event.same_said same said)
      have result : ∃ s', s0.write a v = .ok s' ∧ AtMore c g ρ s' sw.f ∧ Live S g k ρ s' d := by
        by_cases root : a.way = []
        · have noA : NoArenaAt s0 a.o := by
            intro j b hb
            rw [(same_loses (st := s) (v := u)).objs] at hb
            exact noArena a s hp root j b hb
          exact put_root_suffix (at_.same same) (live.same same)
            read' root hnonempty noA (ready a s hp root) aty fit way (apart q hq)
            (fun h r hr => ⟨same.there.mpr (node a s hp h r hr).1,(node a s hp h r hr).2⟩)
            rely hq fitted (hhas.trans full) wrs fr' E' hkept
            (by simpa only [hread] using outSafe a s hp)
            (fun s' hw => by
              have ha := aside a s s' hp (by simpa only [hread] using hw)
              rwa [endFact] at ha) more
        · exact put_nested_suffix (at_.same same) (live.same same)
            read' root aty fit way (apart q hq)
            (fun h r hr => ⟨same.there.mpr (node a s hp h r hr).1,(node a s hp h r hr).2⟩)
            rely hq fitted (hhas.trans full) wrs fr' E' hkept
            (by simpa only [hread] using outSafe a s hp)
            (fun s' hw => by
              have ha := aside a s s' hp (by simpa only [hread] using hw)
              rwa [endFact] at ha) more
      obtain ⟨s',write,hAt,hLive⟩ := result
      rw [hread]
      change Safe (s0.write a v) _
      rw [write]
      exact ⟨endFact.symm ▸ hAt,hLive⟩
    · contradiction

#print axioms ordinary_put_after_clean_root
end Ku.Event.Revised
