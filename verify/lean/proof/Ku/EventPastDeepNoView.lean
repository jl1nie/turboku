import Ku.EventDeepPlain
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 2500000

theorem refs_nonnode_typed {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty} {r : Ref} (h : Fits S H T v t) (hr : r ∈ refs v) (hn : r.node = false) : ∃ u0, (∀ p d, S.D.some_ p d t = false → p u0 = false) ∧ (∃ u m, u0 = .slice u m ∨ u0 = .lent u m ∨ u0 = .ptr u) := by
  induction h with
  | tup h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | own _ h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ g3), h4⟩
  | alt h0 h1 _ ih =>
    obtain ⟨n, v, t, g1, g2, g3, g4⟩ := refsL_at h1 (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih n v t g1 g2 g4; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (in_variant h0 g3)), h4⟩
  | arr _ _ ih =>
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨u0, h3, h4⟩ := ih v hv hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | list _ _ _ ih =>
    obtain ⟨v, hv, hr⟩ := refsL_mem.mp (by simpa only [refs] using hr)
    obtain ⟨n, hget⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨u0, h3, h4⟩ := ih n v (.inl (by rintro rfl; simp [refs] at hr)) hget hr; exact ⟨u0, fun p d hp => h3 p _ ((some_false hp).2 _ (by simp [Defs.inside])), h4⟩
  | lent => exact ⟨_, fun p d hp => (some_false hp).1, ⟨_, _, .inr (.inl rfl)⟩⟩
  | raw => exact ⟨_, fun p d hp => (some_false hp).1, ⟨_, false, .inr (.inr rfl)⟩⟩
  | shared =>
    rw [refs_ref (by simp)] at hr
    rw [List.mem_singleton.mp hr] at hn
    cases hn
  | slice => exact ⟨_, fun p d hp => (some_false hp).1, ⟨_, _, .inl rfl⟩⟩
  | _ => simp [refs] at hr

theorem refs_noview_nodes {S : World} {T : Objs} {v : Val} {t : Ty}
    (fit : Fits S false T v t) (hv : views S.D t = false) : ∀ r ∈ refs v, r.node = true := by
  intro r hr
  cases hn : r.node
  · obtain ⟨u,vis,⟨a,m,h | h | h⟩⟩ := refs_nonnode_typed fit hr hn
    all_goals subst u; have z := vis (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv; cases z
  · rfl

theorem refs_child_node {l : List Val} {v : Val} (h : ∀ r ∈ refsL l, r.node = true) (hv : v ∈ l) : ∀ r ∈ refs v, r.node = true :=
  fun r hr => h r (refsL_mem.mpr ⟨v,hv,hr⟩)

def TypedNoFollow (S : World) (T : Objs) (v : Val) : Prop :=
  (∃ t, Fits S false T v t) ∧ (∀ r ∈ refs v, r.node = true)

theorem nofollow_lent_false {o : Nat} {w : List Sel} {wr : Bool} {b : Nat}
    (h : ∀ r ∈ refs (.ref o w wr none b false), r.node = true) : False := by
  have e := h ⟨o,w,wr,none,b,false⟩ (by rw [refs_ref (by simp)]; simp)
  cases e

theorem nofollow_slice_false {o : Nat} {w : List Sel} {wr : Bool} {i k b j : Nat}
    (h : ∀ r ∈ refs (.ref o w wr (some (i,k)) b false), r.node = true) (hj : j < k) : False := by
  have e := h ⟨o,w,wr,some (i,k),b,false⟩ (by rw [refs_ref (by intro e; have z := Prod.mk.inj (Option.some.inj e.2.2); omega)]; simp)
  cases e

theorem deep_nofollow_reachable {S : World} {T : Objs} {st : St} {l : List Val}
    (h : ∀ v ∈ l, TypedNoFollow S T v) {v : Val}
    (hv : DeepFrom st l v) : TypedNoFollow S T v := by
  induction hv with
  | root hm => exact h _ hm
  | tup hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refs_child_node hrefs hm⟩
    cases hfit with
    | tup hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
    | arr _ hfit => exact ⟨_,hfit _ hm⟩
  | alt hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refs_child_node hrefs hm⟩
    cases hfit with
    | alt _ hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
  | own hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refs_child_node hrefs hm⟩
    cases hfit with
    | own _ hlen hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have ht := List.getElem?_eq_getElem (hlen ▸ hlt)
      exact ⟨_,hfit n _ _ hn ht⟩
  | list hv hm ih =>
    obtain ⟨⟨t,hfit⟩,hrefs⟩ := ih
    refine ⟨?_,refs_child_node hrefs (List.mem_of_mem_take hm)⟩
    cases hfit with
    | list hlen hk hfit =>
      obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      rw [List.length_take] at hlt
      have hnk : n < _ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left ..)
      rw [List.getElem?_take, ite_eq_left hnk] at hn
      exact ⟨_,hfit n _ (.inr (.inl hnk)) hn⟩
  | lent hv hr ih =>
    exact (nofollow_lent_false ih.2).elim
  | slice hv hj hr ih =>
    exact (nofollow_slice_false ih.2 hj).elim

theorem deep_ready_nofollow {S : World} {T : Objs} {st : St} {v : Val} {t : Ty}
    (hf : Fits S false T v t) (hr : (∀ r ∈ refs v, r.node = true)) : DeepReady st [v] := by
  have h : ∀ u ∈ [v], TypedNoFollow S T u := by intro u hu; cases List.mem_singleton.mp hu; exact ⟨⟨t,hf⟩,hr⟩
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨⟨t,hfit⟩,_⟩ := deep_nofollow_reachable h hu
    exact hfit.some
  · intro o w wr b hv
    exact (nofollow_lent_false (deep_nofollow_reachable h hv).2).elim
  · intro o w wr b i k hv j hj
    exact (nofollow_slice_false (deep_nofollow_reachable h hv).2 hj).elim


theorem deep_rule_noview_core {c : Cx} {g : Call} {ρ : Env} {st : St} {w : W}
    {p : Place} {t : Ty} (h : AtCore c g ρ st w.f) (hP : FindReady c g ρ st w.f p)
    (ty : ReadType c g ρ p t false) (hv : views g.S.D t = false)
    (ok : Ok c ((deepLookJ p c) w).2) :
    DeepRule st ρ p := by
  let r := (there p false c w).1
  let w' := (there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  obtain ⟨hr,hty,hi⟩ := ty
  obtain ⟨_,hfind⟩ := there_ready h.tab h.typ hr hty hi hP h.cov ok'
  intro a s v he
  rcases hfind with hstop | ⟨a',s',same,hplace,hfound⟩
  · simp [readP,hstop,bind,Base.Got.bind] at he
  · rcases hfound with hh | ⟨hfalse,_⟩
    · obtain ⟨v',hv',_,hft⟩ := hh.here
      have hfit : Fits g.S false g.T v' t := by
        cases hslice : a'.s with
        | none => simp only [hslice] at hft; exact hft.2
        | some a => simp [hslice] at hft
      simp [readP,hplace,hv',bind,Base.Got.bind,pure] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact deep_ready_nofollow hfit (refs_noview_nodes hfit hv)
    · cases hfalse

theorem event_look_deep_core_noview {pr : Prog} {rest : Rest} {n k i : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {p : Place}
    {c : Cx} {g : Call} {w w0 : W} {M : Form} {t : Ty} 
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .look p true)
    (ctx : c = M.cx k) (start : w0 = reset w i)
    (hj : (c.f.evs.getD i default).what = .look p true)
    (gone : c.f.gone.map (·.getD i []) = some e.gone) (h : AtCore c g ρ st w0.f) (live : Live M.S g k ρ st (M.dead k i))
    (hP : FindReady c g ρ st w0.f p) (ty : ReadType c g ρ p t false) (ok : Ok c ((deepLookJ p c) w0).2)
    (noview : views g.S.D t = false)
    (okClean : Ok c ((cleanJ e.gone c) ((deepLookJ p c) w0).2).2)
    (clean : ∀ (a : Base.At) (s : St) (v : Val),
      CoreCleanRule M.S c k rest g ρ (s.sees a v) ((deepLookJ p c) w0).2 e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : CoreGuardRule c ρ e (judgeAfter c i w).f)
    (selected : CoreSelectedRule c i w ρ e)
    (edge : CoreEdgeRule M rest k i w g ρ) :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s :=
  event_look_deep_core hf he hw ctx start hj gone h live hP ty ok (deep_rule_noview_core h hP ty noview ok) okClean clean dead guard selected edge

#print axioms refs_nonnode_typed
#print axioms refs_noview_nodes
#print axioms deep_nofollow_reachable
#print axioms deep_ready_nofollow
#print axioms deep_rule_noview_core
#print axioms event_look_deep_core_noview
end Ku.Event.Revised
