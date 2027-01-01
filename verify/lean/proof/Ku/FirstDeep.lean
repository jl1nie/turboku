import Ku.FirstEnds
import Ku.EventPastDeepClosure

/-! # `look`, all the way: what the references lead to that lie there, in an accepted program

For what leads to something that leads no further (`onwards` is false): a text, a slice of numbers, a struct with such in it. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event Ku.Event.Revised
set_option autoImplicit true

/-- Each reference in a value that is no node's has a type that is somewhere in the value's. -/
theorem refs_typed {S : World} {H : Bool} {T : Objs} {v : Val} {t : Ty} {r : Ref} (h : Fits S H T v t) (hr : r ∈ refs v) (hn : r.node = false) :
    ∃ u0, (∀ p d, S.D.some_ p d t = false → p u0 = false) ∧ ((∃ u m, u0 = .slice u m ∧ r.s.isSome) ∨ (∃ u m, u0 = .lent u m ∧ r.s = none) ∨ ∃ u, u0 = .ptr u) ∧
      Fits S H T (.ref r.o r.way r.w r.s r.born false) u0 := by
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
  | lent h1 h2 h3 h4 =>
    rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]
    exact ⟨_, fun p d hp => (some_false hp).1, .inr (.inl ⟨_, _, rfl, rfl⟩), .lent h1 h2 h3 h4⟩
  | raw h1 h2 nb =>
    rw [refs_ref (by simp)] at hr; rw [List.mem_singleton.mp hr]
    exact ⟨_, fun p d hp => (some_false hp).1, .inr (.inr ⟨_, rfl⟩), .raw h1 h2 nb⟩
  | shared =>
    rw [refs_ref (by simp)] at hr
    rw [List.mem_singleton.mp hr] at hn
    cases hn
  | @slice o w n t m wr s b h1 h2 h3 h4 =>
    by_cases e : o = 0 ∧ w = [] ∧ s = (0,0)
    · obtain ⟨rfl,rfl,rfl⟩ := e
      simp [refs] at hr
    · rw [refs_ref (by rintro ⟨e1,e2,e3⟩; exact e ⟨e1,e2,by injection e3⟩)] at hr; rw [List.mem_singleton.mp hr]
      exact ⟨_, fun p d hp => (some_false hp).1, .inl ⟨_, _, rfl, rfl⟩, .slice h1 h2 h3 h4⟩
  | _ => simp [refs] at hr

/-- What lies where such a one leads, and that it is of the type that it says. -/
theorem read_lent {S : World} {T : Objs} {st : St} {o b : Nat} {w : List Sel} {wr m : Bool} {t : Ty} (typed : ∀ i b, st.objs[i]? = some b → b.val = .none ∨ Fits S false T b.val (T i).ty)
    (fit : Fits S false T (.ref o w wr none b false) (.lent t m)) (there : There st ⟨o,w,wr,none,b,false⟩) : ∃ v, st.read {o := o,way := w} = .ok v ∧ v ≠ .none ∧ Fits S false T v t := by
  obtain ⟨v,hv,hn,_⟩ := there _ .here
  refine ⟨v,hv,hn,?_⟩
  cases fit with
  | lent h1 h2 h3 h4 =>
    obtain ⟨x,hx,_,hg⟩ := read_get hv
    rcases typed _ _ hx with e | e
    · rw [e] at hg
      cases w with
      | nil => cases hg; exact absurd rfl hn
      | cons s w => simp [Val.get,Val.sel,Got.bind] at hg
    · exact get_fits e h2 hg hn

theorem read_slice {S : World} {T : Objs} {st : St} {o b i n j : Nat} {w : List Sel} {wr m : Bool} {t : Ty} (typed : ∀ i b, st.objs[i]? = some b → b.val = .none ∨ Fits S false T b.val (T i).ty)
    (fit : Fits S false T (.ref o w wr (some (i,n)) b false) (.slice t m)) (there : There st ⟨o,w,wr,some (i,n),b,false⟩) (hj : j < n) :
    ∃ v, st.read {o := o,way := w ++ [.idx (i+j)]} = .ok v ∧ v ≠ .none ∧ Fits S false T v t := by
  obtain ⟨v,hv,hn,each⟩ := there _ .here
  obtain ⟨y,hy,ny⟩ := each i n rfl j hj
  obtain ⟨x,hx,hl,hg⟩ := read_get hv
  have got : x.val.get (w ++ [.idx (i+j)]) = .ok y := by
    rw [get_app,hg]; simp [Got.bind,Val.get,hy]
  refine ⟨y,?_,ny,?_⟩
  · simp only [St.read,St.obj,bind,hx,hl,ite_true,Got.bind]; exact got
  · cases fit with
    | slice h1 h2 h3 h4 =>
      have ty : tyAt S.D (T o).ty (w ++ [.idx (i+j)]) = some t := by
        rw [tyAt_app']; rcases h2 with h2 | h2 <;> rw [h2] <;> rfl
      rcases typed _ _ hx with e | e
      · rw [e] at hg
        cases w with
        | nil => cases hg; exact absurd rfl hn
        | cons s w => simp [Val.get,Val.sel,Got.bind] at hg
      · exact get_fits e ty got ny
    | zero => omega

/-- It leads to something from where it goes on, or nobody knows to what. -/
def goesOn (D : Defs) : Ty → Bool | .slice u _ | .lent u _ => views D u | .ptr _ | .clo .. => true | _ => false
/-- What this leads to leads no further. -/
def once (D : Defs) (t : Ty) : Bool := !D.some_ (goesOn D) Defs.deep t

/-- Of a value on the way: it leads nowhere, or where it leads something is that leads nowhere. -/
def Fol (S : World) (T : Objs) (st : St) (v : Val) : Prop := TypedNoFollow S T v ∨
  (∃ t d, Fits S false T v t ∧ S.D.some_ (goesOn S.D) d t = false) ∧ ∀ r ∈ refs v, r.node = false → There st r

theorem fol_reach {S : World} {T : Objs} {st : St} {l : List Val} (typed : ∀ i b, st.objs[i]? = some b → b.val = .none ∨ Fits S false T b.val (T i).ty)
    (h : ∀ v ∈ l, Fol S T st v) {v : Val} (hv : DeepFrom st l v) : Fol S T st v := by
  induction hv with
  | root hm => exact h _ hm
  | @tup l v hv hm ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr⟩
    · exact .inl (deep_nofollow_reachable (st := st) (l := [.tup l]) (by intro u hu; cases List.mem_singleton.mp hu; exact ih) (.tup (.root (by simp)) hm))
    · refine .inr ⟨?_,fun r h => hr r (by simp only [refs]; exact refsL_mem.mpr ⟨v,hm,h⟩)⟩
      cases hfit with
      | tup hlen hfit =>
        obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        have ht' := List.getElem?_eq_getElem (hlen ▸ hlt)
        exact ⟨_,_,hfit n _ _ hn ht',(some_false ht).2 _ (List.mem_of_getElem? ht')⟩
      | arr _ hfit => exact ⟨_,_,hfit _ hm,(some_false ht).2 _ (by simp [Defs.inside])⟩
  | @alt k l v hv hm ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr⟩
    · exact .inl (deep_nofollow_reachable (st := st) (l := [.alt k l]) (by intro u hu; cases List.mem_singleton.mp hu; exact ih) (.alt (t := k) (.root (List.mem_singleton.mpr rfl)) hm))
    · refine .inr ⟨?_,fun r h => hr r (by simp only [refs]; exact refsL_mem.mpr ⟨v,hm,h⟩)⟩
      cases hfit with
      | alt h0 hlen hfit =>
        obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        have ht' := List.getElem?_eq_getElem (hlen ▸ hlt)
        exact ⟨_,_,hfit n _ _ hn ht',(some_false ht).2 _ (in_variant h0 (List.mem_of_getElem? ht'))⟩
  | @own k l v hv hm ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr⟩
    · exact .inl (deep_nofollow_reachable (st := st) (l := [.own k l]) (by intro u hu; cases List.mem_singleton.mp hu; exact ih) (.own (k := k) (.root (List.mem_singleton.mpr rfl)) hm))
    · refine .inr ⟨?_,fun r h => hr r (by simp only [refs]; exact refsL_mem.mpr ⟨v,hm,h⟩)⟩
      cases hfit with
      | own _ hlen hfit =>
        obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        have ht' := List.getElem?_eq_getElem (hlen ▸ hlt)
        exact ⟨_,_,hfit n _ _ hn ht',(some_false ht).2 _ (List.mem_of_getElem? ht')⟩
  | @list l k v hv hm ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr⟩
    · exact .inl (deep_nofollow_reachable (st := st) (l := [.list l k]) (by intro u hu; cases List.mem_singleton.mp hu; exact ih) (.list (.root (by simp)) hm))
    · refine .inr ⟨?_,fun r h => hr r (by simp only [refs]; exact refsL_mem.mpr ⟨v,List.mem_of_mem_take hm,h⟩)⟩
      cases hfit with
      | list hlen hk hfit =>
        obtain ⟨n,hn⟩ := List.getElem?_of_mem hm
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        rw [List.length_take] at hlt
        have hnk : n < _ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left ..)
        rw [List.getElem?_take,ite_eq_left hnk] at hn
        exact ⟨_,_,hfit n _ (.inr (.inl hnk)) hn,(some_false ht).2 _ (by simp [Defs.inside])⟩
  | @lent o w wr b v hv hr ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr'⟩
    · exact (nofollow_lent_false ih.2).elim
    · have there := hr' ⟨o,w,wr,none,b,false⟩ (by rw [refs_ref (by simp)]; simp) rfl
      have g := (some_false ht).1
      cases hfit with
      | lent h1 h2 h3 h4 =>
        obtain ⟨u,hu,_,fu⟩ := read_lent typed (.lent h1 h2 h3 h4) there
        rw [hr] at hu; cases hu
        exact .inl ⟨⟨_,fu⟩,refs_noview_nodes fu g⟩
      | raw => cases g
  | @slice o w wr i k b j v hv hj hr ih =>
    rcases ih with ih | ⟨⟨t,d,hfit,ht⟩,hr'⟩
    · exact (nofollow_slice_false ih.2 hj).elim
    · have there := hr' ⟨o,w,wr,some (i,k),b,false⟩ (by rw [refs_ref (by intro e; have z := Prod.mk.inj (Option.some.inj e.2.2); omega)]; simp) rfl
      have g := (some_false ht).1
      cases hfit with
      | slice h1 h2 h3 h4 =>
        obtain ⟨u,hu,_,fu⟩ := read_slice typed (.slice h1 h2 h3 h4) there hj
        rw [hr] at hu; cases hu
        exact .inl ⟨⟨_,fu⟩,refs_noview_nodes fu g⟩
      | zero => omega

theorem deep_ready_once {S : World} {T : Objs} {st : St} {v : Val} {t : Ty} (typed : ∀ i b, st.objs[i]? = some b → b.val = .none ∨ Fits S false T b.val (T i).ty)
    (hf : Fits S false T v t) (ho : once S.D t = true) (hr : ∀ r ∈ refs v, r.node = false → There st r) : DeepReady st [v] := by
  have h : ∀ u ∈ [v], Fol S T st u := by intro u hu; cases List.mem_singleton.mp hu; exact .inr ⟨⟨t,_,hf,(Bool.not_eq_true' _).mp ho⟩,hr⟩
  have typ : ∀ {u}, DeepFrom st [v] u → ∃ t, Fits S false T u t := fun hu => by
    rcases fol_reach typed h hu with h | ⟨⟨t,_,h,_⟩,_⟩
    · exact h.1
    · exact ⟨t,h⟩
  refine ⟨fun u hu => ?_,fun o w wr b hu => ?_,fun o w wr b i k hu j hj => ?_⟩
  · obtain ⟨t,h⟩ := typ hu; exact h.some
  · rcases fol_reach typed h hu with h | ⟨⟨t,_,fit,ht⟩,h⟩
    · exact (nofollow_lent_false h.2).elim
    · have there := h ⟨o,w,wr,none,b,false⟩ (by rw [refs_ref (by simp)]; simp) rfl
      have g := (some_false ht).1
      cases fit with
      | lent h1 h2 h3 h4 => obtain ⟨u,hu,_⟩ := read_lent typed (.lent h1 h2 h3 h4) there; exact ⟨u,hu⟩
      | raw => cases g
  · rcases fol_reach typed h hu with h | ⟨⟨t,_,fit,ht⟩,h⟩
    · exact (nofollow_slice_false h.2 hj).elim
    · have there := h ⟨o,w,wr,some (i,k),b,false⟩ (by rw [refs_ref (by intro e; have z := Prod.mk.inj (Option.some.inj e.2.2); omega)]; simp) rfl
      cases fit with
      | slice h1 h2 h3 h4 => obtain ⟨u,hu,_⟩ := read_slice typed (.slice h1 h2 h3 h4) there hj; exact ⟨u,hu⟩
      | zero => omega

/-! ## The judge has looked there -/
section
variable {c : Cx} {g : Call} {k : Nat} {ρ : Env} {st : St} {f : Fact}

/-- What lies where this loan leads, all of it leads to something that is there. -/
theorem tri_deepOne_there {r : Found} {a : Loan} {o : Nat} {way : List Sel} {b : Obj} {v : Val} (ht : TypCore c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true)
    (old : f.old = false) (views_ : views c.D r.ty = true) (hw : Way g ρ a false o way) (ho : st.objs[o]? = some b) (hl : b.live = true) (hg : b.val.get way = .ok v)
    (hn : b.arena.isSome = true → ∀ k ∈ refs b.val, There st k) :
    Tri c (fun w => w.f = f) (deepOne r a) fun _ w => w.f = f ∧ ∀ k ∈ refs v, There st k := by
  unfold deepOne
  refine by_look' (views c.D r.ty) (fun _ => rfl) ?_
  rw [ite_eq_left views_]
  refine tri_bind (tri_inLoc_deferred ht hb hc ⟨a,rfl,hw⟩ ho hl hg hn) fun pair => ?_
  obtain ⟨lo,codes⟩ := pair
  have tail : Tri c (fun w => w.f = f)
      (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo : J Unit)
      fun _ w => w.f = f := by
    refine by_look' (onwards c.D r.ty) (fun _ => rfl) ?_
    refine tri_ite (fun _ => ?_) (fun _ => tri_pure fun _ h => h)
    refine tri_bind (show Tri c (fun w => w.f = f) places (fun _ w => w.f = f) from ⟨fun _ h => h,fun _ h _ => h⟩) fun n => ?_
    exact by_seq tri_aheadAll_f fun _ => tri_pure fun _ h => h
  let V : Prop := (∀ x, DeepLoc f lo (.var x) → (f.vs.getD x {}).has = .full) ∧
    ∀ l, DeepLoc f lo l → (∀ x, l ≠ .var x) → Seen c l ∧ PastRecorded c f l
  have both : Tri c (fun w => w.f = f) (deepAndVisit lo >>= fun _ => (do if ← ofD fun D => onwards D r.ty then discard <| aheadAll (← places) lo))
      fun _ w => w.f = f ∧ V := by
    refine tri_bind tri_deep_closed_recorded fun _ => ?_
    exact tri_pull (p := V) tail fun h => tail.post fun _ _ hw => ⟨hw,h⟩
  have final := tri_pull (p := ∀ k ∈ refs v, ∃ l ∈ lo, Tells g ρ l k ∧ (OutRenewReady st f a.loc k → g.hot l.loc ∨ Firm g k → There st k)) both fun told => both.post fun _ w h =>
    (⟨h.1,fun k hk => by
      obtain ⟨l,hl,tl,hh⟩ := told k hk
      refine hh (out_ready_before_reset old) (.inl (ht.hot _ ?_))
      by_cases e : ∃ x, l.loc = .var x
      · obtain ⟨x,e⟩ := e
        obtain ⟨⟨k0,_,_,h1,_⟩,_⟩ := tl
        rw [e] at h1
        left
        rw [e]; show c.f.mine.getD x true = true
        rw [← ht.mine x]; exact solo x _ h1.1
      · exact (h.2.2 _ (.root hl) fun x e' => e ⟨x,e'⟩).1⟩ : w.f = f ∧ ∀ k ∈ refs v, There st k)
  simpa only [deepAndVisit,bind_assoc,pure_bind] using final

theorem deep_rule_once {w : W} {p : Place} {t : Ty} (h : AtCore c g ρ st w.f) (solo : ∀ x o, ρ.lookup x = some o → g.mine x = true) (old : w.f.old = false)
    (ty : ReadType c g ρ p t false) (views_ : views c.D t = true) (on : once c.D t = true) (ok : Ok c ((deepLookJ p c) w).2) : DeepRule st ρ p := by
  let r := (Ku.Judge.there p false c w).1
  let w' := (Ku.Judge.there p false c w).2
  have ht : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f := tri_deepTail_f
  have ok' : Ok c w' := ht.mono w' ok
  obtain ⟨hr,hty,hi⟩ := ty
  have hP : FindReady c g ρ st w.f p := .before_reset old
  obtain ⟨cov,hfind⟩ := there_ready h.tab h.typ hr hty hi hP h.cov ok'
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
      obtain ⟨b,hb,hl,hg⟩ := read_get hv'
      obtain ⟨q,hq,way⟩ := hh.loan
      have less := there_less ok'
      have at' := h.same same
      have run : Tri c (fun z => z.f = w'.f) (deepTail r) fun _ z => z.f = w'.f ∧ ∀ a ∈ r.at_, a = q → ∀ k ∈ refs v', There s' k := by
        rw [deepTail_forM]
        refine tri_forM fun a _ => ?_
        by_cases e : a = q
        · subst e
          exact (tri_deepOne_there at'.typ at'.tab (same.cov cov) solo (less.rest.2.1.trans old) (by rw [hh.ty]; exact views_) way hb hl hg (hh.good b hb)).post fun _ _ h => ⟨h.1,fun _ => h.2⟩
        · exact (tri_deepOne_recorded (f := w'.f) (r := r) (a := a)).post fun _ _ h => ⟨h.1,fun e' => absurd e' e⟩
      have all := (run.spec w' rfl ok).2 q hq rfl
      exact deep_ready_once at'.typ.typed.fits hfit (by rw [h.typ.D]; exact on) fun r hr _ => all r hr
    · cases hfalse
end

section
variable {p : Loaded} {C : Cert} {G : Calls}

/-- All the way, where that is one step. -/
def deepFit (p : Loaded) (C : Cert) (k i : Nat) (q : Place) : Bool := fits p C k i q &&
  (match tyOf (cx p C k) q with | some (t,false) => views (cx p C k).D t && once (cx p C k).D t | _ => false) && leaves p C k i ((deepLookJ q (cx p C k)) (start C k i)).2

def seeFit (p : Loaded) (C : Cert) (k i : Nat) (q : Place) (deep : Bool) : Bool := lookFit p C k i q deep || deep && deepFit p C k i q

theorem see_sites (a : accepts p C = true) (clean : CleanOk p C G) (near : ∀ k g ρ, G.entry k g ρ → NearOk (cx p C k) g ρ)
    (way : ∀ k i, Reached p C k i → (∀ q, (mev p C k i).what ≠ .tag q) → wayOk p C k i = true)
    (fit : ∀ k i, Reached p C k i → ∀ q deep, (mev p C k i).what = .look q deep → seeFit p C k i q deep = true) :
    EventSites (B p C G) (pr p C) .look (LookSite (B p C G) (pr p C)) := sites_of a fun rest k i ρ st g h hn => by
  obtain ⟨q,deep,hw⟩ : ∃ q deep, (mev p C k i).what = .look q deep := by
    revert hn; generalize (mev p C k i).what = d; intro hn; cases d <;> first | (cases hn; done) | exact ⟨_,_,rfl⟩
  have f := fit k i h.r q deep hw
  have w := way k i h.r (by simp [hw])
  simp only [seeFit,Bool.or_eq_true,Bool.and_eq_true] at f
  rcases f with f | ⟨rfl,f⟩
  · exact ⟨_,look_site a clean h w hw f⟩
  · simp only [deepFit,Bool.and_eq_true] at f
    obtain ⟨⟨f1,f2⟩,l⟩ := f
    have l := leaves_ok l
    have old : (fact C k i).old = false := by simp only [fits,Bool.and_eq_true,Bool.not_eq_true'] at f1; exact f1.1
    obtain ⟨ready,t,d,e,ty⟩ := h.place f1
    rw [e] at f2
    cases d with
    | true => cases f2
    | false =>
      simp only [Bool.and_eq_true] at f2
      exact ⟨_,⟨.lookDeep { toSiteOn := h.on a w, p := q, t, b := false, hw, hj := hw, hP := ready, ty, ok := l.1
                            ready := deep_rule_once h.core (near k g ρ h.ent).solo old ty f2.1 f2.2 l.1, okClean := l.2
                            clean := fun _ _ _ => clean rest h.ih h.also k i ρ _ g _ h.r h.ent }⟩⟩
end
end Ku.First
