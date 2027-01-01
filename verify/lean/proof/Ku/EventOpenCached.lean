import Ku.EventOpenSingleLive
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def rootFound (c : Cx) (r : Root) : Found :=
  { at_ := [{loc := rootLoc r, w := true}], ty := rootTy c r, via := [rootLoc r] }

/-- The machine really uses the cached root for a single following step. -/
theorem cached_root_find (st : St) (ρ : Env) (r : Root) (a : Base.At) (s : Step) :
    st.find ρ (some (⟨r,[]⟩,a)) ⟨r,[s]⟩ = st.at_ ρ false a [s] := by
  simp [St.find]

/-- A named field of a cached root: use the E step proof with names=true,
then eliminate its Doomed case through the *actual* judge touch.
The only extra tag premise is the actual variant at the cached object. -/
theorem tri_find_cached_root_step {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {f : Fact} {r : Root} {s : Step} {u : Ty}
    (ht : Typ c g ρ st) (hb : Tab c g ρ st) (hc : Cov g ρ st f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (hs : stepTy g.S.D (rootTy c r, false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l)) :
    Tri c (fun w => w.f = f) (find ⟨r,[s]⟩ true)
      fun r' w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
  unfold find
  refine by_seq begun_f fun _ => by_read ?_
  change Tri c (fun w => w.f = f)
    (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s] >>= fun r' =>
      (r'.at_.forM fun l => touch l.loc) >>= fun _ => pure r')
    _
  have hstep : Tri c (fun w => w.f = f) (stepsOn ⟨r,[s]⟩ true 0 (rootFound c r) [s])
      fun r' w => w.f = f ∧ Both g ρ st a s r' u false := by
    simp only [stepsOn]
    exact tri_bind (step_on ht hb hc root hs hi (fun i n he _ => hk i n he)) fun r' =>
      tri_pure fun _ h => h
  refine tri_bind hstep fun r' => ?_
  refine tri_bind (Q := fun _ w => w.f = f ∧ OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u)
    (tri_pull (Q0 := fun _ w => w.f = f) (forM_touch.post fun _ _ h => h.1) fun h =>
      forM_touch.post fun _ _ h' => ⟨h'.1,?_⟩) fun _ =>
      tri_pure fun _ h => h
  unfold OpenKnownRead
  rw [cached_root_find]
  rcases h.resolve_left (fun ⟨l,h1,h2⟩ => h2 (ht.hot _ (h'.2 l h1))) [] with stop | ⟨a',st',same,eq,hf⟩
  · exact Or.inl stop
  · exact Or.inr ⟨a',st',same,eq,hf⟩

theorem open_known_root_step {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {s : Step} {u : Ty}
    (h : At c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (hs : stepTy g.S.D (rootTy c r,false) s = some (u,false))
    (hi : ∀ i, s = .elem i → okIdx c i)
    (hk : ∀ i n, s = .in_ i n none → ∃ l, st.read a = .ok (.alt i l))
    (ok : Ok c (there ⟨r,[s]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ (there ⟨r,[s]⟩ true c w).1 u := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[s]⟩ true)
      fun r' _ => OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u := by
    unfold there
    refine tri_bind (tri_find_cached_root_step h.typ h.tab h.cov root hs hi hk) fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[s]⟩ r' u) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

/-- The actual unprojected root has exactly the canonical Found. -/
theorem root_there_found {c : Cx} {r : Root} {w : W}
    (ok : Ok c (there ⟨r,[]⟩ false c w).2) :
    (there ⟨r,[]⟩ false c w).1 = rootFound c r := by
  have j : Tri c (fun w' => w'.f = w.f) (there ⟨r,[]⟩ false)
      fun r' _ => r' = rootFound c r := by
    unfold there
    have hf : Tri c (fun w' => w'.f = w.f) (find ⟨r,[]⟩ false)
        fun r' z => z.f = w.f ∧ r' = rootFound c r := by
      unfold find
      refine by_seq begun_f fun _ => by_read ?_
      simp only [stepsOn]
      refine by_pure ?_
      exact by_seq (forM_touch.post fun _ _ h => h.1) fun _ => tri_pure fun _ h => ⟨h,rfl⟩
    refine tri_bind hf fun r' => ?_
    have tail : Tri c (fun _ => True) (r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_)
        fun _ _ => True := reads_f (F := fun _ => True) fun _ _ _ _ => trivial
    have tail0 : Tri c (fun _ => True)
        ((r'.at_.forM fun l => do usableAt l.loc; act l .read r'.by_) >>= fun _ => pure r')
        (fun _ _ => True) := by_seq tail fun _ => tri_pure fun _ _ => trivial
    exact (tri_pull (P := fun _ => True) (p := r' = rootFound c r) tail0
      (fun h => by_seq tail fun _ => tri_pure fun _ _ => h)).pre fun _ h => ⟨trivial,h.2⟩
  exact j.spec w rfl ok

/-- An actual singleton discriminator in Cov determines the cached tag,
not merely some tag in the datatype. -/
theorem cached_single_tag {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {p : Place} {a : Base.At} {i : Nat} {v : List Loc}
    (h : At c g ρ st w.f)
    (fact : w.f.asked = some (p,[i],v))
    (cache : st.asked = some (p,a)) : ∃ l, st.read a = .ok (.alt i l) := by
  have ha := h.cov.asked
  rw [fact] at ha
  obtain ⟨b,hb,_,tag⟩ := ha
  rw [cache] at hb
  cases hb
  obtain ⟨j,l,read,mem⟩ := tag (by simp)
  have eq : j = i := by simpa using mem
  subst j
  exact ⟨l,read⟩

/-- For a named variant field of a cached unprojected root, the tag
premise of E is derived from the actual singleton Asked fact. -/
theorem open_known_root_variant {c : Cx} {g : Call} {ρ : Env} {st : St}
    {a : Base.At} {w : W} {r : Root} {i n : Nat} {v : List Loc} {u : Ty}
    (h : At c g ρ st w.f)
    (root : Found' g ρ st a (rootFound c r) (rootTy c r) false)
    (hs : stepTy g.S.D (rootTy c r,false) (.in_ i n none) = some (u,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[i],v))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (ok : Ok c (there ⟨r,[.in_ i n none]⟩ true c w).2) :
    OpenKnownRead g ρ st ⟨r,[]⟩ a ⟨r,[.in_ i n none]⟩
      (there ⟨r,[.in_ i n none]⟩ true c w).1 u := by
  refine open_known_root_step h root hs (by simp) ?_ ok
  intro j m eq
  cases eq
  exact cached_single_tag h fact cache

/-- The singleton root loan in Asked determines the object number.
The remaining root-cache shape is deliberately a separate invariant. -/
theorem cached_root_object {c : Cx} {g : Call} {ρ : Env} {st : St}
    {w : W} {r : Root} {a : Base.At} {tags : List Nat}
    (h : At c g ρ st w.f)
    (fact : w.f.asked = some (⟨r,[]⟩,tags,[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a)) :
    (match r with | .var x => ρ.lookup x = some a.o | .glob n => a.o = n) := by
  have ha := h.cov.asked
  rw [fact] at ha
  obtain ⟨b,hb,⟨l,mem,_,way⟩,_⟩ := ha
  rw [cache] at hb
  cases hb
  have loc : l.loc = rootLoc r := by simpa using mem
  obtain ⟨k,t,s,origin,eq,_,_,_,_⟩ := way
  rw [loc] at origin
  cases r with
  | var x => exact eq ▸ origin.1
  | glob n => exact eq ▸ origin.1

/-- A root-shaped cached question agrees with the actual root read.
No equality between the cache and its read is assumed. -/
theorem open_start_ready_cached_root {pr : Prog} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {w : W} {r : Root} {a : Base.At} {tags : List Nat} {t : Ty}
    (h : At c g ρ st w.f)
    (ty : ReadType c g ρ ⟨r,[]⟩ t false)
    (ok : Ok c (there ⟨r,[]⟩ false c w).2)
    (fact : w.f.asked = some (⟨r,[]⟩,tags,[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none) :
    OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false c w).1 t false := by
  have obj := cached_root_object h fact cache
  have place : st.place ρ ⟨r,[]⟩ = .ok (a,st) := by
    obtain ⟨o,way,s,since⟩ := a
    obtain ⟨rfl,rfl,rfl⟩ := shape
    cases r with
    | var x => simp [St.place,Env.obj,obj,St.at_,bind,Got.bind]
    | glob n =>
      change o = n at obj
      subst n
      rfl
  have known : st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,st) := by
    simp [knownE,cache,St.find,St.at_]
  obtain ⟨hr,hp,hi⟩ := ty
  obtain ⟨_,found⟩ := (tri_there h.tab h.typ hr hp hi).spec w h.cov ok
  rcases found with stop | ⟨a',s,same,read,fnd⟩
  · rw [place] at stop
    cases stop
  · rw [place] at read
    cases read
    exact Or.inr ⟨a,st,same,known,fnd,open_right_place place⟩

theorem tri_there_asked {c : Cx} {p : Place} {m : Option (Place × List Nat × List Loc)} :
    Tri c (fun w => w.f.asked = m) (there p false) fun _ w => w.f.asked = m := by
  have findKeep : Tri c (fun w => w.f.asked = m) (find p false) fun _ w => w.f.asked = m :=
    tri_fix (F := fun f => f.asked = m) (find_f (f := default)) fun f h =>
      find_f.post (fun _ w hw => by rwa [hw])
  unfold there
  refine by_seq findKeep fun r => ?_
  refine by_seq ((tri_forM (c := c) (P := fun w => w.f.asked = m) (Z := fun _ => True) (l := r.at_)
    (fun q _ => by_seq (usableAt_f (F := fun f => f.asked = m)) fun _ => ?_)).post fun _ _ h => h.1)
    fun _ => tri_pure fun _ h => h
  have h : Tri c (fun w => w.f.asked = m) (act q .read r.by_) fun _ w => w.f.asked = m := by
    apply (tri_act (c := c) (how := .read) (a := q) (by_ := r.by_)
      (F := fun f => f.asked = m) (G := fun f => f.asked = m))
    intro now f hf
    simp [Cx.actOn,hf]
  exact h.post fun _ _ h => ⟨h,trivial⟩

theorem open_named_num_part_ok {c : Cx} {w : W} {p : Place} {lo hi : Int}
    (ok : Ok c (part (.num (.cut lo hi (.at_ p))) true c w).2) :
    Ok c (there p true c w).2 := by
  have eq : (part (.num (.cut lo hi (.at_ p))) true c w).2 = (there p true c w).2 := by
    unfold part
    simp [discard,Functor.mapConst,StateT.map,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
    cases there p true c w <;> rfl
  rwa [eq] at ok

/-- Both narrow cached-read conditions of the single numeric variant
event now follow from the actual Asked fact and the root-cache shape.
The remaining assignment/cleanup contracts are independent. -/
theorem cached_variant_preconditions {M : Form} {pr : Prog} {k i : Nat}
    {ρ : Env} {st : St} {g : Call} {w : W} {r : Root} {a : Base.At}
    {tag field : Nat} {source : Ty} {lo hi : Int}
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (ty : ReadType (M.cx k) g ρ ⟨r,[]⟩ (rootTy (M.cx k) r) false)
    (fieldTy : stepTy g.S.D (rootTy (M.cx k) r,false) (.in_ tag field none) = some (source,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[tag],[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩
      (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2) :
    OpenStartReady pr g k ρ st ⟨r,[]⟩ (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 (rootTy (M.cx k) r) false ∧
      ∀ b s, st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (b,s) →
        OpenKnownRead g ρ s ⟨r,[]⟩ b ⟨r,[.in_ tag field none]⟩
          (there ⟨r,[.in_ tag field none]⟩ true (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2).1 source := by
  have h0 : At (M.cx k) g ρ st (reset w i).f := h.toAt
  have start := open_start_ready_cached_root (pr := pr) (k := k) h0 ty okThere fact cache shape
  refine ⟨start,?_⟩
  intro b s read
  have known : st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,st) := by
    simp [knownE,cache,St.find,St.at_]
  rw [known] at read
  cases read
  have after := open_start_more_live (w := reset w i) h live ty okThere start
  rw [known] at after
  obtain ⟨ha,_,found,_⟩ := after
  have hr : (there ⟨r,[]⟩ false (M.cx k) (reset w i)).1 = rootFound (M.cx k) r := root_there_found okThere
  rw [hr] at found
  rcases found with root | impossible
  · have asked := (tri_there_asked (c := M.cx k) (p := ⟨r,[]⟩) (m := some (⟨r,[]⟩,[tag],[rootLoc r]))).spec
        (reset w i) fact okThere
    exact open_known_root_variant ha.toAt root fieldTy asked cache (open_named_num_part_ok (lo := lo) (hi := hi) okPart)
  · exact False.elim (by simp at impossible)

theorem event_open_cached_variant_num_live {M : Form} {pr : Prog} {rest : Rest} {n k i x : Nat}
    {fn : Fun} {e : Ev} {ρ : Env} {st : St} {g : Call} {w : W}
    {r : Root} {a : Base.At} {tag field : Nat} {lo hi : Int} {source : Ty}
    (hf : pr.funs[k]? = some fn) (he : fn.evs[i]? = some e)
    (hw : e.what = .open_ ⟨r,[]⟩ [(x,.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))] false)
    (hj : ((M.cx k).f.evs.getD i default).what = .open_ ⟨r,[]⟩ [(x,.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))] false)
    (gone : (M.cx k).f.gone.map (·.getD i []) = some e.gone)
    (h : AtMore (M.cx k) g ρ st w.f) (live : Live M.S g k ρ st (M.dead k i))
    (world : g.S.ty k x = handTy (M.cx k) x)
    (scalar : (g.S.ty k x).int = true ∨ g.S.ty k x = .bool)
    (plain : marky (M.cx k).D ((M.cx k).f.types.getD x .void) = false)
    (type : ReadType (M.cx k) g ρ ⟨r,[]⟩ (rootTy (M.cx k) r) false)
    (fieldTy : stepTy g.S.D (rootTy (M.cx k) r,false) (.in_ tag field none) = some (source,false))
    (fact : w.f.asked = some (⟨r,[]⟩,[tag],[rootLoc r]))
    (cache : st.asked = some (⟨r,[]⟩,a))
    (shape : a.way = [] ∧ a.s = none ∧ a.since = none)
    (okThere : Ok (M.cx k) (there ⟨r,[]⟩ false (M.cx k) (reset w i)).2)
    (numTy : source.int = true)
    (okPart : Ok (M.cx k) (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩ (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2)
    (assign : ∀ a s v s', st.find ρ (knownE st ⟨r,[]⟩) ⟨r,[]⟩ = .ok (a,s) →
      (Part.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩))).make s ρ (some (⟨r,[]⟩,a)) = .ok (v,s') →
      AssignDeadRule (M.cx k) g k ρ s' (openSinglePart (M.cx k) (reset w i) ⟨r,[]⟩ (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))).2
        x v {} (M.dead k i))
    (okGets : Ok (M.cx k) (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))))
    (okClean : Ok (M.cx k) (cleanJ e.gone (M.cx k) (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩))))).2)
    (clean : ∀ g' s ρ', MoreCleanRule M.S (M.cx k) k rest g' ρ' s
      (openSingleStored (M.cx k) (reset w i) ⟨r,[]⟩ x (.num (.cut lo hi (.at_ ⟨r,[.in_ tag field none]⟩)))) e.gone (M.dead k i))
    (dead : DeadEdges M k e (M.dead k i))
    (guard : ∀ ρ', GuardRule (M.cx k) ρ' e (judgeAfter (M.cx k) i w).f)
    (selected : ∀ ρ', SelectedRule (M.cx k) i w ρ' e)
    (edge : ∀ ρ', MoreEdgeRule M rest k i w g ρ') :
    Safe (step pr rest n (.ev k i ρ) st) fun (v,s) => M.Ret k g v s := by
  obtain ⟨start,known⟩ := cached_variant_preconditions (pr := pr) (lo := lo) (hi := hi)
    h live type fieldTy fact cache shape okThere okPart
  exact event_open_single_num_live hf he hw hj gone h live world scalar plain type
    okThere start known numTy okPart assign okGets okClean clean dead guard selected edge

#print axioms cached_root_find
#print axioms tri_find_cached_root_step
#print axioms open_known_root_step
#print axioms root_there_found
#print axioms cached_single_tag
#print axioms open_known_root_variant
#print axioms cached_root_object
#print axioms open_start_ready_cached_root
#print axioms tri_there_asked
#print axioms open_named_num_part_ok
#print axioms cached_variant_preconditions
#print axioms event_open_cached_variant_num_live
end Ku.Event.Revised
