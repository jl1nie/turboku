import Ku.Kept
import Ku.Lend
import Ku.NumLink
namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover

def bareVar (c : Cx) (x : Nat) : Found :=
  { at_ := [{loc := .var x,w := true}], ty := c.f.types.getD x .void, via := [.var x] }

theorem there_bare (c : Cx) (w : W) (x : Nat) :
    ((there ⟨.var x,[]⟩ false c) w).1 = bareVar c x := by
  unfold there find begun stepsOn
  simp [bind, ReaderT.bind, StateT.bind, read, pure, rootLoc, rootTy]
  simp [ReaderT.pure, StateT.pure, readThe, MonadReaderOf.read, ReaderT.read, bareVar, pure]
  generalize h0 : ((touch (.var x) >>= fun _ => (ReaderT.pure PUnit.unit : J PUnit)) c w) = v
  obtain ⟨_,w'⟩ := v
  simp only
  split <;> rfl

theorem plain_no_refs {S : World} {T : Objs} {v : Val} {t : Ty}
    (h : Fits S false T v t) (hv : views S.D t = false) (hs : shares S.D t = false) :
    refs v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨u0,hp,hh⟩ := refs_typed h hr
  rcases hh with ⟨u,m,h | h | h⟩ | ⟨⟨u,h⟩,_,_,_⟩
  · subst u0
    have hh := hp (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv
    cases hh
  · subst u0
    have hh := hp (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv
    cases hh
  · subst u0
    have hh := hp (fun | .slice .. | .lent .. | .ptr _ | .clo .. => true | _ => false) Defs.deep hv
    cases hh
  · subst u0
    have hh := hp (fun | .ref _ => true | _ => false) Defs.deep hs
    cases hh

theorem plain_no_codes {S : World} {T : Objs} {v : Val} {t : Ty}
    (h : Fits S false T v t) (hf : fns S.D t = false) :
    codesOf v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  obtain ⟨u0,hp,a,r,hh⟩ := codes_typed h hk
  rcases hh with ⟨h,_⟩ | h <;> subst u0
  all_goals
    have hh := hp (fun | .fn .. | .clo .. => true | _ => false) Defs.deep hf
    cases hh

theorem some_more_event {D : Defs} {p : Ty → Bool} :
    ∀ {d t}, D.some_ p d t = false → D.some_ p (d+1) t = false := by
  intro d
  induction d with
  | zero => intro t h; simp [Defs.some_] at h
  | succ d ih =>
    intro t h
    rw [Defs.some_] at h ⊢
    simp only [Bool.or_eq_false_iff,List.any_eq_false] at h ⊢
    exact ⟨h.1,fun u hu => by simpa using ih (by simpa using h.2 u hu)⟩

theorem own_in_event {D : Defs} {t u : Ty} (h : D.own t = false)
    (hu : u ∈ D.inside t) : D.own u = false := by
  have h : D.some_ D.isOwn (59+1) t = false := h
  rw [Defs.some_] at h
  simp only [Bool.or_eq_false_iff,List.any_eq_false] at h
  exact some_more_event (by simpa using h.2 u hu)

theorem own_is_event {D : Defs} {t : Ty} (h : D.own t = false) : D.isOwn t = false :=
  (some_false (d := Defs.deep) h).1

theorem ownedL_nil_event {l : List Val} (h : ∀ v ∈ l, v.owned = []) :
    ownedL l = [] := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [ownedL,h v (List.mem_cons_self ..),ih fun v hv => h v (List.mem_cons_of_mem _ hv)]; rfl

theorem plain_no_owned {S : World} {T : Objs} {v : Val} {t : Ty}
    {H : Bool} (h : Fits S H T v t) (ho : S.D.own t = false) : v.owned = [] := by
  induction h with
  | none | int | junk | lent | shared | slice | zero | raw | code => rfl
  | own h => have := own_is_event ho; rw [h.2] at this; simp at this
  | mark h =>
    have := own_is_event ho
    simp only [Mean.isMark] at h
    split at h
    · rename_i e; simp only [Defs.isOwn] at this; simp only [this] at e; simp at e
    · simp at h
  | tup hl h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have h' := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn h' (own_in_event ho (List.mem_of_getElem? h'))
  | arr _ h ih => exact ownedL_nil_event fun v hv => ih v hv (own_in_event ho (List.mem_singleton.mpr rfl))
  | list _ hk h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    by_cases e : v = .none
    · subst e; rfl
    · exact ih n v (.inl e) hn (own_in_event ho (List.mem_singleton.mpr rfl))
  | alt ht hl h ih =>
    refine ownedL_nil_event fun v hv => ?_
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hv
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have h' := List.getElem?_eq_getElem (hl ▸ hlt)
    exact ih n v _ hn h' (own_in_event ho (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? ht,List.mem_of_getElem? h'⟩))

end Ku.Event
