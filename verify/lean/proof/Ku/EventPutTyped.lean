import Ku.EventPutLast
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
variable {S : World} {T : Objs} {v v' : Val} {t u : Ty} {w : List Sel} {l l' : List Val} {old new : Nat}
theorem set_list_fit (h : Fits S false T v t) (hs : tyAt S.D t w = some u) (hx : Fits S false T (.list l' new) u) (read : v.get w = .ok (.list l old)) (he : v.set w (.list l' new) = .ok v') : Fits S false T v' t := by
  induction w generalizing v t v' with
  | nil => simp only [tyAt, Val.set, Option.some.injEq, Got.ok.injEq] at hs he; subst hs; subst he; exact hx
  | cons s w ih =>
    simp only [tyAt] at hs
    cases h1 : tySel S.D t s with
    | none => rw [h1] at hs; simp at hs
    | some t1 =>
      rw [h1] at hs
      have one : ∀ {y : Got Val} {k : Val → Val}, v.sel s = y → (y.bind fun y => (y.set w (.list l' new)).bind fun y => .ok (k y)) = .ok v' → ∃ y', Fits S false T y' t1 ∧ v' = k y' := by
        intro y k h2 h3
        cases y with
        | bad => simp [Got.bind] at h3
        | stop => simp [Got.bind] at h3
        | ok y =>
          simp only [Got.bind] at h3
          cases h4 : y.set w (.list l' new) with
          | bad => rw [h4] at h3; simp at h3
          | stop => rw [h4] at h3; simp at h3
          | ok y' =>
            rw [h4] at h3
            simp only [Got.ok.injEq] at h3
            have yr : y.get w = .ok (.list l old) := by simpa only [Val.get,h2,Got.bind] using read
            have hn : y ≠ .none := by
              intro eq
              subst y
              cases w with
              | nil => cases yr
              | cons s r => cases s <;> simp [Val.get,Val.sel,Got.bind] at yr
            have hf := (sel_fits h h1 h2).resolve_left (fun h => hn h.1)
            exact ⟨y', ih hf hs yr h4, h3.symm⟩
      cases h with
      | none => simp [Val.set] at he
      | int => cases s <;> simp [Val.set] at he
      | junk => cases s <;> simp [Val.set] at he
      | mark => cases s <;> simp [Val.set] at he
      | lent => cases s <;> simp [Val.set] at he
      | shared => cases s <;> simp [Val.set] at he
      | slice => cases s <;> simp [Val.set] at he
      | zero => cases s <;> simp [Val.set] at he
      | code => cases s <;> simp [Val.set] at he
      | tup hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .tup (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | own hk hl h =>
        cases s with
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel] at h1; split at h1
          · simp at h1
          refine .own hk (by rw [List.length_set]; exact hl) fun m v t h2 h3 => ?_
          rcases set_get h2 with ⟨rfl, rfl⟩ | h2
          · rw [h1] at h3; cases h3; exact hy
          · exact h m v t h2 h3
        | idx n => simp [tySel] at h1
        | in_ => simp [tySel] at h1
      | arr hn h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .arr (by rw [List.length_set]; exact hn) fun v hv => ?_
          rcases List.mem_or_eq_of_mem_set hv with h2 | rfl
          · exact h v h2
          · exact hy
        | in_ => simp [tySel] at h1
      | list hn hk h =>
        cases s with
        | part n => simp [tySel] at h1
        | idx n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          simp only [tySel, Option.some.injEq] at h1; subst h1
          refine .list (by rw [List.length_set]; exact hn) (by rw [List.length_set]; exact hk) fun m v h2 h3 => ?_
          rcases set_get h3 with ⟨rfl, rfl⟩ | h3
          · exact hy
          · exact h m v h2 h3
        | in_ => simp [tySel] at h1
      | alt ht hl h =>
        have put : ∀ n y, (∀ c, _ = some c → c = t1) → Fits S false T y t1 → Fits S false T (.alt _ (List.set _ n y)) (.enum _ _) := fun n y hn hy =>
          .alt ht (by rw [List.length_set]; exact hl) (fun m v t h2 h3 => by
            rcases set_get h2 with ⟨rfl, rfl⟩ | h2
            · rw [hn t h3]; exact hy
            · exact h m v t h2 h3)
        cases s with
        | idx n => simp [tySel] at h1
        | part n =>
          obtain ⟨y, hy, rfl⟩ := one rfl he
          exact put n y (fun c h2 => by rw [part_all h1 (List.mem_of_getElem? ht)] at h2; cases h2; rfl) hy
        | in_ i n raw =>
          simp only [Val.set] at he
          split at he
          · rename_i e; subst e
            obtain ⟨y, hy, rfl⟩ := one rfl he
            simp only [tySel, ht, Option.bind] at h1
            refine put n y (fun c h2 => ?_) hy
            rw [h2] at h1; dsimp only at h1; split at h1
            · cases h1; rfl
            · simp at h1
          · rename_i hn
            cases raw with
            | none => simp at he
            | some raw =>
              have hr : raw.junk.get w = .ok (.list l old) := by
                simpa [Val.get,Val.sel,hn,Got.bind] using read
              have hh := (junk_no_list raw).get hr
              cases hh

#print axioms set_list_fit
end Ku.Event.Revised

namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem list_slot_set_whole {v v' x : Val} {w : List Sel} {l : List Val} {k : Nat}
    (read : v.get w = .ok (.list l k)) (bound : k < l.length)
    (write : v.set (w ++ [.idx k]) x = .ok v') :
    v.set w (.list (l.set k x) k) = .ok v' := by
  induction w generalizing v v' with
  | nil =>
    cases read
    simp only [List.nil_append,Val.set,Val.sel,bind,Got.bind] at write
    have hn : nth l k .outside = .ok l[k] := by simp [nth,List.getElem?_eq_getElem bound]
    rw [hn] at write
    simpa [Got.bind,Val.set] using write
  | cons s w ih =>
    obtain ⟨u,hu,hget⟩ := Got.bind_ok read
    simp only [List.cons_append] at write
    cases v <;> cases s <;> try (simp [Val.sel] at hu; done)
    case alt.in_ t l0 tag j raw =>
      by_cases he : t = tag
      · simp only [Val.sel,he,ite_true] at hu
        simp only [Val.set,Val.sel,he,ite_true,hu,bind,Got.bind] at write ⊢
        obtain ⟨u',hset,ee⟩ := Got.bind_ok write
        cases ee
        rw [ih hget hset]
      · cases raw with
        | none => simp [Val.sel,he] at hu
        | some r =>
          simp [Val.sel,he] at hu
          subst u
          have hh := (junk_no_list r).get hget
          cases hh
    all_goals
      simp only [Val.set,hu,bind,Got.bind] at write ⊢
      obtain ⟨u',hset,ee⟩ := Got.bind_ok write
      cases ee
      rw [ih hget hset]

theorem list_slot_fit {S : World} {T : Objs} {l : List Val} {k room : Nat} {t : Ty} {x : Val}
    (old : Fits S false T (.list l k) (.list room t))
    (fit : Fits S false T x t) : Fits S false T (.list (l.set k x) k) (.list room t) := by
  cases old with
  | list hl hk h =>
    refine .list (by rwa [List.length_set]) (by rwa [List.length_set]) fun m v hv he => ?_
    rcases set_get he with ⟨rfl,rfl⟩ | he
    · exact fit
    · exact h m v hv he

theorem list_slot_write_typed {S : World} {T : Objs} {st s : St} {a : Base.At}
    {l : List Val} {k room : Nat} {t : Ty} {x : Val}
    (old : Typed S T st) (mem : Mem S T st)
    (read : st.read a = .ok (.list l k)) (bound : k < l.length)
    (ty : tyAt S.D (T a.o).ty a.way = some (.list room t))
    (fit : Fits S false T x t)
    (hw : st.write {a with way := a.way ++ [.idx k],s := none} x = .ok s) :
    Typed S T s := by
  have aty : tyAt S.D (T a.o).ty (a.way ++ [.idx k]) = some t := by
    rw [tyAt_app,ty]; rfl
  have mem' := mem_write mem (fun _ => aty) (fits_relax fit) hw
  refine ⟨?_,mem'.node,fun i b hb ht => (mem'.text i b hb ht).1⟩
  obtain ⟨obj,hobj,hl,hget⟩ := read_get read
  intro i b' hb'
  have hi : i < st.objs.length := by rw [← (write_objs hw).1]; exact (List.getElem?_eq_some_iff.mp hb').1
  have hb : st.objs[i]? = some st.objs[i] := List.getElem?_eq_getElem hi
  obtain ⟨obj',ho',_,he⟩ := (write_objs hw).2 i _ hb
  rw [hb'] at ho'; cases ho'
  rcases he with ⟨_,he⟩ | ⟨rfl,_,he⟩
  · rw [he]; exact old.fits i _ hb
  · have notRootNone : obj.val ≠ .none := by
      intro he
      rw [he] at hget
      cases ha : a.way with
      | nil => simp [ha,Val.get] at hget
      | cons y ys => cases y <;> simp [ha,Val.get,Val.sel,Got.bind] at hget
    have oldRoot := (old.fits _ _ hobj).resolve_left notRootNone
    have oldList := get_fits oldRoot ty hget (by intro he; cases he)
    rw [hobj] at hb
    have eq := Option.some.inj hb
    rw [← eq] at he
    exact .inr (set_list_fit oldRoot ty (list_slot_fit oldList fit) hget (list_slot_set_whole hget bound he))

#print axioms list_slot_set_whole
#print axioms list_slot_fit
#print axioms list_slot_write_typed
end Ku.Event.Revised
