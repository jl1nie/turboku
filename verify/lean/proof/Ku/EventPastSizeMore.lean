import Ku.EventPastChange
import Ku.EventSizeFull
import Ku.EventMoreFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem slice_tyAt_not_list {D : Defs} {t u : Ty} {m : Bool} {w : List Sel} {n : Nat} :
    tyAt D (.slice t m) w ≠ some (.list n u) := by
  cases w with
  | nil => simp [tyAt]
  | cons sel w => cases sel <;> simp [tyAt,tySel]

/-- The .part-only path is independent of the slice metadata in its
initial address. It can preserve or clear it, but never change its
object and physical path differently. -/
theorem at_parts_same_path {st s : St} {ρ : Env} {a a' b : Base.At} {w : List Step}
    (parts : PartSteps w) (obj : a'.o = a.o) (way : a'.way = a.way)
    (h : st.at_ ρ false a w = .ok (b,st)) :
    ∃ b', s.at_ ρ false a' w = .ok (b',s) ∧ b'.o = b.o ∧ b'.way = b.way := by
  induction w generalizing a a' with
  | nil => cases h; exact ⟨a',rfl,obj,way⟩
  | cons q w ih =>
    obtain ⟨n,rfl⟩ := parts q (List.mem_cons_self ..)
    exact ih (a := {a with way := a.way ++ [.part n],s := none})
      (a' := {a' with way := a'.way ++ [.part n],s := none})
      (fun q hq => parts q (List.mem_cons_of_mem _ hq)) obj (by simp [way]) h

/-- A slice length write preserves a pending last-slot fact even when
the slice itself is the root of that place. The address metadata may
change, but its physical object and path do not. -/
theorem More.size_write_core {g : Call} {ρ : Env} {st s : St} {f f' : Fact}
    {o p i n j born : Nat} {w : List Sel} {wr m : Bool} {t : Ty}
    (h : More g ρ st f)
    (ty : (g.T o).ty = .slice t m)
    (old : st.read {o := o} = .ok (.ref p w wr (some (i,n)) born false))
    (hw : st.write {o := o} (.ref p w wr (some (i,j)) born false) = .ok s)
    (lasts : Lasts st s)
    (keep : f'.more = f.more) :
    More g ρ s f' := by
  intro q hq
  have hm := keep.symm.trans hq
  obtain ⟨shape,slot⟩ := h q hm
  obtain ⟨a,l,k,room,u,v,hplace,hread,ht,hk,hv,hne,hfit⟩ := slot st rfl
  have ne : a.o ≠ o := by intro eq; rw [eq,ty] at ht; exact slice_tyAt_not_list ht
  have hsRead : s.read a = .ok (.list l k) := write_read_other hw lasts ne hread
  obtain ⟨root,rootEq,hpath⟩ := place_ok hplace
  have oldNew : s.read {o := o} = .ok (.ref p w wr (some (i,j)) born false) := by
    obtain ⟨b,hb,hl,_⟩ := read_get old
    exact write_root_read hw lasts ⟨b,hb,hl⟩
  have next : ∃ a', s.place ρ q = .ok (a',s) ∧ a'.o = a.o ∧ a'.way = a.way := by
    rcases shape with parts | ⟨way,hway,parts⟩
    · exact ⟨a,(place_parts_replay (s := s) parts hplace).1,rfl,rfl⟩
    · by_cases eq : root = o
      · subst root
        rw [hway] at hpath
        simp only [St.at_,bind,Got.bind,old] at hpath
        obtain ⟨b,hb,ho,hw'⟩ := at_parts_same_path (s := s) parts (a := ⟨p,w,some (i,n),if wr then Option.none else some born⟩)
          (a' := ⟨p,w,some (i,j),if wr then Option.none else some born⟩) rfl rfl hpath
        have hp' : s.at_ ρ false {o := o} q.way = .ok (b,s) := by
          rw [hway]
          simp only [St.at_,bind,Got.bind,oldNew]
          exact hb
        refine ⟨b,?_,ho,hw'⟩
        rcases rootEq with hg | ⟨x,hx,hl⟩
        · simp [St.place,hg,bind,Got.bind,hp']
        · simp [St.place,hx,Env.obj,hl,bind,Got.bind,hp']
      · rw [hway] at hpath
        have hr : ∀ v, st.read {o := root} = .ok v → s.read {o := root} = .ok v :=
          fun _ h => write_read_other hw lasts eq h
        simp only [St.at_,bind] at hpath
        obtain ⟨val,hval,hpath⟩ := Got.bind_ok hpath
        have hp' : s.at_ ρ false {o := root} q.way = .ok (a,s) := by
          rw [hway]
          simp only [St.at_,bind,Got.bind,hr _ hval]
          cases val <;> try (simp at hpath; done)
          exact (at_parts_replay (s := s) parts hpath).1
        refine ⟨a,?_,rfl,rfl⟩
        rcases rootEq with hg | ⟨x,hx,hl⟩
        · simp [St.place,hg,bind,Got.bind,hp']
        · simp [St.place,hx,Env.obj,hl,bind,Got.bind,hp']
  obtain ⟨a',hp',ho,hway⟩ := next
  have hr' : s.read a' = .ok (.list l k) := by simpa only [St.read,ho,hway] using hsRead
  have ht' : tyAt g.S.D (g.T a'.o).ty a'.way = some (.list room u) := by rwa [ho,hway]
  refine ⟨shape,fun s' same => ⟨a',l,k,room,u,v,(more_place_replay shape same hp').1,?_,ht',hk,hv,hne,hfit⟩⟩
  simpa only [St.read,St.obj,same] using hr'

#print axioms slice_tyAt_not_list
#print axioms at_parts_same_path
#print axioms More.size_write_core
end Ku.Event.Revised
