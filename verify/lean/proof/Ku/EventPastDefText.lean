import Ku.EventPastNew
import Ku.EventPastDef
import Ku.EventDefText
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 1500000

theorem append_plain_typ_core {c : Cx} {g : Call} {ρ : Env} {st : St} {u : Val}
    (h : TypCore c g ρ st) (typed : Typed g.S g.T (newSt st u)) : TypCore c g ρ (newSt st u) := by
  refine {h with typed := typed,full := ?_,first := ?_}
  · intro n hn
    obtain ⟨b,hb,hl,hv⟩ := h.full n hn
    exact ⟨b,new_obj_forward hb,hl,hv⟩
  · obtain ⟨b,hb,hl⟩ := h.first
    exact ⟨b,new_obj_forward hb,hl⟩

theorem text_part_core {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {n : Nat}
    {extra ptr : Bool} {l : List (Val × Ty × VF)}
    (h : AtCore c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (asideOld : Aside (textG g n) ρ st w.f)
    (asideNew : Aside (textG g n) ρ (textSt st n) w.f) :
    Safe ((Part.text n).make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ AtCore c g' ρ s (defPartJ extra ptr (.text n) c w).2.f ∧
        Live S g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,.slice .u8 false,(defPartJ extra ptr (.text n) c w).1.v)]) := by
  let U := g.T.push ⟨.arr n .u8,false,true⟩
  have le : Objs.le g.T U := Objs.le_push
  have grow : Grown g (textG g n) := ⟨U,rfl,le⟩
  have old := grown_core_at h live le (push_kinds_core h.typ ⟨.arr n .u8,false,true⟩ (by simp)) asideOld
  have bound : NewBoundary (textG g n) ρ st := ⟨live.boundary.vars,live.boundary.outs,live.boundary.globs⟩
  have mem : Mem g.S U (textSt st n) :=
    mem_push live.fine.mem (fits_relax text_array_fits) (by simp) (by simp) rfl
  have fine : Fine g.S U k ρ (textSt st n) :=
    ⟨mem,live.fine.env.le le,live.fine.glob.le le,live.fine.ask.le le⟩
  have typed : Typed g.S U (textSt st n) := by
    refine ⟨?_,mem.node,fun o b hb ht => (mem.text o b hb ht).1⟩
    intro o b hb
    rcases append_obj_cases hb with oldB | ⟨rfl,rfl⟩
    · exact old.typ.typed.fits o b oldB
    · have ht : U st.objs.length = ⟨.arr n .u8,false,true⟩ := text_slot live.fine.mem
      rw [ht]; exact .inr text_array_fits
  have more : More (textG g n) ρ (textSt st n) w.f :=
    h.more.transport grow live.fine.mem.size.symm (.inl rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ h => new_read_same h) (fun _ _ _ _ _ _ h => new_read_same h)
  have at' : AtCore c (textG g n) ρ (textSt st n) w.f :=
    ⟨append_plain_cov old.cov bound asideNew,append_plain_typ_core old.typ typed,append_plain_tab old.tab bound,more⟩
  have settled : Settled (textG g n) ρ (textSt st n) := by
    intro x o ho ht
    have hty : U o = g.T o := le.2 o (live.fine.env x o ho).1
    unfold textSt
    rw [append_var_eq bound]
    change (U o).ty.int = true ∨ (U o).ty = .bool at ht
    rw [hty] at ht
    exact live.settled x o ho ht
  have lasts : Lasts st (textSt st n) := by
    intro o b b' hb hb'
    unfold textSt at hb'
    rw [new_obj_forward hb] at hb'; cases hb'; rfl
  have live' := live.grown_same_env grow fine rfl rfl settled lasts (live.arenas.push le _ (.inl rfl))
  have fit := text_ref_fits (n := n) live.fine.mem
  have said := text_said (ρ := ρ) (n := n) live.fine.mem
  have hc := carried_append (append_carried_grown (u := .tup (List.replicate n .junk)) le carry) fit said rfl
  exact ⟨textG g n,grow,at',live',hc⟩

theorem dead_core_part_text_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {w : W}
    {n : Nat} {extra ptr : Bool} {prior : List Judge.Got}
    (asides : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d →
      Aside (textG g n) ρ st w.f ∧ Aside (textG g n) ρ (textSt st n) w.f) :
    DeadCorePartRule S c k extra ptr ρ (.text n) (.slice .u8 false) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ao,an⟩ := asides g st h live
  exact text_part_core h live carry ao an


#print axioms append_plain_typ_core
#print axioms text_part_core
#print axioms dead_core_part_text_rule
end Ku.Event.Revised
