import Ku.EventAppendPlain
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def textG (g : Call) (n : Nat) : Call :=
  {g with T := g.T.push ⟨.arr n .u8,false,true⟩}

def textSt (st : St) (n : Nat) : St := newSt st (.tup (List.replicate n .junk))
def textVal (st : St) (n : Nat) : Val :=
  .ref st.objs.length [] false (some (0,n)) st.now false

theorem text_array_fits {S : World} {T : Objs} {n : Nat} :
    Fits S false T (.tup (List.replicate n .junk)) (.arr n .u8) := by
  refine .arr (by simp) ?_
  intro u hu
  rw [(List.mem_replicate.mp hu).2]
  exact .junk (.inl rfl)

theorem text_slot {S : World} {g : Call} {st : St} {n : Nat}
    (mem : Mem S g.T st) :
    (textG g n).T st.objs.length = ⟨.arr n .u8,false,true⟩ := by
  rw [mem.size]; simp [textG,Objs.push]

theorem text_ref_fits {S : World} {g : Call} {st : St} {n : Nat}
    (mem : Mem S g.T st) :
    Fits g.S false (textG g n).T (textVal st n) (.slice .u8 false) := by
  apply Fits.slice
  · change st.objs.length < g.T.n + 1; rw [mem.size]; omega
  · rw [text_slot mem]; exact .inl rfl
  · simp
  · simp

theorem text_tells {S : World} {g : Call} {st : St} {ρ : Env} {n : Nat}
    (mem : Mem S g.T st) :
    Tells (textG g n) ρ (loan .text false) ⟨st.objs.length,[],false,some (0,n),st.now,false⟩ := by
  refine ⟨?_,by simp [loan,insides],by simp [loan,insides]⟩
  refine ⟨⟨st.objs.length,[],false,none,st.now,false⟩,.arr n .u8,[],?_,rfl,rfl,?_,?_,?_⟩
  · exact ⟨by rw [text_slot mem],rfl,rfl⟩
  · intro h; cases h
  · refine ⟨.arr n .u8,?_,rfl⟩
    rw [text_slot mem]; rfl
  · rfl

theorem text_there (st : St) (n : Nat) :
    There (textSt st n) ⟨st.objs.length,[],false,some (0,n),st.now,false⟩ := by
  intro r hr
  have hb : (textSt st n).objs[st.objs.length]? = some {val := .tup (List.replicate n .junk)} :=
    new_obj_self _ _
  rcases reach_first hr with rfl | ⟨b,l,hb',harena,_,_⟩
  · refine ⟨.tup (List.replicate n .junk),?_,by simp,?_⟩
    · simp [St.read,St.obj,hb,bind,Got.bind,Val.get]
    · intro i m hi j hj
      cases hi
      refine ⟨.junk,?_,by simp⟩
      simp [Val.sel,nth,List.getElem?_replicate,hj]
  · rw [hb] at hb'; cases hb'; cases harena

theorem text_said {S : World} {g : Call} {ρ : Env} {st : St} {n : Nat}
    (mem : Mem S g.T st) :
    Said (textG g n) ρ (textSt st n) (textVal st n) (.slice .u8 false)
      {has := .full,loans := [loan .text false]} := by
  have pos : st.objs.length ≠ 0 := by rw [mem.size]; exact Nat.ne_of_gt mem.first
  have refsEq : refs (textVal st n) = [⟨st.objs.length,[],false,some (0,n),st.now,false⟩] := by
    unfold textVal
    exact refs_ref (by simp [pos])
  refine ⟨⟨by simp,by simp [textVal],?_,by simp [textVal,codesOf],?_⟩,?_⟩
  · intro _ r hr; rw [refsEq] at hr; cases List.mem_singleton.mp hr
    exact ⟨_,by simp,text_tells mem⟩
  · intro _ r hr; rw [refsEq] at hr; cases List.mem_singleton.mp hr
    exact ⟨_,by simp,text_tells mem,fun _ => text_there st n⟩
  · intro hs hv _
    change true = false at hv
    cases hv

theorem append_obj_cases {st : St} {u : Val} {o : Nat} {b : Obj}
    (h : (newSt st u).objs[o]? = some b) :
    st.objs[o]? = some b ∨ o = st.objs.length ∧ b = {val := u} := by
  by_cases hlt : o < st.objs.length
  · exact .inl (by rwa [new_obj_old hlt] at h)
  · have hh := (List.getElem?_eq_some_iff.mp h).1
    simp [newSt] at hh
    have e : o = st.objs.length := by omega
    subst o; rw [new_obj_self] at h; cases h
    exact .inr ⟨rfl,rfl⟩

theorem append_carried_grown {g : Call} {U : Objs} {ρ : Env} {st : St}
    {l : List (Val × Ty × VF)} {u : Val}
    (le : Objs.le g.T U) (h : Carried g ρ st l) :
    Carried {g with T := U} ρ (newSt st u) l := by
  intro v t A hm
  obtain ⟨fit,said,full⟩ := h v t A hm
  have grown := grown_said le fit said
  exact ⟨fits_le le fit,⟨append_val_old grown.val,grown.node⟩,full⟩

theorem text_part_live {S : World} {c : Cx} {g : Call} {k : Nat}
    {ρ : Env} {st : St} {d : List Nat} {w : W} {n : Nat}
    {extra ptr : Bool} {l : List (Val × Ty × VF)}
    (h : At c g ρ st w.f) (live : Live S g k ρ st d) (carry : Carried g ρ st l)
    (asideOld : Aside (textG g n) ρ st w.f)
    (asideNew : Aside (textG g n) ρ (textSt st n) w.f) :
    Safe ((Part.text n).make st ρ .none) fun (v,s) =>
      ∃ g', Grown g g' ∧ At c g' ρ s (defPartJ extra ptr (.text n) c w).2.f ∧
        Live S g' k ρ s d ∧ Carried g' ρ s (l ++ [(v,.slice .u8 false,(defPartJ extra ptr (.text n) c w).1.v)]) := by
  let U := g.T.push ⟨.arr n .u8,false,true⟩
  have le : Objs.le g.T U := Objs.le_push
  have grow : Grown g (textG g n) := ⟨U,rfl,le⟩
  have old := grown_at le live.fine.mem h live.boundary (fun p a h => live.asked_bound h)
    (push_kinds h.typ ⟨.arr n .u8,false,true⟩ (by simp)) asideOld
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
  have at' : At c (textG g n) ρ (textSt st n) w.f :=
    ⟨append_plain_cov old.cov bound asideNew,append_plain_typ old.typ bound typed,append_plain_tab old.tab bound⟩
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

theorem dead_part_text_rule {S : World} {c : Cx} {k : Nat} {ρ : Env} {d : List Nat} {w : W}
    {n : Nat} {extra ptr : Bool} {prior : List Judge.Got}
    (asides : ∀ (g : Call) (st : St), At c g ρ st w.f → Live S g k ρ st d →
      Aside (textG g n) ρ st w.f ∧ Aside (textG g n) ρ (textSt st n) w.f) :
    DeadPartRule S c k extra ptr ρ (.text n) (.slice .u8 false) d w prior := by
  intro g st l plan h live carry ok
  obtain ⟨ao,an⟩ := asides g st h live
  exact text_part_live h live carry ao an

#print axioms text_part_live
#print axioms dead_part_text_rule
#print axioms text_ref_fits
#print axioms text_tells
#print axioms text_there
#print axioms text_said
end Ku.Event.Revised
