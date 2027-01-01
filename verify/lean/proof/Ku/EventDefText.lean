import Ku.EventNew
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

end Ku.Event.Revised
