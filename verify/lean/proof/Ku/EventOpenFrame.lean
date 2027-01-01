import Ku.EventOpenNums
import Ku.EventMoreFrame
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

theorem write_orc {st s : St} {a : Base.At} {v : Val}
    (h : st.write a v = .ok s) : s.orc = st.orc := by
  simp only [St.write,bind] at h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  obtain ⟨_,_,h⟩ := Got.bind_ok h
  cases h
  rfl

theorem loses_orc (st : St) (v : Val) : (st.loses v).orc = st.orc := by
  unfold St.loses
  split <;> rfl

/-- Setting one named destination does not change a read of a distinct
cached object and consumes no oracle. Allocation of a new name also
preserves earlier reads. The no-arena condition is necessary. -/
theorem open_set_read_frame {st s : St} {ρ r : Env} {x : Nat} {v u : Val} {a : Base.At}
    (setEq : Base.set st ρ x v = .ok (s,r))
    (apart : ∀ o, ρ.lookup x = some o → a.o ≠ o ∧ NoArenaAt st o)
    (hr : st.read a = .ok u) :
    s.read a = .ok u ∧ s.orc = st.orc := by
  unfold Base.set at setEq
  split at setEq
  · rename_i o ho
    obtain ⟨ne,noArena⟩ := apart o ho
    simp only [bind] at setEq
    obtain ⟨was,_,setEq⟩ := Got.bind_ok setEq
    obtain ⟨s',hw,setEq⟩ := Got.bind_ok setEq
    cases setEq
    have old := same_loses (st := st) (v := was)
    have noArena' : NoArenaAt (st.loses was) o := by
      intro j b hb
      rw [old.objs] at hb
      exact noArena j b hb
    have hread : (st.loses was).read a = .ok u := by
      rw [old.read]; exact hr
    exact ⟨write_read_other hw (whole_write_lasts hw noArena') ne hread,
      (write_orc hw).trans (loses_orc st was)⟩
  · cases setEq
    exact ⟨new_read_same (v := v) hr,rfl⟩

/-- Reading a cached immediate record or variant projection uses the
same address independently of the oracle or destination environment. -/
theorem cached_find_field {st : St} {ρ : Env} {p : Place} {a : Base.At} {n : Nat} :
    st.find ρ (some (p,a)) {p with way := p.way ++ [.part n]} =
      .ok ({ a with way := a.way ++ [.part n], s := none },st) := by
  simp [St.find,St.at_]

theorem cached_find_variant {st : St} {ρ : Env} {p : Place} {a : Base.At}
    {i n : Nat} {raw : Option Shp} :
    st.find ρ (some (p,a)) {p with way := p.way ++ [.in_ i n raw]} =
      .ok ({ a with way := a.way ++ [.in_ i n raw], s := none },st) := by
  simp [St.find,St.at_]

/-- The result and residual oracle of a numeric read depend on the
read value and oracle, not the destination object or machine clock. -/
theorem num_read_frame {st s : St} {u : Val} {n : Int} {st' : St}
    (ho : s.orc = st.orc) (hr : st.num u = .ok (n,st')) :
    ∃ s', s.num u = .ok (n,s') ∧ s'.orc = st'.orc := by
  cases u <;> simp [St.num] at hr
  case int z =>
    obtain ⟨rfl,rfl⟩ := hr
    exact ⟨s,rfl,ho⟩
  case junk =>
    unfold St.any St.coin at hr
    cases hc : st.orc with
    | nil =>
      simp [hc] at hr
      obtain ⟨rfl,rfl⟩ := hr
      exact ⟨s,by simp [St.num,St.any,St.coin,ho,hc],ho⟩
    | cons p rest =>
      simp [hc] at hr
      obtain ⟨rfl,rfl⟩ := hr
      exact ⟨{s with orc := rest},by simp [St.num,St.any,St.coin,ho,hc],rfl⟩

theorem saw_orc (s : St) (b : Base.At) : (s.saw b).orc = s.orc := by
  unfold St.saw
  split
  · split <;> rfl
  · rfl

/-- The exact numeric cached projection produces the same value and
remaining oracle after a disjoint non-arena destination has been set.
No claim is made about the resulting log/clock, which are real writes. -/
theorem open_cached_num_frame {st s old : St} {ρ r : Env} {x : Nat} {v u n : Val}
    {p q : Place} {a b : Base.At} {lo hi : Int}
    (setEq : Base.set st ρ x v = .ok (s,r))
    (apart : ∀ o, ρ.lookup x = some o → b.o ≠ o ∧ NoArenaAt st o)
    (findOld : st.find ρ (some (p,a)) q = .ok (b,st))
    (findNew : s.find r (some (p,a)) q = .ok (b,s))
    (read : st.read b = .ok u)
    (made : (Part.num (.cut lo hi (.at_ q))).make st ρ (some (p,a)) = .ok (n,old)) :
    ∃ new, (Part.num (.cut lo hi (.at_ q))).make s r (some (p,a)) = .ok (n,new) ∧ new.orc = old.orc := by
  obtain ⟨read',orc⟩ := open_set_read_frame setEq apart read
  simp only [Part.make,bind,Got.bind,findOld,read] at made
  -- Extract exactly the numeric choice in the original Part.
  cases hn : st.num u with
  | bad why => simp [hn] at made
  | stop => simp [hn] at made
  | ok pair =>
    obtain ⟨z,st'⟩ := pair
    simp [hn] at made
    obtain ⟨rfl,rfl⟩ := made
    obtain ⟨s',hs',he⟩ := num_read_frame orc hn
    refine ⟨s'.saw b,?_,?_⟩
    · simp [Part.make,findNew,read',hs',bind,Got.bind]
    · rw [saw_orc,saw_orc]; exact he

#print axioms write_orc
#print axioms open_set_read_frame
#print axioms cached_find_field
#print axioms cached_find_variant
#print axioms num_read_frame
#print axioms open_cached_num_frame
end Ku.Event.Revised
