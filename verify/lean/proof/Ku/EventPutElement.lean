import Ku.EventPutPlaceEnd
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- The actual ordinary terminal list index can select the extra slot
when more=true. It may be .none, but is inside the allocated list and
has the element's type. -/
theorem put_list_elem {S : World} {T : Objs} {st : St} {ρ : Env} {a : Base.At}
    {i : Idx} {l : List Val} {n room : Nat} {t : Ty}
    (hr : st.read a = .ok (.list l n)) (none : a.s = Option.none)
    (ty : tyAt S.D (T a.o).ty a.way = some (.list room t))
    (hi : IdxOk st ρ i) (notNear : i ≠ .near) :
    Safe (st.at_ ρ true a [.elem i]) fun (b,s) =>
      Same st s ∧ ∃ k, b = {a with way := a.way ++ [.idx k],s := Option.none} ∧
      k < l.length ∧ tyAt S.D (T b.o).ty b.way = some t ∧ ∃ u, s.read b = .ok u := by
  let m := min (n+1) l.length
  have go : ∀ k s, Same st s → k < m →
      Same st s ∧ ∃ j, ({a with way := a.way ++ [.idx k],s := Option.none} : Base.At) =
        {a with way := a.way ++ [.idx j],s := Option.none} ∧ j < l.length ∧
        tyAt S.D (T a.o).ty (a.way ++ [.idx k]) = some t ∧
        ∃ u, s.read {a with way := a.way ++ [.idx k],s := Option.none} = .ok u := by
    intro k s same hk
    have bound : k < l.length := Nat.lt_of_lt_of_le hk (Nat.min_le_right ..)
    obtain ⟨u,hu⟩ := nth_in bound .outside
    have read : s.read {a with way := a.way ++ [.idx k],s := Option.none} = .ok u := by
      rw [same.read]
      exact read_app (a := a) (by simpa using hr) (by simp only [Val.get,Val.sel,hu]; rfl)
    exact ⟨same,k,rfl,bound,by rw [tyAt_app,ty]; rfl,u,read⟩
  have ask : ∀ (z : Int) s, Same st s →
      Safe (if 0 ≤ z ∧ z < m then .ok ({a with way := a.way ++ [.idx z.toNat],s := Option.none},s) else .stop)
        (fun (b,s) => Same st s ∧ ∃ k, b = {a with way := a.way ++ [.idx k],s := Option.none} ∧
          k < l.length ∧ tyAt S.D (T b.o).ty b.way = some t ∧ ∃ u, s.read b = .ok u) := by
    intro z s same
    split
    · exact go _ _ same (by omega)
    · trivial
  cases i with
  | near => exact (notNear rfl).elim
  | last => exact hi.elim
  | any =>
    simp only [St.at_,hr,none,bind,Got.bind,count,Nat.zero_add,List.isEmpty_nil,Bool.and_true,ite_true]
    change Safe (if m = 0 then .stop else .ok (({a with way := a.way ++ [.idx (st.coin.1 % m)],s := Option.none} : Base.At),st.coin.2)) _
    split
    · trivial
    · exact go _ _ same_coin (Nat.mod_lt _ (by omega))
  | lit z sure =>
    change sure = false at hi
    subst sure
    simp only [St.at_,hr,none,bind,Got.bind,count,Nat.zero_add,List.isEmpty_nil,Bool.and_true,ite_true,Bool.false_eq_true,ite_false]
    exact ask z st Same.rfl_
  | var x sure =>
    obtain ⟨rfl,u,hu,hn⟩ := hi
    obtain ⟨m',s,hs,hnum⟩ : ∃ m' s, Same st s ∧ st.num u = .ok (m',s) := by
      rcases hn with rfl | ⟨z,rfl⟩
      · exact ⟨_,_,same_any,rfl⟩
      · exact ⟨_,_,Same.rfl_,rfl⟩
    simp only [St.at_,hr,none,bind,Got.bind,count,hu,hnum,Nat.zero_add,List.isEmpty_nil,Bool.and_true,ite_true,Bool.false_eq_true,ite_false]
    exact ask m' s hs

#print axioms put_list_elem
end Ku.Event.Revised

