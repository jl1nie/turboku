import Ku.FAllMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

/-- A cursor is a genuine reference to an element of a typed array or
list, not an arbitrary source-language pointer or a numeric end marker. -/
def CursorElem (S : World) (T : Objs) (u : Ty) (v : Val) : Prop :=
  ∃ o way j wr born t room, v = .ref o (way ++ [.idx j]) wr none born false ∧
    o < T.n ∧ (t = .arr room u ∨ t = .list room u) ∧ tyAt S.D (T o).ty way = some t

theorem tyAt_index_parent {D : Defs} {t u : Ty} {w : List Sel} {j : Nat}
    (h : tyAt D t (w ++ [.idx j]) = some u) :
    ∃ room, tyAt D t w = some (.arr room u) ∨ tyAt D t w = some (.list room u) := by
  induction w generalizing t with
  | nil =>
    simp only [List.nil_append,tyAt,Option.bind_eq_some_iff] at h
    obtain ⟨v,ht,hv⟩ := h
    cases hv
    cases t <;> simp [tySel] at ht
    · rename_i n t; subst t; exact ⟨n,.inl rfl⟩
    · rename_i n t; subst t; exact ⟨n,.inr rfl⟩
  | cons a w ih =>
    simp only [List.cons_append,tyAt,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,ht⟩ := h
    obtain ⟨room,hp⟩ := ih ht
    exact ⟨room,hp.imp (fun hp => by simp [tyAt,hv,hp]) (fun hp => by simp [tyAt,hv,hp])⟩

theorem cursor_from_lent_index {S : World} {T : Objs} {u : Ty}
    {o j born : Nat} {w : List Sel} {wr m : Bool}
    (fit : Fits S false T (.ref o (w ++ [.idx j]) wr none born false) (.lent u m)) :
    CursorElem S T u (.ref o (w ++ [.idx j]) wr none born false) := by
  generalize eq : w ++ [.idx j] = path at fit ⊢
  cases fit with
  | lent bound hty _ _ =>
    subst path
    obtain ⟨room,hp⟩ := tyAt_index_parent hty
    rcases hp with h | h
    · exact ⟨o,w,j,wr,born,.arr room u,room,rfl,bound,.inl rfl,h⟩
    · exact ⟨o,w,j,wr,born,.list room u,room,rfl,bound,.inr rfl,h⟩

/-- For a proven cursor, .to rest has an actual typed parent available.
The rest loan-path matching remains E, but parent type/existence is
derived from the representation rather than asserted for every ptr. -/
theorem cursor_parent_typed {S : World} {T : Objs} {u : Ty}
    {o born : Nat} {w : List Sel} {wr : Bool}
    (h : CursorElem S T u (.ref o w wr none born false)) :
    ∃ j room, w = w.dropLast ++ [.idx j] ∧
      (tyAt S.D (T o).ty w.dropLast = some (.arr room u) ∨
       tyAt S.D (T o).ty w.dropLast = some (.list room u)) := by
  obtain ⟨o',way,j,wr',born',t,room,eq,_,kind,ty⟩ := h
  cases eq
  have drop : (way ++ [Sel.idx j]).dropLast = way := by simp
  refine ⟨j,room,by simp [drop],?_⟩
  rw [drop]
  rcases kind with rfl | rfl
  · exact .inl ty
  · exact .inr ty

theorem some_makes_indexed {st s : St} {ρ : Env} {p : Place} {wr : Bool} {v : Val}
    (made : Part.make st ρ none (.lend p wr .some_) = .ok (v,s)) :
    ∃ o w j born, v = .ref o (w ++ [.idx j]) wr none born false := by
  unfold Part.make at made
  simp only [bind] at made
  obtain ⟨⟨a,st'⟩,_,made⟩ := Got.bind_ok made
  obtain ⟨u,_,made⟩ := Got.bind_ok made
  obtain ⟨⟨i,n⟩,_,made⟩ := Got.bind_ok made
  split at made
  · cases made
  · cases made
    exact ⟨a.o,a.way,i+st'.coin.1%n,_,rfl⟩

theorem some_makes_cursor {S : World} {T : Objs} {u : Ty} {st s : St}
    {ρ : Env} {p : Place} {wr m : Bool} {v : Val}
    (made : Part.make st ρ none (.lend p wr .some_) = .ok (v,s))
    (fit : Fits S false T v (.lent u m)) : CursorElem S T u v := by
  obtain ⟨o,w,j,born,rfl⟩ := some_makes_indexed made
  exact cursor_from_lent_index fit

-- The extension for a one-step .to requires a separately established
-- cursor slot, not merely that the location has a lent or raw ptr type.
def cursorRestShape (S : World) (k : Nat) (cursor : Nat → Bool) (t : Ty)
    (p : Place) (wr : Bool) : Bool :=
  match p.root,p.way with
  | .var x,[.to] => cursor x && match Shape.place S k p with
    | some (u,false,m) => (m || !wr) && same t (.slice u wr)
    | _ => false
  | _,_ => false

theorem cursor_rest_shape {S : World} {k : Nat} {cursor : Nat → Bool}
    {t : Ty} {p : Place} {wr : Bool}
    (check : cursorRestShape S k cursor t p wr = true) :
    ∃ x u m, p = ⟨.var x,[.to]⟩ ∧ cursor x = true ∧
      Shape.place S k p = some (u,false,m) ∧ (m || !wr) = true ∧ t = .slice u wr := by
  obtain ⟨r,w⟩ := p
  cases r <;> simp [cursorRestShape] at check
  case var x =>
    cases w with
    | nil => simp at check
    | cons a w =>
      cases w with
      | cons => simp at check
      | nil =>
        cases a <;> simp at check
        case to =>
          cases e : Shape.place S k ⟨.var x,[.to]⟩ with
          | none => simp [e] at check
          | some q =>
            obtain ⟨u,b,m⟩ := q
            cases b <;> simp [e] at check
            exact ⟨x,u,m,rfl,check.1,rfl,(by simpa using check.2.1),same_eq _ _ check.2.2⟩

theorem other_preserves_index {st s st' : St} {ρ : Env} {p : Place} {wr : Bool}
    {a : Base.At} {v : Val} {j : Nat}
    (find : st.find ρ none p = .ok (a,st'))
    (last : a.way.getLast? = some (.idx j))
    (made : Part.make st ρ none (.lend p wr .other) = .ok (v,s)) :
    ∃ o w j' born, v = .ref o (w ++ [.idx j']) wr none born false := by
  unfold Part.make at made
  simp only [bind,Got.bind,find] at made
  cases hr : st'.read a with
  | bad => simp [hr] at made
  | stop => simp [hr] at made
  | ok u =>
    simp only [hr,Got.bind] at made
    obtain ⟨parent,n,readP,countP⟩ := read_idx_parent (v := u)
      (by simpa [St.read,← last_index_shape last] using hr :
        st'.read {o := a.o,way := a.way.dropLast ++ [.idx j]} = .ok u)
    rw [last] at made
    simp only [readP,countP,Got.bind] at made
    split at made
    · cases made
      exact ⟨a.o,a.way.dropLast,j,_,by rw [← last_index_shape last]⟩
    · cases made
      exact ⟨a.o,a.way.dropLast,st'.coin.1 % n,_,rfl⟩

theorem other_makes_cursor {S : World} {T : Objs} {u : Ty} {st s st' : St}
    {ρ : Env} {p : Place} {wr m : Bool} {v : Val} {a : Base.At} {j : Nat}
    (find : st.find ρ none p = .ok (a,st'))
    (last : a.way.getLast? = some (.idx j))
    (made : Part.make st ρ none (.lend p wr .other) = .ok (v,s))
    (fit : Fits S false T v (.lent u m)) : CursorElem S T u v := by
  obtain ⟨o,w,j',born,rfl⟩ := other_preserves_index find last made
  exact cursor_from_lent_index fit

theorem cursor_to_actual_place {S : World} {T : Objs} {u : Ty}
    {st : St} {ρ : Env} {x : Nat} {v : Val}
    (rv : st.var ρ x = .ok v) (ready : CursorElem S T u v) :
    ∃ a j room, st.place ρ ⟨.var x,[.to]⟩ = .ok (a,st) ∧
      a.way.getLast? = some (.idx j) ∧ a.s = none ∧
      (tyAt S.D (T a.o).ty a.way.dropLast = some (.arr room u) ∨
       tyAt S.D (T a.o).ty a.way.dropLast = some (.list room u)) := by
  obtain ⟨o,w,j,wr,born,t,room,rfl,bound,kind,ty⟩ := ready
  obtain ⟨slot,b,lookup,hb,hl,hval⟩ := var_ok _ _ rv
  have read : st.read {o := slot} = .ok (.ref o (w ++ [.idx j]) wr none born false) := by
    simpa [St.var,Env.obj,lookup,bind,Got.bind] using rv
  let a : Base.At := ⟨o,w ++ [.idx j],none,if wr then none else some born⟩
  have place : st.place ρ ⟨.var x,[.to]⟩ = .ok (a,st) := by
    simp [St.place,Env.obj,lookup,St.at_,bind,Got.bind,read,a]
  refine ⟨a,j,room,place,by simp [a],rfl,?_⟩
  rcases kind with rfl | rfl
  · exact .inl (by simpa [a] using ty)
  · exact .inr (by simpa [a] using ty)

theorem cursor_to_actual_parent {S : World} {T : Objs} {u : Ty}
    {st : St} {ρ : Env} {x : Nat} {v : Val} {a : Base.At} {s : St} {value : Val}
    (rv : st.var ρ x = .ok v) (ready : CursorElem S T u v)
    (place : st.place ρ ⟨.var x,[.to]⟩ = .ok (a,s))
    (read : s.read a = .ok value) :
    ∃ parent n room, actualAround s a = .ok (some (a.way.dropLast,n)) ∧
      s.read {o := a.o,way := a.way.dropLast} = .ok parent ∧ count parent = .ok n ∧
      (tyAt S.D (T a.o).ty a.way.dropLast = some (.arr room u) ∨
       tyAt S.D (T a.o).ty a.way.dropLast = some (.list room u)) := by
  obtain ⟨a',j,room,hplace,last,_,type⟩ := cursor_to_actual_place rv ready
  rw [place] at hplace
  cases hplace
  have hr : st.read {o := a.o,way := a.way.dropLast ++ [.idx j]} = .ok value := by
    simpa [St.read,← last_index_shape last] using read
  obtain ⟨parent,n,hp,hc⟩ := read_idx_parent hr
  exact ⟨parent,n,room,by simp [actualAround,last,hp,hc,bind,Got.bind],hp,hc,type⟩

theorem dead_core_part_cursor_rest_checked {S : World} {c : Cx} {k : Nat} {ρ : Env}
    {d : List Nat} {p : Place} {wr : Bool} {t : Ty} {w : W} {prior : List Judge.Got}
    {cursor : Nat → Bool}
    (path : ∀ (g : Call) (st : St), AtCore c g ρ st w.f → Live S g k ρ st d → FindReady c g ρ st w.f p)
    (check : cursorRestShape S k cursor t p wr = true)
    (rules : ∀ g st x u m, p = ⟨.var x,[.to]⟩ → cursor x = true →
      Shape.place S k p = some (u,false,m) →
      AtCore c g ρ st w.f → Live S g k ρ st d →
      ReadType c g ρ p u false ∧ RestReady c g ρ st p (find p false c w).1 u wr ∧
      ∃ ν, numOf ρ st ν ∧ Num.Holds (defPartJ false false (.lend p wr .rest) c w).2.f.nums ν) :
    DeadCorePartRule S c k false false ρ (.lend p wr .rest) t d w prior := by
  obtain ⟨x,u,m,root,cur,source,_,rfl⟩ := cursor_rest_shape check
  exact dead_core_part_lend_rest_ready_rule path (fun g st h live => rules g st x u m root cur source h live)

#print axioms dead_core_part_cursor_rest_checked
#print axioms cursor_to_actual_place
#print axioms cursor_to_actual_parent
#print axioms other_makes_cursor
#print axioms other_preserves_index
#print axioms cursor_rest_shape
#print axioms some_makes_cursor
#print axioms some_makes_indexed
#print axioms tyAt_index_parent
#print axioms cursor_from_lent_index
#print axioms cursor_parent_typed
end Ku.Event.Revised
