import Ku.EventPutWholeRest
import Ku.EventStoreStable
import Ku.EventGetsMore
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def captureStoreJ (c : Cx) (y : Nat) (G : Judge.Got) : J Unit := do
  let turnsOf := turns c.D (handTy c y)
  tell fun s => {s with writes := un s.writes [(.var y,[],turnsOf)]}
  if marky c.D (handTy c y) then tell fun s => {s with swaps := un s.swaps [.var y]}
  store {loc := .var y} G (handTy c y) false false

theorem whole_put_rest_capture {c : Cx} {s : W} {y x : Nat} {G : Judge.Got}
    (mine : c.f.mine.getD y true = false) (arena : arenaTy c.D (handTy c y) = false) :
    (wholePutRest c y x G c s).2 = (captureStoreJ c y G c (says y (putLit s x) c s).2).2 := by
  unfold wholePutRest captureStoreJ putLit
  simp only [bind,ReaderT.bind,StateT.bind,ty,Ku.Judge.mine,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,pure,ReaderT.pure,StateT.pure]
  simp only [handTy] at arena
  rw [arena]
  simp only [Bool.false_eq_true,ite_false,bind,ReaderT.bind,StateT.bind,Ku.Judge.mine,read,readThe,
    MonadReaderOf.read,ReaderT.read,pure,ReaderT.pure,StateT.pure,StateT.get,mine,Bool.not_false,ite_true]
  simp only [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,handTy]
  generalize hs : says y (match s.f.lit with | some (z,n) => if z == x then some n else none | none => none) c s = p
  cases p with
  | mk a b =>
    dsimp only
    generalize ht : (tell fun s => {s with writes := un s.writes [(.var y,[],turns c.D (c.f.types.getD y .void))]}) c b = z
    cases z with
    | mk _ s' =>
      by_cases hm : marky c.D (c.f.types.getD y .void) = true <;>
        simp only [hm,ite_true,ite_false,Bool.false_eq_true,bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure] <;> rfl

theorem captureStore_relation {c : Cx} {w : W} {y : Nat} {G : Judge.Got}
    (ok : Ok c (captureStoreJ c y G c w).2) :
    Sto c [{loc := .var y}] (fitG c.D (handTy c y) G).v false w.f (captureStoreJ c y G c w).2.f ∧
      (captureStoreJ c y G c w).2.f.more = w.f.more := by
  have tellW : Tri c (fun s => s.f = w.f) (tell fun s => {s with writes := un s.writes [(.var y,[],turns c.D (handTy c y))]}) fun _ s => s.f = w.f := by
    apply tri_tell
    · intro s; exact ⟨fun _ h => h,fun _ h => h,fun _ h => mem_un.mpr (.inl h),fun _ h => h, fun _ h => h⟩
    · intro s h _; exact h
  let q : Loan := {loc := .var y}
  have hstore : Tri c (fun s => s.f = w.f) (store q G (handTy c y) false false) fun _ s =>
      Sto c [q] (fitG c.D (handTy c y) G).v false w.f s.f ∧ s.f.more = w.f.more := by
    refine ⟨(tri_store (c := c) (a := q) (f := w.f) (G := G) (t := handTy c y) (strong := false) (sure := false) (b := {})).mono,?_⟩
    intro s h he
    exact ⟨((tri_store (c := c) (a := q) (f := w.f) (G := G) (t := handTy c y) (strong := false) (sure := false) (b := {})).spec s h he).1,
      (tri_store_more (c := c) (a := q) (G := G) (t := handTy c y) (strong := false) (sure := false) (base := {}) (m := w.f.more)).spec s (congrArg Fact.more h) he⟩
  have hk : Tri c (fun s => s.f = w.f) (captureStoreJ c y G) fun _ s =>
      Sto c [q] (fitG c.D (handTy c y) G).v false w.f s.f ∧ s.f.more = w.f.more := by
    unfold captureStoreJ
    exact by_seq tellW fun _ =>
      tri_ite (fun _ => by_seq (tri_tell (fun _ => ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h, fun _ h => h⟩) fun _ h _ => h) fun _ => hstore)
        fun _ => hstore
  exact hk.spec w rfl ok

#print axioms whole_put_rest_capture
#print axioms captureStore_relation
end Ku.Event.Revised
