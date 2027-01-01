import Ku.EventOpenCached
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 500000

def numOpenNames (l : List (Nat × NumE)) : List (Nat × Part) :=
  l.map fun (x,e) => (x,.num e)

def numOpenGots (l : List (Nat × NumE)) : List (Nat × Judge.Got) :=
  l.map fun (x,_) => (x,{})

theorem num_part_got (c : Cx) (w : W) (p : NumE) :
    (part (.num p) true c w).1 = {} := by
  cases p with
  | cut lo hi e =>
    cases e with
    | at_ q => exact open_num_got c w q lo hi
    | any | lit | len | bin | cut =>
      all_goals
        unfold part
        simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
        split <;> rfl
  | any | lit | at_ | len | bin =>
    all_goals
      unfold part
      simp [bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure]
      split <;> rfl

theorem open_parts_numeric_gots (c : Cx) (asked : Option (Place × List Nat × List Loc))
    (l : List (Nat × NumE)) (acc : Bool × List (Nat × Judge.Got)) (w : W) :
    (openPartsFromJ asked (numOpenNames l) acc c w).1 =
    (acc.1,acc.2 ++ numOpenGots l) := by
  induction l generalizing acc w with
  | nil =>
    rw [numOpenNames, List.map_nil,openPartsFrom_nil]
    simp [numOpenGots]
  | cons x tail ih =>
    obtain ⟨x,e⟩ := x
    change (openPartsFromJ asked ((x,.num e)::numOpenNames tail) acc c w).1 =
      (acc.1,acc.2 ++ (x,({} : Judge.Got)) :: numOpenGots tail)
    rw [openPartsFrom_cons,ih,num_part_got]
    simp [tookPart,List.append_assoc]

/-- Each numeric name contributes a plain default Got, and receives
exactly one delayed gets. No marks originate in numeric names. -/
def numOpenGets (l : List (Nat × NumE)) : J Unit :=
  l.forM fun (x,_) => gets x {}

theorem open_bind_numeric_gots {c : Cx} {r : Found} {marks : List Nat}
    {l : List (Nat × NumE)}
    (plain : ∀ x ∈ l, marky c.D (c.f.types.getD x.1 .void) = false) :
    openBindJ c r marks (numOpenGots l) = numOpenGets l := by
  rw [openBindJ_forM]
  induction l with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨x,e⟩ := x
    have hx := plain (x,e) (by simp)
    have rest := ih (fun y hy => plain y (List.mem_cons_of_mem _ hy))
    change (((x,({} : Judge.Got)) :: numOpenGots tail).forM (openBindOneJ c r marks)) =
      ((numOpenGets ((x,e)::tail)))
    simp only [List.forM,numOpenGets]
    rw [openBindOne_plain hx]
    have eq : (numOpenGots tail).forM (openBindOneJ c r marks) = numOpenGets tail := rest
    rw [eq]
    rfl

/-- This is the judge's state after *all* numeric parts, before any gets. -/
def numOpenMid (c : Cx) (w : W) (p : Place) (l : List (Nat × NumE)) : W :=
  let s := (there p false c w).2
  (openPartsFromJ s.f.asked (numOpenNames l) (false,[]) c s).2

def numOpenStored (c : Cx) (w : W) (p : Place) (l : List (Nat × NumE)) : W :=
  (numOpenGets l c (numOpenMid c w p l)).2

theorem open_numeric_judge {c : Cx} {i : Nat} {w : W} {e : Ev} {p : Place}
    {l : List (Nat × NumE)}
    (hj : (c.f.evs.getD i default).what = .open_ p (numOpenNames l) false)
    (gone : c.f.gone.map (·.getD i []) = some e.gone)
    (plain : ∀ x ∈ l, marky c.D (c.f.types.getD x.1 .void) = false) :
    judgeAfter c i w = (cleanJ e.gone c (numOpenStored c (reset w i) p l)).2 := by
  unfold judgeAfter reset
  rw [gone,open_judge hj]
  unfold openFullJ
  simp only [openPartsJ_eq]
  generalize h0 : {w with gone := [],ends := false,now := i} = w0
  unfold numOpenStored numOpenMid
  simp only [ReaderT.run,StateT.run,bind,ReaderT.bind,StateT.bind,isOwned,ofD,read,readThe,MonadReaderOf.read,ReaderT.read,
    get,getThe,MonadStateOf.get,liftM,monadLift,MonadLift.monadLift,StateT.get,
    pure,ReaderT.pure,StateT.pure]
  generalize hr : there p false c w0 = result
  obtain ⟨r,s⟩ := result
  simp only [Prod.fst,Prod.snd]
  generalize hp : openPartsFromJ s.f.asked (numOpenNames l) (false,[]) c s = result
  obtain ⟨⟨took,gots⟩,s'⟩ := result
  have h := open_parts_numeric_gots c s.f.asked l (false,[]) s
  rw [hp] at h
  simp only [Prod.fst,Prod.snd,List.nil_append,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [Prod.fst,Prod.snd,open_bind_numeric_gots plain,openFinish_no_move]
  rfl

#print axioms num_part_got
#print axioms open_parts_numeric_gots
#print axioms open_bind_numeric_gots
#print axioms open_numeric_judge
end Ku.Event.Revised
