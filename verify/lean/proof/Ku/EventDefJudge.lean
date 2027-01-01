import Ku.EventDefBuild
namespace Ku.Event.Revised
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true

def defPtr (c : Cx) (x : Nat) : Bool :=
  match c.f.types.getD x .void with | .ptr _ => true | _ => false

def defMetadata (x : Nat) (ps : List Part) (gs : List Judge.Got) (all : List Nat) : J Judge.Got := do
  let G := mergedGot gs all
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  return if addr || int then {G with v := {G.v with loans := [loan .raw true]}} else G

def defPrepare (c : Cx) (x : Nat) (extra : Bool) (ps : List Part) : J Judge.Got := do
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  defMetadata x ps gs all

def defTail (c : Cx) (x : Nat) (how : Make) (ps : List Part) (known : Num.State) : J Unit := do
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()

def defOrdinary : Make → Prop
  | .mark .. | .clo .. => False
  | _ => True

def defOrdinaryRun (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let ptr := match c.f.types.getD x .void with | .ptr _ => true | _ => false
  let known := (← get).f.nums
  let gs ← ps.mapM fun p => match p with | .lend q w as => if extra then lend q w false .other else lend q w false as ptr | _ => part p
  let all ← allMarks
  let g := match gs with | [] => { sure := all } | a :: r => r.foldl Got.and a
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  gets x (if addr || int then { g with v := { g.v with loans := [loan .raw true] } } else g)
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()
  cleanJ gone

theorem def_ordinary_does {e : Mean.Node} {gone : List (Nat × Bool)} {x : Nat}
    {how : Make} {ps : List Part} (hj : e.what = .def_ x how ps)
    (ordinary : defOrdinary how) :
    Judge.does e (some gone) = defOrdinaryRun e.extra x how ps gone := by
  unfold Judge.does defOrdinaryRun
  rw [hj]
  cases how <;> try cases ordinary
  all_goals funext c w; rfl

#print axioms def_ordinary_does

def defOrdinaryRunParts (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) : J Unit := do
  let c ← read
  let known := (← get).f.nums
  let gs ← defPartsJ extra (defPtr c x) ps
  let all ← allMarks
  let g := mergedGot gs all
  let addr := (deref (← ty x)).isSome && ps.any fun | .num _ => true | _ => false
  let int ← ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false
  let n := match how, ps with | .same, [.num (.lit n)] => some n | _, _ => none
  gets x (if addr || int then { g with v := { g.v with loans := [loan .raw true] } } else g)
  if x < c.f.names.size then says x n else upd fun f => { f with lit := n.map (x, ·) }
  match how, ps with
  | .same, [.num n] => counts known x n
  | .same, [.take ⟨.var y, []⟩ _] => countsAs known x y
  | .same, [.lend ⟨.var y, [.to]⟩ _ .all] => countsAs known x y
  | .same, [.text n] => counts known x (.lit n)
  | _, _ => pure ()
  cleanJ gone

theorem def_ordinary_parts (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) :
    defOrdinaryRun extra x how ps gone = defOrdinaryRunParts extra x how ps gone := by
  rfl

#print axioms def_ordinary_parts


theorem def_ordinary_split (extra : Bool) (x : Nat) (how : Make) (ps : List Part) (gone : List (Nat × Bool)) :
    defOrdinaryRunParts extra x how ps gone = (do
      let c ← read
      let known := (← get).f.nums
      let G ← defPrepare c x extra ps
      gets x G
      defTail c x how ps known
      cleanJ gone : J Unit) := by
  funext c w
  simp only [defOrdinaryRunParts,defPrepare,defMetadata,defTail,
    bind,ReaderT.bind,StateT.bind,pure,ReaderT.pure,StateT.pure,
    read,readThe,MonadReaderOf.read,ReaderT.read,get,getThe,MonadStateOf.get,StateT.get,
    modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,liftM,monadLift,MonadLift.monadLift]
  generalize hpart : defPartsJ extra (defPtr c x) ps c w = pp
  obtain ⟨gs,u0⟩ := pp
  dsimp only
  generalize hm : allMarks c u0 = mm
  obtain ⟨marks,u1⟩ := mm
  dsimp only
  generalize ht : ty x c u1 = tt
  obtain ⟨t,u2⟩ := tt
  dsimp only
  generalize hi : (ps.anyM fun | .take p _ => do return (deref (← ty x)).isSome && (← find p).ty.int | _ => return false : J Bool) c u2 = ii
  obtain ⟨b,u3⟩ := ii
  dsimp only
  by_cases hx : x < c.f.names.size
  all_goals simp only [hx,ite_true,ite_false,ReaderT.bind,StateT.bind,ReaderT.pure,StateT.pure,bind,pure]
  all_goals try rfl
  all_goals split <;> try rfl
  all_goals repeat' first | rfl | split
  all_goals rfl

#print axioms def_ordinary_split

end Ku.Event.Revised
