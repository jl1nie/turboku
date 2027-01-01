import Ku.EventScope

/-! # The programs that the whole proof is for first

`scopeOut p` names what keeps a program out of it; `Scope p` is that there is nothing. It is a computation on the program alone. Out are
arenas with their nodes and marks, closures and functions as values, pointers of the source, and functions of which only a promise is known (`isExternalScope`):
what F, G, H and I have to show for the others is less. What is looked at is what runs: the functions that `main` gets to, their variables,
and the global variables that they name. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Event.Revised
set_option autoImplicit false

/-- What in a type keeps it out. -/
def tyOut (D : Defs) (t : Ty) : List String :=
  let has (q : Ty → Bool) := D.some_ q Defs.deep t
  (if has (fun | .ptr _ => true | _ => false) then ["a pointer of the source"] else []) ++
  (if has (fun | .clo .. => true | _ => false) then ["a closure"] else []) ++
  (if has (fun | .fn .. => true | _ => false) then ["a function as a value"] else []) ++
  (if has (fun t => isArena D t || (Mean.isMark D t).isSome) then ["an arena or a mark"] else []) ++
  (if has (fun | .ref _ => true | _ => false) then ["a node"] else [])

def partOut : Part → List String
  | .new => ["a node"]
  | .fn _ => ["a function as a value"]
  | _ => []

/-- A step that only a pointer of the source makes. -/
def placeOut (p : Place) : List String := if p.way.any (fun | .elem .near => true | _ => false) then ["a pointer of the source"] else []

def whatOut : Do → List String
  | .def_ _ how l => (match how with | .clo .. => ["a closure"] | .mark .. => ["an arena or a mark"] | _ => []) ++ l.flatMap partOut ++
      l.flatMap fun | .take p _ | .lend p _ _ => placeOut p | _ => []
  | .open_ p l _ => placeOut p ++ l.flatMap fun x => partOut x.2
  | .put p _ | .swap _ p _ | .fill p _ | .look p _ | .aim p | .tag p | .change p _ => placeOut p
  | .call _ (.fn _) _ => []
  | .call .. => ["a function as a value"]
  | _ => []

def placesOf : Do → List Place
  | .def_ _ _ l => l.filterMap fun | .take p _ | .lend p _ _ => some p | _ => none
  | .open_ p _ _ | .put p _ | .swap _ p _ | .fill p _ | .look p _ | .aim p | .tag p | .change p _ => [p]
  | _ => []

/-- The global variables that it names; 0 is the memory that nobody names. -/
def globsOf (e : Do) : List Nat := (placesOf e).filterMap fun p => match p.root with | .glob g => some g | _ => none

def funOut (p : Loaded) (k : Nat) : List String :=
  let f := p.fs.getD k default
  if f.prim != .no || isExternalScope f then ["a function with a promise: " ++ f.name]
  else if f.evs.isEmpty then ["no tree: " ++ f.name]
  else
    (if f.caught.isEmpty then [] else ["a closure"]) ++ f.types.toList.flatMap (tyOut p.D) ++
    f.evs.toList.flatMap fun e => whatOut e.what ++ (globsOf e.what).flatMap fun g => if g == 0 then ["memory without a name"] else tyOut p.D (p.D.globals.getD (g - 1) default).ty

def scopeOut (p : Loaded) : List String :=
  let xs := functionScope p
  ((if functionScopeCheck p xs then [] else ["the functions are not all found"]) ++ xs.flatMap (funOut p)).eraseDups

def Scope (p : Loaded) : Bool := (scopeOut p).isEmpty

/-- Owners are in the scope; whoever leaves them out first asks for this too. -/
def NoOwner (p : Loaded) : Bool := (functionScope p).all fun k => (p.fs.getD k default).types.toList.all fun t => !p.D.own t

end Ku.First
