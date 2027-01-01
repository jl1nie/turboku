import Ku.Load
import Ku.Shape
/-! Which events of a dump do not fit their types: one line for each kind, with how many and an example. -/
namespace Ku
partial def Ty.word_ : Ty → Ty
  | .usize => .u16
  | .ptr t => .ptr t.word_ | .lent t m => .lent t.word_ m | .ref t => .ref t.word_ | .arr n t => .arr n t.word_ | .slice t m => .slice t.word_ m | .list n t => .list n t.word_
  | .fn p r => .fn (p.map word_) r.word_ | .clo p r => .clo (p.map word_) r.word_
  | .struct n l => .struct n (l.map word_) | .enum n l => .enum n (l.map word_)
  | t => t
def Defs.words (D : Defs) : Defs := { D with structs := D.structs.map fun s => { s with fields := s.fields.map fun (n, t) => (n, t.word_) }, enums := D.enums.map fun e => { e with variants := e.variants.map fun (n, l) => (n, l.map (·.word_)) } }
end Ku
open Ku Ku.Judge Ku.Cover in
def world (p : Loaded) : World :=
  let f (k : Nat) : FunI := p.fs.getD k default
  let ty (k x : Nat) : Ty := ((f k).types.getD x .void).word_
  { D := p.D.words, ty, params := fun k => (f k).params.map (ty k),
    ret := fun k => match (f k).sig with
      | some s => s.ret.word_
      | none => ((f k).evs.toList.findSome? fun e => match e.what with | .ret (some x) => some (ty k x) | _ => none).getD .void
    globs := p.case.pr.globs.length, glob := fun g => (p.D.globals.getD (g - 1) default).ty.word_ }
/-- The events that somebody gets to. -/
partial def reach (evs : Array Ku.Mean.Node) (todo : List Nat) (seen : Array Bool) : Array Bool := match todo with
  | [] => seen
  | i :: r => if seen.getD i true then reach evs r seen else reach evs ((evs.getD i default).to ++ r) (seen.setIfInBounds i true)
def show_ (t : Ku.Ty) : String := ((reprStr t).replace "\n" " ").replace "Ku.Ty." ""
open Ku Ku.Judge in
def main (a : List String) : IO Unit := do
  let mut all : List (String × Nat × String) := []; let mut n := 0
  for f in a do
    let t ← IO.FS.readFile f
    for c in (t.splitOn "### ").drop 1 do
      match load c 1 with
      | .error _ => continue
      | .ok p =>
        let S := world p
        for (f, k) in p.fs.zipIdx do if f.prim == .no then
         let seen := reach f.evs [0] (f.evs.map fun _ => false)
         for (e, i) in f.evs.zipIdx do if seen.getD i false then
          n := n + 1
          if let some w := Shape.ev S k (Mean.machineWhat p.D f.types e.what) then
            let w : String := if (f.name.splitOn ".").length > 1 && f.name.front.isLower && !(f.name.contains '_') then "lib " ++ f.name else w ++ (if (f.types.any fun t => p.D.some_ (fun | .ptr _ => true | _ => false) Defs.deep t) then " (with pointers)" else "") ++ (if (f.name.splitOn ".").length > 1 && !(f.name.startsWith "t_") then " lib " ++ f.name else "")
            let ex := s!"{p.name} / {f.name} #{i}: {(reprStr e.what).replace "\n" " " |>.replace "Ku.Base." ""} types {match e.what with | .def_ x .. | .put _ x | .ret (some x) => show_ (S.ty k x) | .open_ _ l _ => " ".intercalate (l.map fun (q : Nat × Base.Part) => show_ (S.ty k q.1)) | .call r (.fn j) l => show_ (S.ty k r) ++ " <- " ++ " ".intercalate (l.map fun q => show_ (S.ty k q)) ++ " for " ++ show_ (S.ret j) ++ " <- " ++ " ".intercalate ((S.params j).map show_) | _ => ""} ret {show_ (S.ret k)}"
            all := match all.lookup w with | some (m, y) => (w, m + 1, if (y.splitOn "\n").length < 4 && !((y.splitOn s!"/ {f.name} ").length > 1) then y ++ "\n    " ++ ex else y) :: all.filter (·.1 != w) | none => (w, 1, ex) :: all
  IO.println s!"events {n}"
  for (w, m, ex) in all do IO.println s!"{m}\t{w}\t{ex.take 1500}"
