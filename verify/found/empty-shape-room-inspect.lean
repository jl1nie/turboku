import Ku.Load
import Ku.EventSettledCheck
open Ku Ku.Judge Ku.Event.Revised Ku.Base
def main (a : List String) : IO Unit := do
  let raw ← IO.FS.readFile (a.getD 0 "")
  let .ok p := load ((raw.splitOn "### ").getD 1 raw) 1 | throw (IO.userError "dump")
  let r := solve p.D p.fs p.code p.globs {atUse := true}
  IO.println s!"judge verdict {r.errs.all List.isEmpty}"
  for (f,k) in p.fs.zipIdx do
    if f.prim != .no then continue
    let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := r.t,me := k,f,o := {atUse := true},nums := true}
    for (e,i) in f.evs.zipIdx do
      if !storageRoomCheck c e then
        match e.what with
        | .begin_ x v => IO.println s!"{f.name} #{i} x{x} type={reprStr (f.types.getD x .void)}"
        | .def_ x _ _ => IO.println s!"{f.name} #{i} x{x} type={reprStr (f.types.getD x .void)}"
        | _ => pure ()
