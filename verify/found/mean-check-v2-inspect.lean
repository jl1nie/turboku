import Ku.Load
import Ku.EventSettledCheck
open Ku Ku.Base Ku.Judge Ku.Event.Revised Ku.Cover

def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.headD "")
  let raw := ((t.splitOn "### ").drop 1).headD ""
  match load raw 1 with
  | .error e => IO.println e
  | .ok p =>
    for (f,k) in p.fs.zipIdx do
      if f.name == "mkc" || f.name == "mkd" then
        let c : Cx := {D:=p.D,fs:=p.fs,code:=p.code,t:=default,me:=k,f}
        let e := f.evs.getD 2 default
        IO.println s!"{f.name}: type0={reprStr (f.types.getD 0 .void)} mean={reprStr e.what} machine={reprStr (Mean.machineWhat p.D f.types e.what)}"
        if let .list _ u := f.types.getD 0 .void then
          IO.println s!"element={reprStr u} numbers={p.D.numbers Defs.deep u} isNum={isNum u} check={settledEventBad c e}"
