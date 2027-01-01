open Ku Ku.Base Ku.Judge Ku.Event.Revised

def main (args : List String) : IO Unit := do
  let mut n := 0; let mut skipped := 0; let mut acc := 0
  let mut funcs := 0; let mut sites := 0
  for file in args do
    for row in ((← IO.FS.readFile file).splitOn "### ").drop 1 do
      match load row 1 with
      | .error _ => skipped := skipped+1
      | .ok p =>
        if !p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") ||
            p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty) then
          skipped := skipped+1
          continue
        n := n+1
        let r := solve p.D p.fs p.code p.globs {atUse := true}
        if !r.errs.all List.isEmpty then continue
        acc := acc+1
        let xs := functionScope p
        for (f,k) in p.fs.zipIdx do
          if !xs.contains k || f.prim != .no || f.evs.isEmpty then continue
          let c : Cx := {D := p.D,fs := p.fs,code := p.code,t := r.t,me := k,f,o := {atUse := true},nums := true}
          let l := r.gone.getD k #[]
          let (w,g,checked,bad) := flowReplay (withoutGone c) l
          let auto := flow (withoutGone c)
          let fixed := flow (withGone c l)
          funcs := funcs+1
          sites := sites+checked
          if auto != (w,g) then throw (IO.userError s!"instrumented flow mismatch {p.name} {f.name}")
          if fixed != auto || !bad.isEmpty || g != l then
            IO.println s!"REPLAY_MISMATCH {p.name} {f.name} fixed={fixed == auto} gone={g == l} sites={reprStr bad}"
            throw (IO.userError "STOP cleanup replay mismatch")
  IO.println s!"SUM programs {n} skipped {skipped} accepted {acc} functions {funcs} finalSites {sites} bad 0"
