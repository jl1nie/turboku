open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event.Revised

def completeEntry (p : Loaded) : Bool :=
  p.fs.any (fun f => f.name == "main" || f.name.startsWith "t_") &&
    !(p.fs.any (fun f => (f.name == "main" || f.name.startsWith "t_") && f.evs.isEmpty))

def bareSites (p : Loaded) : Nat :=
  p.fs.toList.foldl (fun n f => n + (f.evs.toList.filter
    (fun e => match e.what with | .def_ _ (.bare _) _ => true | _ => false)).length) 0

def changedSlots (p q : Loaded) : Nat :=
  p.fs.toList.zip q.fs.toList |>.foldl (fun n (a,b) =>
    n + (a.types.toList.zip b.types.toList |>.filter (fun (x,y) => x != y)).length +
    (if a.types.size == b.types.size then 0 else 1)) 0

def main (args : List String) : IO Unit := do
  let rows ← IO.FS.readFile (args.getD 0 "")
  let seeds := (args.getD 1 "12").toNat?.getD 12
  let mode := args.getD 2 "old"
  for raw in (rows.splitOn "### ").drop 1 do
    let name := (raw.splitOn "\n").headD ""
    match load raw 1, loadEachCandidate raw 1 with
    | .error _, .error _ => IO.println s!"NO_TREE\t{name}"
    | .ok p, .ok e =>
      if !completeEntry p then
        if completeEntry e then throw (IO.userError s!"different entry tree: {name}")
        IO.println s!"NO_TREE\t{name}"
        continue
      if !completeEntry e then throw (IO.userError s!"candidate entry tree missing: {name}")
      let q := normalizeBareEvents e
      let slots := changedSlots p e
      let bare := bareSites p
      let count := bareSites q
      if count > bare then throw (IO.userError s!"bare count grew: {name}")
      let r := solve p.D p.fs p.code p.globs {atUse := true}
      let held := r.errs.any (fun es => es.any (fun s =>
        (s.splitOn "R8 done while a call, a result or a new value has something else").length > 1 ||
        (s.splitOn "R8 could not complete held-loan closure").length > 1))
      let selected := held || bare > 0 || slots > 0
      if mode == "select" || mode == "select_all" then
        if selected || mode == "select_all" then IO.println s!"SELECT\t{name}\t{held}\t{bare}\t{slots}"
        continue
      let a := if mode == "new" then q else p
      let ans := if mode == "new" then solve a.D a.fs a.code a.globs {atUse := true} else r
      IO.println s!"MACHINE\t{name}\t{ans.errs.all List.isEmpty}\t{a.runs ans seeds 2500}"
    | _,_ => throw (IO.userError s!"load status mismatch: {name}")
