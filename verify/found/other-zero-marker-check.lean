import Ku.Base
open Ku.Base
#eval let p : Place := ⟨.var 0,[]⟩
      let a : At := {o := 0, way := [.idx 0]}
      let s : St := {objs := [{val := .list [.none] 0}],orc := [0]}
      match Part.make s [(0,0)] (some (p,a)) (.lend p false .other) with
      | .bad why => reprStr why | .stop => "stop" | .ok _ => "ok"
