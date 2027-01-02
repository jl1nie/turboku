import KuCore.Read
import Why
/-! fuzz PROGRAMS: for each line `NAME<tab>program of the core` it says `NAME<tab>takes or the rules that refuse it<tab>what the machine
does<tab>the questions of the rules that came up`. The machine ends with the numbers in global variable 0, as many as global variable 1 says. -/
open KuCore

def cells : Val → List Int
  | .pair (.num n) b => n :: cells b
  | _ => []
def ended (P : Prog) (m n fog : Nat) : String :=
  match P.run (fun n => (n * 7919 : Nat) % 23) (fun t a k => (t * 31 + a.way.length * 7 + k * 5 + fog : Nat) % 251) (places P m) (turn P m) n with
  | .ok _ σ => match σ.cell 0, σ.cell 1 with
    | some v, some (.num k) => " ".intercalate ("done" :: ((cells v).take k.toNat).map toString)
    | _, _ => "done ?"
  | .stop => "stop" | .broken => "BROKEN" | .fuel => "fuel"
/-- `done*`: it tells numbers that nobody knows. With one or two places for each kind of node nothing may break either; but what comes out is
compared with what the compiler makes where no node is where one was before. -/
def runs (P : Prog) : String :=
  if !P.nodes.isEmpty && (ended P 1 200 3 == "BROKEN" || ended P 2 200 3 == "BROKEN") then "BROKEN" else
  let a := ended P 500 2000 3
  if a.startsWith "done" && ended P 500 2000 90 != a then "done*" ++ a.drop 4 else a

/-- What a global variable starts with where the form does not say it (theirs.py): zero, and what has none is not there. -/
def zero : Ty → Val
  | .int .. | .bool => .num 0 | .unit => .unit | .slice .. => .nil | .pair a b => .pair (zero a) (zero b) | .alt a b => .tag a b false (zero a)
  | .arr n t => n.fold (fun _ _ r => .pair (zero t) r) .unit | .list n t => .gap n t true | .own n t => .pair (.mark n) (zero t) | _ => .junk
def started (P : Prog) : Prog := { P with globs := P.globs.map fun G => if G.init == .unit then { G with init := zero G.ty } else G }

def main (args : List String) : IO Unit := do
  let h ← IO.FS.Handle.mk args[0]! .read
  let out ← IO.getStdout
  repeat do
    let l ← h.getLine
    if l.isEmpty then break
    match l.trimAsciiEnd.toString.splitOn "\t" with
    | [n, p] =>
      match readProg p with
      | .error e => out.putStrLn s!"{n}\tunread {e}"
      | .ok P =>
        let P := started P
        let (no, seen) := KuWhy.why P
        let inits := P.globs.all (fun G => initOk P G.ty G.init)
        -- `rules`: only what the rules say, by this copy.
        let same := args.length > 1 || P.fns.all (fnOk true P) == no.isEmpty
        let v := if !same then "DIFFERENT COPY" else if no.isEmpty then (if !inits then "init" else if args.length > 1 || P.taken then "takes" else "main") else ";".intercalate (no.map fun (i, e) => s!"{i} {e}")
        out.putStrLn s!"{n}\t{v}\t{if args.length > 1 then "-" else runs P}\t{";".intercalate seen.toList}"
    | _ => out.putStrLn "? line"
