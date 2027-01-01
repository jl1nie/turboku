import Ku.Base
/-! Reads what the compiler writes down of its events (`safe/dump.rs`) and lets the machine run it. -/
namespace Ku.Base
abbrev R := StateM (List String)
def tok : R String := fun l => match l with | t :: r => (t, r) | [] => ("", [])
def nat : R Nat := do return (← tok).toNat!
def fid (names : List String) (s : String) : Nat := (names.findIdx? (· == s)).getD names.length
/-- Read long aggregates without a recursive continuation for each element. -/
def times (n : Nat) (r : R α) : R (List α) := do
  let mut acc := []
  for _ in [:n] do acc := (← r) :: acc
  return acc.reverse
def many (r : R α) : R (List α) := do times (← nat) r
variable (names : List String)
instance : Inhabited Shp := ⟨.num⟩
partial def rShp : R Shp := do match ← tok with | "num" => return .num | "nil" => return .nil | _ => return .cons (← rShp) (← rShp)
def rSel : R Sel := do match ← tok with | "part" => return .part (← nat) | "idx" => return .idx (← nat) | _ => return .in_ (← nat) (← nat) .none
partial def rVal : R Val := do match ← tok with
  | "int" => return .int (← tok).toInt!
  | "junk" => return .junk
  | "tup" => return .tup (← many rVal)
  | "list" => return .list (← many rVal) (← nat)
  | "alt" => return .alt (← nat) (← many rVal)
  | "ref" => let o ← nat; let l ← many rSel; let w ← nat; let s ← nat; let i ← nat; let n ← nat; let b ← nat; let nd ← nat; return .ref o l (w == 1) (if s == 1 then some (i, n) else .none) b (nd == 1)
  | "code" => return .code (fid names (← tok)) (← many do return (← nat, ← nat))
  | _ => return .none
def rIdx : R Idx := do match ← nat with | 0 => return .any | 1 => return .lit (← nat) false | _ => return .var (← nat) false
def rStep : R Step := do match ← tok with
  | "part" => return .part (← nat)
  | "elem" => return .elem (← rIdx)
  | "to" => return .to
  | _ =>
    let t ← nat; let n ← nat
    if (← nat) == 1 then return .in_ t n (some (← rShp)) else return .in_ t n .none
def rPlace : R Place := do
  let r ← tok; let n ← nat
  return ⟨if r == "v" then .var n else .glob n, ← many rStep⟩
def rPart : R Part := do match ← tok with
  | "num" => let a := (← tok).toInt!; return .num (.cut a (← tok).toInt! .any)
  | "lit" => return .num (.lit (← tok).toInt!)
  | "take" => return .take (← rPlace) ((← nat) == 1)
  | "lend" => return .lend (← rPlace) ((← nat) == 1) (match ← nat with | 0 => .one | 1 => .all | _ => .cut)
  | "text" => return .text (← nat)
  | "new" => return .new
  | _ => return .fn (fid names (← tok))
def rMake : R Make := do match ← tok with
  | "same" => return .same | "tup" => return .tup | "empty" => return .empty (← nat) .num | "alt" => return .alt (← nat) | "bare" => return .bare (← nat) | "wrap" => return .wrap (← nat)
  | "own" => return .own (fid names (← tok)) | "mark" => return .mark (fid names (← tok)) (← nat)
  | _ => return .clo (fid names (← tok)) (← many nat)
def rDo : R Do := do match ← tok with
  | "join" => return .join | "either" => return .either | "head" => return .head | "out" => return .out | "point" => return .point
  | "begin" => return .begin_ (← nat) (← rVal names)
  | "def" => return .def_ (← nat) (← rMake names) (← many (rPart names))
  | "put" => return .put (← rPlace) (← nat)
  | "swap" => return .swap (← nat) (← rPlace) (← nat)
  | "fill" => return .fill (← rPlace) (← nat)
  | "look" => return .look (← rPlace) ((← nat) == 1)
  | "aim" => return .aim (← rPlace)
  | "tag" => return .tag (← rPlace)
  | "change" => return .change (← rPlace) .any
  | "open" => return .open_ (← rPlace) (← many do return (← nat, ← rPart names)) ((← nat) == 1)
  | "call" => let r ← nat; let w ← (do if (← tok) == "fn" then return Who.fn (fid names (← tok)) else return .val (← nat)); return .call r w (← many nat)
  | "drop" => return .drop (← nat)
  | "end" => return .end_ (← many nat)
  | "turn" => return .turn (← many nat)
  | "fail" => return .fail (← many nat)
  | _ => return .ret (← many nat).head?
def rPick : R Pick := do match ← tok with
  | "when" =>
    let l ← many (do return (← nat, (← nat) == 1))
    return .when l ((← nat) == 1) .any
  | "tag" => return .tag (← many (many nat))
  | _ => return .any
def rEv : R Ev := do
  let _ ← tok
  let what ← rDo names
  let gone ← many (do return (← nat, (← nat) == 1))
  let to ← many nat
  return { what := what, gone := gone, to := to, by_ := ← rPick }
def rFun : R (String × Fun) := do
  let _ ← tok; let _ ← tok; let name ← tok
  let prim ← (do match ← tok with | "room" => return Prim.room (← nat) | "back" => return .back | "outside" => return .outside | _ => return .no)
  let ps ← many nat; let z ← rVal names
  return (name, { params := ps, zero := z, prim := prim, evs := ← many (rEv names) })
structure Case where
  name : String
  said : String
  pr : Prog
  main : Nat
  fnames : List String
def words (s : String) : List String := (s.splitToList (fun c => c == ' ' || c == '\n')).filter (· ≠ "")
/-- One program: its name, what the compiler says, the global variables and the functions. -/
def Case.read (t : String) : Case :=
  let ls := (t.splitOn "\n")
  let fs := ls.filter (·.startsWith "F ")
  let names := fs.map fun l => ((words l).getD 1 "")
  let gs := (ls.filter (·.startsWith "G ")).map fun l => (rVal names ((words l).drop 2)).1
  let rec go (n : Nat) (l : List String) : List (String × Fun) := match n with | 0 => [] | n+1 => let (f, l) := rFun names l; f :: go n l
  let body := words ("\n".intercalate (ls.filter fun l => l.startsWith "F " || l.startsWith "E "))
  let all := go fs.length body
  { name := ls.getD 0 "", said := ls.getD 1 "", pr := ⟨all.map (·.2), .tup (List.replicate 256 .junk) :: gs⟩, fnames := all.map (·.1), main := (all.findIdx? (·.1 == "main")).getD 0 }
def rand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
def coins : Nat → Nat → List Nat | 0, _ => [] | n+1, s => let s := rand s; (s / 65536) % 60 :: coins n s
/-- Small ones, so that a number that nobody knows is often one that fits. -/
def few : Nat → Nat → List Nat | 0, _ => [] | n+1, s => let s := rand s; [0, 2, 4, 1, 2, 0, 3, 1].getD ((s / 65536) % 8) 0 :: few n s
def Case.runs (c : Case) (seeds steps : Nat) : String :=
  let rs := (List.range seeds).map fun s => c.pr.go steps c.main ((if s % 2 = 0 then coins else few) 400 (s * 7919 + 1)) (s % 2 = 1)
  let bad := rs.filterMap fun | .bad w => some (reprStr w |>.replace "Ku.Base.Why." "") | _ => .none
  let ok := (rs.filter fun | .ok _ => true | _ => false).length
  let lo := (rs.filter fun | .ok (_, st) => st.lost | _ => false).length
  let ch := (rs.filter fun | .ok (_, st) => st.changed | _ => false).length
  s!"{c.name}\t{c.said}\tok {ok} stop {rs.length - ok - bad.length} changed {ch} lost {lo} bad {bad.eraseDups} {bad.length}"
end Ku.Base
