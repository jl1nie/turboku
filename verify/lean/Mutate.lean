import Ku.TypedRead
/-! Are the rules of types strict enough? Changes one thing in the typed tree of a function that is right, and counts what the rules
say. What still passes is shown, by kind of change. -/
namespace Ku.Mutate
/-- Counts down; what stands at 0 is changed. -/
abbrev S := StateM (Nat × String)
def here (what : String) (x y : α) : S α := do
  let (n, w) ← get
  if n = 1 then set (0, what); return y
  if n ≤ 1 then return x
  set (n - 1, w); return x
def other : Ty → Ty
  | .u8 => .bool | .bool => .u8 | .u16 | .usize => .u8 | .i16 => .u16 | .void => .u8 | .ptr t => .lent t true | .lent t m => if m then .lent (.arr 1 t) m else .lent t true | .ref t => .ptr t
  | .slice t m => if m then .slice (.ptr t) m else .slice t true | .arr n t => .arr (n + 1) t | .list n t => .list (n + 1) t | .struct n l => .struct (n + 1) l | .enum n l => .enum (n + 1) l
  | .fn p r => .fn (.u8 :: p) r | .clo p r => .fn p r | t => .ptr t
mutual
partial def te : TE → S TE | .mk k t => do let k ← tek k; return .mk k (← here (kindOf k) t (other t))
partial def kindOf : TEK → String
  | .int _ => "type of int" | .local _ => "type of local" | .global _ => "type of global" | .str _ => "type of str" | .deref _ => "type of deref" | .index .. => "type of index" | .field .. => "type of field"
  | .bin .. => "type of bin" | .un .. => "type of un" | .cast _ => "type of cast" | .call .. => "type of call" | .addr .. => "type of addr" | .make .. => "type of make" | .replace .. => "type of replace"
  | .func _ => "type of func" | .callP .. => "type of callP" | .closure _ => "type of closure" | .plain _ => "type of plain" | .at_ | .is_ => "" | .do_ .. => "type of do" | .slice .. => "type of slice"
  | .half .. => "type of half" | .empty => "type of empty" | .panic _ => "type of panic" | .check .. => "type of check" | .show_ .. => "type of show"
partial def tek (k : TEK) : S TEK := do match k with
  | .int n => return .int (← here "number +70000" n (n + 70000))
  | .local v => return .local (← here "local +1" v (v + 1))
  | .global v => return .global (← here "global +1" v (v + 1))
  | .str n => return .str (← here "text +1000" n (n + 1000))
  | .deref a => return .deref (← te a)
  | .index a i p => return .index (← te a) (← te i) (← here "index in place" p !p)
  | .field a n => return .field (← te a) (← here "field +1" n (n + 1))
  | .bin o a b => return .bin (← here "operator" o (if o = .eq then .add else .eq)) (← te a) (← te b)
  | .un o a => return .un (← here "operator" o (if o = .lNot then .neg else .lNot)) (← te a)
  | .cast a => return .cast (← te a)
  | .call f l => do let l ← args l; return .call (← here "function +1" f (f + 1)) l
  | .addr a m => do let a ← te a; return .addr a (← here "& or &mut" m !m)
  | .make v l => do let l ← args l; return .make (← here "variant" v (match v with | some n => some (n + 1) | none => some 0)) l
  | .replace a b => return .replace (← te a) (← te b)
  | .func f => return .func (← here "function +1" f (f + 1))
  | .callP f l => return .callP (← te f) (← args l)
  | .closure n => return .closure (← here "closure +1" n (n + 1))
  | .plain a => return .plain (← te a)
  | .do_ b e => return .do_ (← block b) (← te e)
  | .slice a b => return .slice (← te a) (← te b)
  | .half a b => return .half (← te a) (← here "half" b !b)
  | .panic a => return .panic (← te a)
  | .check a b e => return .check (← te a) (← te b) e
  | .show_ a h l => return .show_ (← te a) h (← args l)
  | .at_ | .is_ | .empty => return k
partial def args (l : List TE) : S (List TE) := do let l ← l.mapM te; here "one value less" l (l.drop 1) >>= fun x => return (if l.isEmpty then l else x)
partial def block (l : List TS) : S (List TS) := do let l ← l.mapM ts; return l
partial def binds (l : List (Nat × Nat)) : S (List (Nat × Nat)) := l.mapM fun (v, n) => do return (← here "name of a part" v (v + 1), ← here "part +1" n (n + 1))
partial def ts (s : TS) : S TS := do match s with
  | .update a b => return .update (← te a) (← te b)
  | .init a b => return .init (← te a) (← te b)
  | .set a b => return .set (← te a) (← te b)
  | .expr a => return .expr (← te a)
  | .if_ c a b => return .if_ (← te c) (← block a) (← block b)
  | .while_ c b => return .while_ (← te c) (← block b)
  | .loop b s => return .loop (← block b) (← here "loop that stays" s !s)
  | .steps c f a b => return .steps (← c.mapM te) f (← block a) (← block b)
  | .for_ v a b l => return .for_ v (← te a) (← te b) (← block l)
  | .each p v a n l => return .each p v (← te a) (← here "length of each" n (n + 1)) (← block l)
  | .match_ e l o f => return .match_ (← te e) (← l.mapM fun (k, b) => do return (← keys k, ← block b)) (← block o) (← here "full" f !f)
  | .matchE e l o f => return .matchE (← te e) (← l.mapM fun (k, v, b) => do return (← keys k, ← binds v, ← block b)) (← block o) (← here "full" f !f)
  | .return_ e => do let e ← e.mapM te; return .return_ (← here "return" e (match e with | some _ => none | none => some (.mk (.int 0) .u8)))
  | .take e l => return .take (← te e) (← binds l)
  | .end_ l => return .end_ (← here "end of nothing" l [])
  | .break_ | .continue_ | .never | .fail | .decl _ | .point _ => return s
partial def keys (l : List Int) : S (List Int) := l.mapM fun k => here "key +300" k (k + 300)
end
end Ku.Mutate
open Ku Ku.Mutate in
def main (a : List String) : IO Unit := do
  let t ← IO.FS.readFile (a.getD 0 "")
  let step := (a.getD 1 "7").toNat!
  let mut l : List (String × Nat × Nat × String) := []
  for c in (t.splitOn "### ").drop 1 do
    if let .ok p := Whole.read c then for f in p.fns do if (Fn.ok p.defs f).isOk then
      let total := 1000000000 - (((block f.body).run (1000000000, "")).2.1)
      let mut n := 1 + (f.id % step)
      while n ≤ total do
        let (b, _, what) := (block f.body).run (n, "")
        let r := Fn.ok p.defs { f with body := b }
        let (x, y, e) := (l.lookup what).getD (0, 0, "")
        l := (what, x + 1, (if r.isOk then y + 1 else y), if r.isOk && e = "" then s!"{(c.splitOn "\n").headD ""} {(p.defs.sigs.getD f.id default).name} {n}" else e) :: l.filter (·.1 ≠ what)
        n := n + step
  for (w, x, y, e) in l.toArray.qsort (fun a b => a.2.2.1 > b.2.2.1) do IO.println s!"{w}\tchanged {x}\tstill taken {y}\t{e}"
