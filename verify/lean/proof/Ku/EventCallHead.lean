import Ku.EventArgs
import Ku.EventSet

namespace Ku.Event
open Ku.Base Ku.Judge Ku.Cover
set_option autoImplicit true
set_option maxHeartbeats 200000

/-- Exact judge-side call prefix, parameterized by the continuation.
G/H are responsible for callAll's table/arena effect. -/
def callThen {α : Type} (f : Who) (args : List Nat)
    (tail : (Ku.Judge.Got × Bool) → J α) : J α := do
  let c ← read
  let isClo (x : Nat) : Bool := match c.f.types.getD x .void with | .clo .. => true | _ => false
  let known := (← get).f.nums
  let spans : List (Option Num.Span) := args.map fun a => match c.f.types.getD a .void with
    | .slice .. => (known.spanOf (.len a)).or (some (0, 65535)) | t => if t.int then (known.spanOf (.var a)).or (some t.range) else none
  let gs ← args.mapM hand
  args.forM used
  let via ← match f with | .val x => pure ((← vf x).loans.map fun l => { l with by_ := un l.by_ [x] }) | _ => pure []
  let ks ← match f with
    | .fn k => pure [k]
    | .val x => do
      usable x
      let v ← vf x
      discard <| deep v.loans
      for l in v.loans do if let .out p 1 := l.loc then if isClo p then tell fun s => { s with calls := un s.calls [p] }
      pure v.codes
  if let .fn k := f then match (c.fs.getD k default).prim with
    | .room t =>
      upd fun f => { f with last := if onlyArena c.D t then [(Loc.glob 0, t)] else match gs with | a :: _ => a.v.loans.map fun l => (l.loc, t) | [] => [] }
      let a := (← get).f.last
      tell fun s => { s with last := un s.last a, rooms := un s.rooms a }
    | .back => for a in gs do a.marks.forM back
    | _ => pure ()
  if c.nums then for k in ks do modify fun w => { w with gives := w.gives ++ [(k, (c.fs.getD k default).params.zip spans)] }
  if ks.isEmpty && c.nums && (c.t.given.getD c.me none).isSome then err "R8 nobody knows which function is called here"
  let result ← callAll ks gs via
  tail result

def callTail (r : Nat) (result : Ku.Judge.Got × Bool) (gone : List (Nat × Bool)) : J Unit := do
  let (g, comes) := result
  upd fun f => { f with asked := none }
  if comes then gets r g else setV r {}
  if !comes then modify fun w => { w with ends := true }
  cleanJ gone

theorem call_judge {node : Ku.Mean.Node} {r : Nat} {f : Who} {args : List Nat}
    (h : node.what = .call r f args) (gone : List (Nat × Bool)) :
    Ku.Judge.does node (some gone) = callThen f args (fun result => callTail r result gone) := by
  unfold Ku.Judge.does callThen callTail cleanJ
  rw [h]
  all_goals rfl

def callHead (f : Who) (args : List Nat) : J (Ku.Judge.Got × Bool) :=
  callThen f args pure

theorem j_bind_ite {α β : Type} (p : Prop) [Decidable p] (a b : J α) (k : α → J β) :
    ((if p then a else b) >>= k) = (if p then a >>= k else b >>= k) := by split <;> rfl

theorem callThen_seq {α : Type} (f : Who) (args : List Nat)
    (tail : (Ku.Judge.Got × Bool) → J α) :
    callThen f args tail = (callHead f args >>= tail) := by
  unfold callHead callThen
  cases f <;> simp only [bind_assoc,j_bind_ite,pure_bind]
  case fn k =>
    congr 1
    funext c
    congr 1
    funext w
    congr 1
    funext gs
    congr 1
    funext u
    cases e : (c.fs.getD k default).prim <;> simp only [bind_assoc,j_bind_ite,pure_bind] <;> rfl

#print axioms callThen_seq
#print axioms call_judge
end Ku.Event
