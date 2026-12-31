import Ku.Types
import Ku.SyntaxRead
/-! Reads the typed tree as `safe/dump.rs` writes it. -/
namespace Ku
open Syntax (D M dOne str int nat bool list opt pair fst binOp unOp lend)
partial def rTy : D → M Ty
  | .wd "U8" => .ok .u8 | .wd "I8" => .ok .i8 | .wd "U16" => .ok .u16 | .wd "I16" => .ok .i16 | .wd "U32" => .ok .u32 | .wd "I32" => .ok .i32
  | .wd "Usize" => .ok .usize | .wd "Bool" => .ok .bool | .wd "Void" => .ok .void
  | .cs "Ptr" [t] => .ptr <$> rTy t | .cs "Lent" [t, m] => return .lent (← rTy t) (← bool m) | .cs "Ref" [t] => .ref <$> rTy t
  | .cs "Arr" [n, t] => return .arr (← nat n) (← rTy t) | .cs "Slice" [t, m] => return .slice (← rTy t) (← bool m) | .cs "List" [n, t] => return .list (← nat n) (← rTy t)
  | .cs "Fn" [f] => return .fn (← sig f).1 (← sig f).2 | .cs "Clo" [f] => return .clo (← sig f).1 (← sig f).2
  | .cs "Struct" [n, l] => return .struct (← nat n) (← list rTy l) | .cs "Enum" [n, l] => return .enum (← nat n) (← list rTy l)
  | .cs "Param" [n] => .param <$> nat n | .cs "Var" [n] => .var <$> nat n
  | d => .error s!"Ty {d.nm}"
where sig (d : D) : M (List Ty × Ty) := do return (← list rTy (← d.get "params"), ← rTy (← d.get "ret"))
def kind (d : D) : M Kind := match d.nm with | "Named" => .ok .named | "Walks" => .ok .walks | "Kept" => .ok .kept | "Made" => .ok .made | n => .error s!"Kind {n}"
mutual
partial def te (d : D) : M TE := do return .mk (← tek (← d.get "k")) (← rTy (← d.get "ty"))
partial def tek : D → M TEK
  | .cs "Int" [n] => .int <$> int n | .cs "Local" [n] => .local <$> nat n | .cs "Global" [n] => .global <$> nat n | .cs "Str" [n] => .str <$> nat n
  | .cs "Deref" [a] => .deref <$> te a
  | .cs "Index" [a, i, p] => return .index (← te a) (← te i) (← bool p)
  | .cs "Field" [a, n] => return .field (← te a) (← nat n)
  | .cs "Bin" [o, a, b] => return .bin (← binOp o) (← te a) (← te b)
  | .cs "Un" [o, a] => return .un (← unOp o) (← te a)
  | .cs "Cast" [a] => .cast <$> te a
  | .cs "Call" [f, l] => return .call (← nat f) (← list te l)
  | .cs "Addr" [a, m] => return .addr (← te a) (← bool m)
  | .cs "Make" [v, l] => return .make (← opt nat v) (← list te l)
  | .cs "Replace" [a, b] => return .replace (← te a) (← te b)
  | .cs "Func" [n] => .func <$> nat n
  | .cs "CallP" [f, l] => return .callP (← te f) (← list te l)
  | .cs "Closure" [n] => .closure <$> nat n
  | .cs "Plain" [a] => .plain <$> te a
  | .cs "At" _ => .ok .at_ | .cs "Is" _ => .ok .is_
  | .cs "Do" [b, e] => return .do_ (← list ts b) (← te e)
  | .cs "Slice" [a, b] => return .slice (← te a) (← te b)
  | .cs "Half" [a, b] => return .half (← te a) (← bool b)
  | .wd "Empty" => .ok .empty
  | .cs "Panic" [a] => .panic <$> te a
  | .cs "Check" [a, b, e] => return .check (← te a) (← te b) (← bool e)
  -- One that the compiler left out.
  | .cs "Sure" [a, b, e] => do let a ← te a; return .check (.mk (.do_ [] a) a.ty) (← te b) (← bool e)
  | .cs "Show" [a, h, l] => return .show_ (← te a) (← opt int h) (← list te l)
  | d => .error s!"TEK {d.nm}"
partial def ts : D → M TS
  | .cs "Update" [a, b] => return .update (← te a) (← te b)
  | .cs "Init" [a, b] => return .init (← te a) (← te b)
  | .cs "Set" [a, b] => return .set (← te a) (← te b)
  | .cs "Expr" [a] => .expr <$> te a
  | .cs "If" [c, a, b] => return .if_ (← te c) (← list ts a) (← list ts b)
  | .cs "While" [c, b] => return .while_ (← te c) (← list ts b)
  | .cs "Loop" [b, s] => return .loop (← list ts b) (← bool s)
  | .cs "Steps" [c, f, a, b] => return .steps (← opt te c) (← bool f) (← list ts a) (← list ts b)
  | .cs "For" [v, a, b, l] => return .for_ (← nat v) (← te a) (← te b) (← list ts l)
  | .cs "Each" [p, v, a, n, l] => return .each (← nat p) (← opt nat v) (← te a) (← nat n) (← list ts l)
  | .cs "Match" [e, l, o, f] => return .match_ (← te e) (← list (pair (list int) (list ts)) l) (← list ts o) (← bool f)
  | .cs "MatchE" [e, l, o, f] =>
    let arm : D → M (List Int × List (Nat × Nat) × List TS) := fun | .cs "" [a, b, c] => do return (← list int a, ← list (pair nat nat) b, ← list ts c) | _ => .error "arm"
    return .matchE (← te e) (← list arm l) (← list ts o) (← bool f)
  | .wd "Break" => .ok .break_ | .wd "Continue" => .ok .continue_
  | .cs "Return" [e] => .return_ <$> opt te e
  | .cs "Take" [e, l] => return .take (← te e) (← list (pair nat nat) l)
  | .wd "Never" => .ok .never | .wd "Fail" => .ok .fail
  | .cs "Decl" [v] => .decl <$> nat v | .cs "End" [l] => .end_ <$> list nat l | .cs "Point" [n] => .point <$> nat n
  | d => .error s!"TS {d.nm}"
end
def lvar : D → M LVar
  | .cs "" [n, k, t, m, l, v, p, c] => return ⟨← str n, ← kind k, ← rTy t, ← bool m, ← lend l, ← nat v, ← bool p, ← bool c⟩
  | _ => .error "variable"
def clo : D → M Clo
  | .cs "" [p, ps, b, s, c] => return ⟨← nat p, ← list nat ps, ← list ts b, ← rTy.sig s, ← list nat c⟩
  | _ => .error "closure"
def fn : D → M Fn
  | .cs "" [i, p, v, b, c, t] => return ⟨← nat i, ← nat p, (← list lvar v).toArray, ← list ts b, (← list clo c).toArray, (← list nat t).toArray⟩
  | _ => .error "function"
def structDef (d : D) : M StructDef := do
  return ⟨← str (← d.get "name"), (← list str (← d.get "params")).length, ← list (pair str rTy) (← d.get "fields"), ← bool (← d.get "own"), ← opt nat (← d.get "drop"), ← opt nat (← d.get "next"), ← bool (← d.get "node"), ← opt nat (← d.get "room")⟩
def enumDef (d : D) : M EnumDef := do
  return ⟨← str (← d.get "name"), (← list str (← d.get "params")).length, ← list str (← d.get "common"), ← list (pair str (list rTy)) (← d.get "variants"), ← bool (← d.get "node"), ← opt nat (← d.get "room")⟩
def global : D → M Global | .cs "" (n :: t :: m :: _) => return ⟨← str n, ← rTy t, ← bool m⟩ | _ => .error "global"
def sigOf : D → M Sig
  | .cs "" [n, s, .cs "" [a, b, c, d], f] => return ⟨← str n, (← rTy.sig s).1, (← rTy.sig s).2, ← bool a, ← bool b, ← bool c, ← bool d, ← opt (list nat) f⟩
  | _ => .error "sig"
structure Whole where
  tree : Syntax.Program
  defs : Defs
  fns : List Fn
  /-- the same functions as the last pass sees them: words, names for values that may have to be cleaned up, points -/
  last : List Fn
/-- One program of a dump. -/
def Whole.read (t : String) : M Whole := do
  let ls := t.splitOn "\n"
  let get (k : String) := (ls.filter (·.startsWith k)).map fun l => (dOne (((l.drop k.length).toString.splitOn " ").filter (· ≠ ""))).1
  let d : Defs := ⟨(← (get "YS ").mapM structDef).toArray, (← (get "YE ").mapM enumDef).toArray, (← (get "YG ").mapM global).toArray, (← (get "YF ").mapM sigOf).toArray⟩
  -- Which checks were left out: `R` has one letter for each, in the order in which they stand in the tree.
  let left := (ls.filter (·.startsWith "R ")).filterMap fun l => match l.splitOn " " with | [_, f, w] => some (f, w.toList) | _ => none
  let sure (l : String) : String := match left.lookup ((l.splitOn " ").filter (· ≠ "") |>.getD 2 "") with
    | some w => match l.splitOn "Check (" with
      | [] => l
      | a :: r => a ++ String.join (r.mapIdx fun k s => (if w.getD k '0' == '1' then "Sure (" else "Check (") ++ s)
    | none => l
  let zs := (ls.filter (·.startsWith "Z ")).map fun l => (dOne (((sure l).drop 2).toString.splitOn " " |>.filter (· ≠ ""))).1
  return ⟨← (get "T ").mapM Syntax.top, d, ← (get "Y ").mapM fn, ← zs.mapM fn⟩
end Ku
