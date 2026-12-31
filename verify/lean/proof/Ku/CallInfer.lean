import Ku.Call
/-! Finds the least `W` by going round, for programs without loops, and asks the rules with it. -/
namespace Ku.Call
instance : Inhabited Info := ⟨⟨⟨[], [], false⟩, [], [], []⟩⟩
instance : Inhabited Abs := ⟨⟨fun _ => none, fun _ => []⟩⟩
def merge (l m : List α) [BEq α] : List α := l ++ m.filter (!l.contains ·) |>.eraseDups
structure Col where
  w : Array Info
  deriving Inhabited
def none_ : Info := ⟨⟨[], [], false⟩, [], [], []⟩
def Col.up (c : Col) (k : Nat) (f : Info → Info) : Col := ⟨c.w.modify k f⟩
def Info.does_ (i : Info) (E : Does) (old : Bool) : Info :=
  { i with does := ⟨merge i.does.change E.change, merge i.does.read E.read, i.does.back || (E.back && old)⟩ }
def tidy_ (N : Nat) (A : Abs) : Abs :=
  let d := ((List.range N).map A.d).toArray; let m := ((List.range N).map A.m).toArray
  ⟨fun i => d.getD i (some []), fun i => m.getD i []⟩
/-- As `chk`, but it writes down what is not said yet. -/
partial def flow (pr : Prog) (R : Rule) (N : Nat) (values : List Nat) (k : Nat) : Stmt → Col → Abs → Abs × Col
  | .seq a b, c, A => let (B, c) := flow pr R N values k a c A; flow pr R N values k b c B
  | .choice a b, c, A => let (B, c) := flow pr R N values k a c A; let (C, c) := flow pr R N values k b c A; (meet B C, c)
  | .change g, c, A => (tidy_ N <| after ⟨[g], [], false⟩ [] A, c.up k (·.does_ ⟨[g], [], false⟩ false))
  | .read g, c, A => (tidy_ N <| after ⟨[], [g], false⟩ [] A, c.up k (·.does_ ⟨[], [g], false⟩ false))
  | .back x, c, A => (tidy_ N <| after ⟨[], [], true⟩ [x] A, c.up k (·.does_ ⟨[], [], true⟩ ((A.m x).any Mk.isGot)))
  | .call r f x y s, c, A =>
    let W := fun j => c.w.getD j none_
    let a := args f x y s; let as := names a
    let js := who R W values k f; let cs := hands W k s
    let E := site W (js ++ if R.handed then cs else [])
    let B := after E as A
    let old := as.any fun v => (A.m v).any Mk.isGot
    let c₁ := match f with | .mine => c | _ => c.up k (·.does_ (site W js) old)
    let c₁ := match s with | .here j _ => if R.handed then c₁.up k (·.does_ (W j).does old) else c₁ | _ => c₁
    let c₁ := js.foldl (fun c j => c.up j fun i => { i with gets := merge i.gets cs }) c₁
    let fs := if R.same then come W a js else []
    (tidy_ N <| put B r fs (result R N W B r fs a js) (back_ W A a js), c₁)
  | s, c, A => match chk pr R N (fun j => c.w.getD j none_) values k s [] A with
    | some (B, _) => (tidy_ N B, c)
    | none => (A, c)
def flat : Src → Src
  | .got i => .got i
  | .new g w _ => .new g w []
def round (pr : Prog) (R : Rule) (N : Nat) (values : List Nat) (c : Col) : Col :=
  (List.range pr.funs.length).foldl (fun c k => match pr.funs[k]? with
    | some fn =>
      let (A, c) := flow pr R N values k fn.body c start
      c.up k fun i => { i with refs := merge i.refs (((A.d fn.out).getD []).map flat).eraseDups, marks := merge i.marks (A.m fn.out).eraseDups }
    | none => c) c
def Col.size (c : Col) : Nat := c.w.foldl (fun n i => n + i.does.change.length + i.does.read.length + (if i.does.back then 1 else 0) + i.refs.length + i.marks.length + i.gets.length) 0
partial def rounds (pr : Prog) (R : Rule) (N : Nat) (values : List Nat) (c : Col) : Col := let c' := round pr R N values c; if c'.size = c.size then c else rounds pr R N values c'
def infer (pr : Prog) (R : Rule) (N : Nat) (values : List Nat) : Col := rounds pr R N values ⟨(List.replicate pr.funs.length none_).toArray⟩
def Stmt.codes : Stmt → List Nat
  | .seq a b | .choice a b => a.codes ++ b.codes
  | .loop a => a.codes
  | .code _ k => [k]
  | _ => []
def ask (R : Rule) (pr : Prog) : Bool :=
  let v := pr.funs.flatMap (·.body.codes) ++ if R.table then pr.table else []
  let c := infer pr R 14 v
  check R 14 (fun j => c.w.getD j none_) v (fun _ => []) pr
def breaks (pr : Prog) (main : Nat) : Bool := match pr.funs[main]? with
  | some fn => (List.range 1).any fun m => match run pr 60 fn.body (init ((List.range 4).map fun i => m / 2 ^ i % 2 == 1)) ⟨fun _ => .unit, none⟩ with | .bad => true | _ => false
  | none => false
def seqs (l : List Stmt) : Stmt := l.foldr .seq .skip
def leave : List (String × Rule) := [("table", { Rule.all with table := false }), ("mine", { Rule.all with mine := false }), ("handed", { Rule.all with handed := false }),
  ("args", { Rule.all with args := false }), ("held", { Rule.all with held := false }), ("same", { Rule.all with same := false })]
/-- What the rules say, whether it breaks, and which of them has to go for it to be taken. -/
def says (pr : Prog) (main : Nat) : String :=
  let ok := ask .all pr
  let b := breaks pr main
  s!"{ok} {b} " ++ ",".intercalate (if ok || !b then ["-"] else "-" :: (leave.filter fun r => ask r.2 pr).map (·.1))
end Ku.Call
