/-!
# How long slices live: core and check

- `mem` is an array, or an array or struct that holds views. It is there only during `block y s`.
- `view` is a variable that is a slice. `lent` is a `mem` of the caller, got by `&mut`.
- Broken is to use a `mem` that is gone through a view.
- The check looks at one function at a time. For each variable it keeps where its views may come from.
-/
namespace Ku.Life
set_option autoImplicit false
inductive Src
  /-- a `mem` of this function -/
  | loc (x : Nat)
  /-- what came by a parameter -/
  | par (i : Nat)
  deriving DecidableEq
inductive Kind | view | mem | lent
  deriving DecidableEq
/-- `some l`: it may come from these (if empty, only from what is always there). `none`: it cannot be used. -/
abbrev Abs := List (Option (List Src))
inductive Stmt
  | skip
  | seq (a b : Stmt)
  | choice (a b : Stmt)
  /-- `{ var y ..  s }` -/
  | block (y : Nat) (s : Stmt)
  /-- `I`: what holds at the start of every turn -/
  | loop (I : Abs) (s : Stmt)
  | brk
  | cont
  | ret (x : Nat)
  /-- `x = y[..]` -/
  | slice (x y : Nat)
  | copy (x y : Nat)
  /-- `c[k] = y` -/
  | store (c k y : Nat)
  /-- `x = c[k]`; the value of `for x in c` is this too -/
  | load (x c k : Nat)
  /-- `store` through the `p` of `let p = &c` -/
  | storep (c k y : Nat)
  /-- `load` through it -/
  | loadp (x c k : Nat)
  | gput (g y : Nat)
  | gget (x g : Nat)
  | use (x : Nat)
  | call (x f : Nat) (ys : List Nat)
structure Fun where
  kinds : List Kind
  /-- the parameters are the first `params` variables -/
  params : Nat
  frm : List Nat
  body : Stmt
abbrev Prog := List Fun

/-! ## What happens -/
abbrev Val := Option Nat
structure State where
  live : Nat → Bool
  cells : Nat → Nat → Val
  glob : Nat → Val
  next : Nat
  orc : List Bool
abbrev Vars := Nat → Val
inductive Res
  | ok (s : State) (ρ : Vars)
  | brk (s : State) (ρ : Vars)
  | cont (s : State) (ρ : Vars)
  | ret (s : State) (v : Val)
  | bad
  | out
def Res.isBad : Res → Bool
  | .bad => true
  | _ => false
def State.coin (st : State) : Bool × State :=
  match st.orc with
  | [] => (false, st)
  | b :: r => (b, { st with orc := r })
def Vars.set (ρ : Vars) (x : Nat) (v : Val) : Vars := fun y => if y = x then v else ρ y
def State.new (st : State) : State :=
  { st with
    live := fun l => if l = st.next then true else st.live l
    cells := fun l => if l = st.next then fun _ => none else st.cells l
    next := st.next + 1 }
def State.gone (st : State) (l : Nat) : State := { st with live := fun m => if m = l then false else st.live m }
def State.put (st : State) (l k : Nat) (v : Val) : State :=
  { st with cells := fun m => if m = l then (fun j => if j = k then v else st.cells l j) else st.cells m }
def fine (st : State) : Val → Bool
  | none => true
  | some l => st.live l
def Res.end (l : Nat) : Res → Res
  | .ok s ρ => .ok (s.gone l) ρ
  | .brk s ρ => .brk (s.gone l) ρ
  | .cont s ρ => .cont (s.gone l) ρ
  | .ret s v => .ret (s.gone l) v
  | r => r
def run (pr : Prog) : Nat → Stmt → State → Vars → Res
  | 0, _, _, _ => .out
  | n+1, s, st, ρ => match s with
    | .skip => .ok st ρ
    | .seq a b => match run pr n a st ρ with
      | .ok s ρ => run pr n b s ρ
      | r => r
    | .choice a b => if st.coin.1 then run pr n a st.coin.2 ρ else run pr n b st.coin.2 ρ
    | .block y s => (run pr n s st.new (ρ.set y (some st.next))).end st.next
    | .loop I s => if st.coin.1 then .ok st.coin.2 ρ else match run pr n s st.coin.2 ρ with
      | .ok s' ρ => run pr n (.loop I s) s' ρ
      | .cont s' ρ => run pr n (.loop I s) s' ρ
      | .brk s' ρ => .ok s' ρ
      | r => r
    | .brk => .brk st ρ
    | .cont => .cont st ρ
    | .ret x => .ret st (ρ x)
    | .slice x y => .ok st (ρ.set x (ρ y))
    | .copy x y => .ok st (ρ.set x (ρ y))
    | .store c k y | .storep c k y => match ρ c with
      | some l => if st.live l then .ok (st.put l k (ρ y)) ρ else .bad
      | none => .bad
    | .load x c k | .loadp x c k => match ρ c with
      | some l => if st.live l then .ok st (ρ.set x (st.cells l k)) else .bad
      | none => .bad
    | .gput g y => .ok { st with glob := fun h => if h = g then ρ y else st.glob h } ρ
    | .gget x g => .ok st (ρ.set x (st.glob g))
    | .use x => if fine st (ρ x) then .ok st ρ else .bad
    | .call x f ys => match pr[f]? with
      | none => .bad
      | some fn => match run pr n fn.body st (fun j => (ys[j]?).bind ρ) with
        | .ret s v => .ok s (ρ.set x v)
        | .ok s _ => .ok s (ρ.set x none)
        | .out => .out
        | _ => .bad

/-! ## The check -/
def get (A : Abs) (x : Nat) : Option (List Src) := (A[x]?).join
/-- `y` ends: what may have a view that came from it cannot be used any more. -/
def kill (y : Nat) (A : Abs) : Abs := A.map fun v => match v with
  | some l => if l.contains (.loc y) then none else some l
  | none => none
def le1 : Option (List Src) → Option (List Src) → Bool
  | _, none => true
  | some a, some b => a.all b.contains
  | none, some _ => false
def le (A B : Abs) : Bool := (List.range B.length).all fun i => le1 (get A i) (get B i)
/-- It comes only from a `mem` that is there now. -/
def wf (sc : List Nat) (A : Abs) : Bool := A.all fun v => match v with
  | some l => l.all fun s => match s with
    | .loc y => sc.contains y
    | .par _ => true
  | none => true
def join1 : Option (List Src) → Option (List Src) → Option (List Src)
  | some a, some b => some (a ++ b)
  | _, _ => none
def join (A B : Abs) : Abs := List.zipWith join1 A B
/-- Where ways meet. If nobody comes by one of them, it is the other. -/
def meet : Option Abs → Option Abs → Option Abs
  | some a, some b => some (join a b)
  | none, b => b
  | a, none => a
/-- What is known behind it, at a `break` and at a `continue`. `none`: nobody comes there. -/
structure Out where
  n : Option Abs
  b : Option Abs
  c : Option Abs
def upto (a : Option Abs) (B : Abs) : Bool := match a with
  | none => true
  | some a => le a B
/-- What the compilers had forgotten, one by one. -/
structure Rule where
  /-- the value of a `for` remembers where it came from -/
  value : Bool
  /-- `break` and `continue` end the blocks too -/
  leave : Bool
  /-- what is stored through the `p` of `let p = &c` is remembered -/
  through : Bool
  /-- what is read through it is what `c` has -/
  behind : Bool
def Rule.all : Rule := ⟨true, true, true, true⟩
section
variable (pr : Prog) (R : Rule) (Γ : List Kind) (frm : List Nat)
def isK (x : Nat) (k : Kind) : Bool := Γ[x]? == some k
/-- In a `mem` that came by a parameter is what could have been there at the call. -/
def srcs (A : Abs) (x : Nat) : Option (List Src) := if isK Γ x .lent then some [.par x] else get A x
def argOk (sc : List Nat) (A : Abs) (k : Option Kind) (y : Nat) : Bool := (srcs Γ A y).isSome && match k with
  | some .view => isK Γ y .view
  | some .lent => sc.contains y || isK Γ y .lent
  | _ => false
def keep (sc : List Nat) (A : Abs) (c y : Nat) : Option Out := match srcs Γ A c, get A y with
  | some l, some m =>
    if !isK Γ y .view then none
    -- behind a parameter goes only what was there, or is always there
    else if isK Γ c .lent then if m.all (· == .par c) then some ⟨some A, none, none⟩ else none
    else if sc.contains c then some ⟨some (A.set c (some (l ++ m))), none, none⟩ else none
  | _, _ => none
/-- `sc`: every `mem` that is there now -/
def chk (sc : List Nat) : Stmt → Abs → Option Out
  | .skip, A => some ⟨some A, none, none⟩
  | .seq a b, A => match chk sc a A with
    | some ⟨some B, x, y⟩ => match chk sc b B with
      | some ⟨n, x', y'⟩ => some ⟨n, meet x x', meet y y'⟩
      | none => none
    | r => r
  | .choice a b, A => match chk sc a A, chk sc b A with
    | some ⟨n, x, y⟩, some ⟨n', x', y'⟩ => some ⟨meet n n', meet x x', meet y y'⟩
    | _, _ => none
  | .block y s, A => if isK Γ y .mem && !sc.contains y then match chk (y :: sc) s (A.set y (some [])) with
      | some ⟨n, b, c⟩ => some (if R.leave then ⟨n.map (kill y), b.map (kill y), c.map (kill y)⟩ else ⟨n.map (kill y), b, c⟩)
      | none => none
    else none
  | .loop I s, A => if le A I && (!R.leave || wf sc I) then match chk sc s I with
      | some ⟨n, b, c⟩ => if upto n I && upto c I then some ⟨meet (some I) b, none, none⟩ else none
      | none => none
    else none
  | .brk, A => some ⟨none, some A, none⟩
  | .cont, A => some ⟨none, none, some A⟩
  | .ret x, A => match get A x with
    | some l => if isK Γ x .view && l.all (fun s => match s with
        | .par i => frm.contains i
        | _ => false) then some ⟨none, none, none⟩ else none
    | none => none
  | .slice x y, A => if isK Γ x .view && sc.contains y then some ⟨some (A.set x (some [.loc y])), none, none⟩ else none
  | .copy x y, A => match get A y with
    | some l => if isK Γ x .view && isK Γ y .view then some ⟨some (A.set x (some l)), none, none⟩ else none
    | none => none
  | .store c _ y, A => keep Γ sc A c y
  | .storep c _ y, A => if R.through then keep Γ sc A c y else some ⟨some A, none, none⟩
  | .load x c _, A => match srcs Γ A c with
    | some l => if isK Γ x .view && (sc.contains c || isK Γ c .lent) then some ⟨some (A.set x (some (if R.value then l else []))), none, none⟩ else none
    | none => none
  | .loadp x c _, A => if !R.behind then (if isK Γ x .view && sc.contains c then some ⟨some (A.set x (some [])), none, none⟩ else none) else match srcs Γ A c with
    | some l => if isK Γ x .view && (sc.contains c || isK Γ c .lent) then some ⟨some (A.set x (some l)), none, none⟩ else none
    | none => none
  | .gput _ y, A => if isK Γ y .view && get A y == some [] then some ⟨some A, none, none⟩ else none
  | .gget x _, A => if isK Γ x .view then some ⟨some (A.set x (some [])), none, none⟩ else none
  | .use x, A => if isK Γ x .view && (get A x).isSome then some ⟨some A, none, none⟩ else none
  | .call x f ys, A => match pr[f]? with
    | some fn => if isK Γ x .view && ys.length == fn.params && (List.range ys.length).all (fun j => argOk Γ sc A fn.kinds[j]? (ys.getD j 0)) &&
        -- what can be written is not lent twice in one call
        (List.range ys.length).all (fun j => (List.range ys.length).all fun i => i == j || fn.kinds[j]? != some .lent || ys.getD i 0 != ys.getD j 0)
      then some ⟨some (A.set x (some (fn.frm.flatMap fun j => (srcs Γ A (ys.getD j 0)).getD []))), none, none⟩ else none
    | none => none
end
def start (fn : Fun) : Abs := (List.range fn.kinds.length).map fun i => match fn.kinds[i]? with
  | some Kind.view => some (if i < fn.params then [.par i] else [])
  | _ => none
def chkFun (pr : Prog) (R : Rule) (fn : Fun) : Bool :=
  decide (fn.params ≤ fn.kinds.length) && (List.range fn.kinds.length).all (fun i => decide (i < fn.params) || fn.kinds[i]? != some .lent) &&
  match chk pr R fn.kinds fn.frm [] fn.body (start fn) with
  | some ⟨_, none, none⟩ => true
  | _ => false
def check (R : Rule) (pr : Prog) (main : Fun) : Bool := main.params == 0 && chkFun pr R main && pr.all (chkFun pr R)

/-! ## Examples -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (seqs r)
/-- At first there are `k` arrays that are always there, and global variables lead to them. -/
def init (k : Nat) (orc : List Bool) : State := ⟨fun l => decide (l < k), fun _ _ => none, fun g => if g < k then some g else none, k, orc⟩
def breaks (pr : Prog) (m : Fun) (orc : List Bool) : Bool := (run pr 60 m.body (init 1 orc) (fun _ => none)).isBad
def V := Kind.view
def M := Kind.mem
/-- variable 0: keep, 1: an array b, 2: an array of views n, 3: s -/
def main4 (l : List Stmt) : Fun := ⟨[V, M, M, V], 0, [], seqs l⟩
def e0 := main4 [.block 1 (.slice 0 1), .use 0]
def e6 := main4 [.block 1 (.block 2 (seqs [.slice 3 1, .store 2 0 3, .load 0 2 0])), .use 0]
def e17 := main4 [.loop [some [], none, none, some []] (.block 1 (seqs [.slice 0 1, .brk])), .use 0]
def e58 := main4 [.loop [none, none, none, some []] (.block 1 (seqs [.slice 0 1, .cont])), .use 0]
def e58b := main4 [.loop [some [.loc 1], none, none, some []] (.block 1 (seqs [.slice 0 1, .cont])), .use 0]
def e1 := main4 [.block 2 (seqs [.block 1 (seqs [.slice 3 1, .storep 2 0 3]), .load 0 2 0, .use 0])]
/-- `fn put(s: &mut S, a: []u8) { s.v = a }` -/
def put : Fun := ⟨[.lent, V], 2, [], .store 0 0 1⟩
/-- `fn pick(s: &mut S, a: []u8) -> []u8 from (s, a)` -/
def pick : Fun := ⟨[.lent, V, V], 2, [0, 1], seqs [.load 2 0 0, .choice (.ret 1) (.ret 2)]⟩
/-- `let p = &n  { var b ..  p[0] = b[..] }  use p[0]` -/
def e6p := main4 [.block 2 (seqs [.block 1 (seqs [.slice 3 1, .storep 2 0 3]), .loadp 0 2 0, .use 0])]
def e53 := main4 [.block 2 (seqs [.block 1 (seqs [.slice 3 1, .call 0 0 [2, 3]]), .load 0 2 0, .use 0])]
def g1 := main4 [.block 1 (.block 2 (seqs [.slice 3 1, .store 2 0 3, .loop [some [.loc 1], some [], some [.loc 1], some [.loc 1]]
  (seqs [.load 0 2 0, .use 0, .choice .brk .cont]), .use 3])), .gget 0 0, .use 0]
def g2 := main4 [.block 1 (.block 2 (seqs [.slice 3 1, .call 0 0 [2, 3], .use 0])), .gget 0 0, .use 0]
def g3 := main4 [.loop [some [], none, none, some []] (seqs [.block 1 (seqs [.slice 0 1, .use 0]), .gget 0 0, .brk]), .use 0]
/-! Each thing that is forgotten lets something through that breaks. -/
example : check ⟨false, true, true, true⟩ [] e6 = true ∧ breaks [] e6 [] = true := by decide
example : check ⟨true, false, true, true⟩ [] e17 = true ∧ breaks [] e17 [] = true := by decide
example : check ⟨true, false, true, true⟩ [] e58b = true ∧ breaks [] e58b [false, true] = true := by decide
example : check ⟨true, true, true, false⟩ [] e6p = true ∧ breaks [] e6p [] = true := by decide
example : check ⟨true, true, false, true⟩ [] e1 = true ∧ breaks [] e1 [] = true := by decide
/-! The rule refuses all that break, and takes what is right. -/
example : [([], e0), ([], e6), ([], e17), ([], e58b), ([], e1), ([], e6p), ([put], e53)].all (fun (p, m) => !check Rule.all p m) = true := by decide
example : (check Rule.all [] g1 && check Rule.all [pick] g2 && check Rule.all [] g3) = true := by decide
end Ku.Life
