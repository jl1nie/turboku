import Ku.Core
/-!
# The check of names in enums

**`&` and `&mut` in a pattern give a name to what is inside only when the enum lies in a local variable of
this function (or closure) itself.** With it go two rules that were there before.

- While something is viewed, the original is not changed. `drop` counts as a call that gets the value (`hid` hides nothing).
- A view of what ends earlier is not stored. That includes what a closure got as a parameter.
-/
namespace Ku
inductive Root
  | glob (g : Nat)
  | loc (p : Nat)
  | par (p : Nat)
  /-- it was stored somewhere. 0: only of globals; `L`: also of local variables before number `L` -/
  | unk (L : Nat)
  deriving Repr, DecidableEq
inductive Org
  | plain
  | name
  | par
  deriving Repr, DecidableEq
structure VT where
  ty : Nat
  root : Root
  org : Org
  deriving Repr, DecidableEq
inductive Ent
  | place (t : Nat)
  | par (t : Nat)
  | view (v : VT)
  | fn (k : Nat)
  deriving Repr, DecidableEq
def PTy.ent : PTy → Ent
  | .view t => .par t
  | .fn k => .fn k
/-- It may write over this, all or a part. -/
structure Eff where
  root : Root
  ty : Nat
  deriving Repr, DecidableEq
def Root.life : Root → Nat
  | .glob _ => 0
  | .loc p => p + 1
  | .par p => p + 1
  | .unk L => L

section
variable (pr : Prog)
def typO (Γ : List Ent) : Opd → Option VT
  | .glob g => match pr.gty g with
    | some t => some ⟨t, .glob g, .plain⟩
    | none => none
  | .var p => match Γ[p]? with
    | some (.place t) => some ⟨t, .loc p, .plain⟩
    | some (.par t) => some ⟨t, .par p, .par⟩
    | some (.view v) => some v
    | _ => none
  | .fld o i => match typO Γ o with
    | some v => if pr.types.isEnum v.ty then none else
      match (pr.types.parts v.ty)[i]? with
      | some u => some { v with ty := u }
      | none => none
    | none => none
/-- An enum of type `t` in local variable `p` may change. -/
def conf (p t : Nat) (e : Eff) : Bool :=
  (match e.root with
  | .loc p' => p' == p
  | .unk L => decide (p < L)
  | _ => false) && pr.types.has e.ty t
/-- What is left after the variables from number `d` on are gone. -/
def pop (d : Nat) (E : List Eff) : List Eff :=
  E.filterMap fun e => match e.root with
    | .glob _ => some e
    | .loc p => if p < d then some e else none
    | .par p => if p < d then some e else none
    | .unk L => some { e with root := .unk (min L d) }
def loaded (v : VT) (u : Nat) : VT :=
  ⟨u, match v.root with
    | .glob _ => .unk 0
    | .loc p => .unk (p + 1)
    | .par p => if pr.types.nf u then .unk 0 else .unk (p + 1)
    | .unk L => .unk L, .plain⟩
/-- It is known to be global. -/
def Root.fixed : Root → Bool
  | .glob _ => true
  | .par _ => true
  | .unk 0 => true
  | _ => false
def mayKeep (d s : VT) : Bool :=
  s.org == .plain && pr.types.elem d.ty == some s.ty &&
  match d.root with
  | .loc p => decide (s.root.life ≤ p + 1)
  | _ => s.root.life == 0

mutual
/-- If it passes: all that it may change. `cur` is the number of the first variable of this function. -/
def chk (cur : Nat) (Γ : List Ent) : Stmt → Option (List Eff)
  | .skip => some []
  | .seq a b => match chk cur Γ a, chk cur Γ b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .choice a b => match chk cur Γ a, chk cur Γ b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .loop a => chk cur Γ a
  | .place t a => match chk cur (Γ ++ [.place t]) a with
    | some E => some (pop Γ.length E)
    | none => none
  | .alias o a => match typO pr Γ o with
    | some v => match chk cur (Γ ++ [.view v]) a with
      | some E => some (pop Γ.length E)
      | none => none
    | none => none
  | .load o a => match typO pr Γ o with
    | some v => match pr.types.elem v.ty with
      | some u => match chk cur (Γ ++ [.view (loaded pr v u)]) a with
        | some E => some (pop Γ.length E)
        | none => none
      | none => none
    | none => none
  | .name o i a => match typO pr Γ o with
    | some ⟨t, .loc p, _⟩ =>
      if pr.types.isEnum t && decide (cur ≤ p) then
        match (pr.types.parts t)[i]? with
        | some u => match chk cur (Γ ++ [.view ⟨u, .loc p, .name⟩]) a with
          | some E => if E.any (conf pr p t) then none else some (pop Γ.length E)
          | none => none
        | none => none
      else none
    | _ => none
  | .use o => match typO pr Γ o with
    | some _ => some []
    | none => none
  | .write o => match typO pr Γ o with
    | some v => some [⟨v.root, v.ty⟩]
    | none => none
  | .store d s => match typO pr Γ d, typO pr Γ s with
    | some x, some y => if mayKeep pr x y then some [] else none
    | _, _ => none
  | .call f a => match pr.funs[f]? with
    | some fn => chkA cur Γ fn.params a
    | none => none
  | .callv p a => match Γ[p]? with
    | some (.fn k) => chkA cur Γ (pr.sig k) a
    | _ => none
  | .hid _ a => chk cur Γ a
def chkA (cur : Nat) (Γ : List Ent) (ps : List PTy) : Args → Option (List Eff)
  | .nil => match ps with
    | [] => some []
    | _ => none
  | .view o r => match ps with
    | .view t :: ps => match typO pr Γ o, chkA cur Γ ps r with
      | some v, some E =>
        if v.ty == t && (!pr.types.deep t || v.root.fixed) then some (⟨v.root, t⟩ :: E) else none
      | _, _ => none
    | _ => none
  | .fwd p r => match ps with
    | .fn k :: ps => match chkA cur Γ ps r with
      | some E => if Γ[p]? = some (.fn k) then some E else none
      | none => none
    | _ => none
  | .clo b r => match ps with
    | .fn k :: ps => match chk Γ.length (Γ ++ (pr.sig k).map PTy.ent) b, chkA cur Γ ps r with
      | some E, some E' => some (pop Γ.length E ++ E')
      | _, _ => none
    | _ => none
end
def chkFun (f : Fun) : Bool := (chk pr 0 (f.params.map PTy.ent) f.body).isSome
/-- The check of a whole program. `main` has no parameters. -/
def names (main : Stmt) : Bool :=
  pr.types.good && pr.funs.all (chkFun pr) && (chk pr 0 [] main).isSome
end
end Ku
