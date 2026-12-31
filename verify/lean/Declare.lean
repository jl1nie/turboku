import Ku.Types
/-! # From the syntax to what there is

`declare` works out of a program what the typed tree calls by number: structs, enums, global variables and functions with their
types. Constants and the sizes of types need each other, so each is worked out when something asks for it. What it gives is
compared with what the compiler has (`DeclareRun.lean`). -/
namespace Ku
open Syntax (BinOp UnOp Lend TK EK SK Item Top Program)
namespace Ty
/-- What is left of a number in this type. -/
def cut (t : Ty) (v : Int) : Int := match t with
  | .u8 => v % 256 | .u16 | .usize | .ptr _ => v % 65536 | .u32 => v % 4294967296
  | .i8 => (v + 128) % 256 - 128 | .i16 => (v + 32768) % 65536 - 32768 | .i32 => (v + 2147483648) % 4294967296 - 2147483648
  | _ => v
end Ty
/-- What a constant is; `any`: made with a `~`, so its type may cut it. -/
structure Const where
  v : Int
  ty : Option Ty := none
  any : Bool := false
/-- The program by its names. -/
structure Names where
  structs : Array (Top × String)
  enums : Array (Top × String)
  consts : List (String × Top)
  funcs : Array String
def Names.of (p : Program) : Names :=
  let get (f : Item → Option String) := (p.filterMap fun t => (f t.item).map (t, ·)).toArray
  ⟨get fun | .struct n .. => some n | _ => none, get fun | .enum n .. => some n | _ => none,
   (get fun | .const n .. => some n | _ => none).toList.map fun (t, n) => (n, t),
   (get fun | .func f => some f.name | _ => none).map (·.2)⟩
variable (N : Names)
def Names.struct (n : String) : Option Nat := N.structs.findIdx? (·.2 = n)
def Names.enum (n : String) : Option Nat := N.enums.findIdx? (·.2 = n)
/-- The types with this many files between: those of the language itself are of all files. -/
def builtin : Nat := 18446744073709551615
/-- The enum that a variant without its enum in front belongs to, when there is only one. -/
def Names.owner (file : Nat) (n : String) : Option Nat :=
  let l := (List.range N.enums.size).filter fun i => match N.enums[i]? with
    | some (t, _) => (t.module = file || t.module = builtin) && (match t.item with | .enum _ _ _ v _ => v.any (·.1 = n) | _ => false)
    | none => false
  match l with | [i] => some i | _ => none
def fit (c : Const) (t : Ty) : R Const := do
  let v := if c.any then t.cut c.v else c.v
  need (!t.int || (t.range.1 ≤ v && v ≤ t.range.2)) "C1 a number that its type cannot have"
  return { v, ty := some t }
/-- Shifts and masks of numbers that may be below zero. -/
def bits (f : Int → Int → Int) (a b : Int) : Int := (f a b)
def land (a b : Int) : Int := let m := 18446744073709551616; let r : Int := ((a % m).toNat &&& (b % m).toNat : Nat); if r ≥ 9223372036854775808 then r - m else r
def lor (a b : Int) : Int := let m := 18446744073709551616; let r : Int := ((a % m).toNat ||| (b % m).toNat : Nat); if r ≥ 9223372036854775808 then r - m else r
def lxor (a b : Int) : Int := let m := 18446744073709551616; let r : Int := ((a % m).toNat ^^^ (b % m).toNat : Nat); if r ≥ 9223372036854775808 then r - m else r
def isInt (c : Const) : Bool := match c.ty with | none => true | some t => t.int
mutual
/-- What a type stands for; `file`: where it is written, `ps`: the type parameters there. `node`: whether a node may stand here. -/
partial def ty (file : Nat) (ps : List String) (t : TK) (node : Bool := false) : R Ty := do
  let r ← match t with
    | .name n => match n with
      | "u8" => pure Ty.u8 | "i8" => pure .i8 | "u16" => pure .u16 | "i16" => pure .i16 | "u32" => pure .u32 | "i32" => pure .i32 | "bool" => pure .bool
      | _ => match ps.findIdx? (· = n), N.struct n, N.enum n with
        | some i, _, _ => pure (.param i)
        | _, some i, _ => pure (.struct i [])
        | _, _, some i => pure (.enum i [])
        | _, _, _ => if n = "usize" then pure .usize else throw s!"N1 unknown type {n}"
    | .gen n a => do
      let a ← a.mapM (ty file ps ·)
      match N.struct n, N.enum n with
      | some i, _ => pure (.struct i a) | _, some i => pure (.enum i a) | _, _ => throw s!"N1 unknown type {n}"
    | .ptr t => pure (.ptr (← ty file ps t))
    | .lent t m => pure (.lent (← ty file ps t) m)
    | .ref t => pure (.ref (← ty file ps t true))
    | .slice t m => pure (.slice (← ty file ps t) m)
    | .arr n t => do pure (.arr (← count file n) (← ty file ps t))
    | .list n t => do pure (.list (← count file n) (← ty file ps t))
    | .fn p r => do let (p, r) ← sig file p r; pure (.fn p r)
  need (node || !isNode r) "T10 a node that is not behind a Shared"
  return r
partial def isNode : Ty → Bool
  | .struct i _ => match N.structs[i]? with | some ({ item := .struct _ own _ _ _ _ (some _), .. }, _) => !own | _ => false
  | .enum i _ => match N.enums[i]? with | some ({ item := .enum _ _ _ _ (some _), .. }, _) => true | _ => false
  | _ => false
partial def sig (file : Nat) (p : List (TK × Lend)) (r : Option TK) : R (List Ty × Ty) := do
  let p ← p.mapM fun (t, l) => do
    let t ← ty file [] t
    return match t, l with | t, .no => t | .fn p r, _ => .clo p r | t, l => .lent t (l = .write)
  return (p, ← match r with | some r => ty file [] r | none => pure .void)
/-- The length of an array, or the room of a list. -/
partial def count (file : Nat) (n : EK) : R Nat := do
  let c ← const file n
  need (1 ≤ c.v && c.v ≤ 65535) "T3 the length of an array"
  return c.v.toNat
/-- What is right inside of a value, for its size. -/
partial def sizeOf (t : Ty) : R Nat := do
  let sum (l : List Ty) : R Nat := return (← l.mapM sizeOf).sum
  let n ← match t with
    | .arr n t => return n * (← sizeOf t)
    | .list n t => return (if n < 256 then 1 else 2) + n * (← sizeOf t)
    | .struct i a => match N.structs[i]? with
      | some ({ item := .struct _ _ ps f _ _ _, module, .. }, _) => do sum (← f.mapM fun x => return (← ty module ps x.2).subst a)
      | _ => throw "T8 no such struct"
    | .enum i a => match N.enums[i]? with
      | some ({ item := .enum _ ps c v r, module, .. }, _) => do
        let vs ← v.mapM fun x => (c.map (·.2) ++ x.2).mapM fun x => return (← ty module ps x).subst a
        match vs, r with
        | [[], [t]], none | [[t], []], none => if Defs.pointer t then return 2 else return 1 + (← sizeOf t)
        | _, _ => do return 1 + (← vs.mapM sum).foldl max 0
      | _ => throw "T9 no such enum"
    | .u8 | .i8 | .bool => pure 1 | .void => pure 0 | .u32 | .i32 | .slice .. | .clo .. => pure 4
    | .param _ | .var _ => throw "C2 the size of what is not known"
    | _ => pure 2
  return n
/-- A constant, worked out exactly; a type comes with `as`, or from the constant that is named. -/
partial def const (file : Nat) (e : EK) : R Const := do
  let simple (i : Nat) (v : String) : R Const := match N.enums[i]? with
    | some ({ item := .enum _ _ _ vs _, .. }, _) => do
      need (vs.all (·.2.isEmpty)) "C3 a variant with values as a constant"
      match vs.findIdx? (·.1 = v) with | some k => return { v := k, ty := some (.enum i []) } | none => throw "E29 no such variant"
    | _ => throw "T9 no such enum"
  match e with
  | .int v => return { v }
  | .bool b => return { v := if b then 1 else 0, ty := some .bool }
  | .name n => match N.consts.lookup n, N.owner file n with
    | some { item := .const _ t val, module, .. }, _ => constant module t val
    | some _, _ => throw "C4 not a constant"
    | none, some i => simple i n
    | none, none => throw s!"C4 not a constant: {n}"
  | .field (.name n) v => match N.enum n with | some i => simple i v | none => throw "C4 not a constant"
  | .sizeOf t => return { v := ← sizeOf (← ty file [] t) }
  | .call "usize" [a] => const file (.as a (.name "usize"))
  | .as a t => do
    let c ← const file a; let t ← ty file [] t
    if c.ty == some t then return c
    need (t != .bool) "C5 a bool from a number"
    if let .ptr _ := t then do need (c.ty.isNone || c.ty == some .usize) "C6 a pointer from what is no usize"; need (c.v % 65536 ≠ 0) "C7 a pointer to nothing"
    need (t.int || (match t with | .ptr _ => true | _ => false)) "C8 a constant of this type"
    return { v := t.cut c.v, ty := some t }
  | .un op a => do
    let c ← const file a
    match op with
    | .lNot => do need (c.ty == some .bool) "C9 ! of what is no bool"; return { v := if c.v = 0 then 1 else 0, ty := some .bool }
    | .neg => do need (isInt c) "C10 not a number"; let c := { c with v := -c.v, any := false }; match c.ty with | some t => fit c t | none => return c
    | .not => do
      need (isInt c) "C10 not a number"
      match c.ty with
      | none => return { v := -c.v - 1, any := !c.any && c.v ≥ 0 }
      | some t => return { v := match t with | .u8 => (-c.v - 1) % 256 | .u32 => (-c.v - 1) % 4294967296 | .i32 => -c.v - 1 | _ => (-c.v - 1) % 65536, ty := some t }
  | .bin op a b => do
    let mut a ← const file a; let mut b ← const file b
    need (isInt a && isInt b) "C10 not a number"
    let shift := op = .shl || op = .shr
    need (!shift || b.ty.isNone || b.ty == some .u8) "E18 a shift is of an integer, by a u8"
    if !shift then
      if let some t := a.ty.or b.ty then
        if a.ty.isNone then a ← fit a t
        if b.ty.isNone then b ← fit b t
    let x := a.v; let y := b.v
    let v ← match op with
      | .add => pure (x + y) | .sub => pure (x - y) | .mul => pure (x * y)
      | .div => do need (y ≠ 0) "C11 division by zero"; pure (x.tdiv y)
      | .rem => do need (y ≠ 0) "C11 division by zero"; pure (x.tmod y)
      | .and => pure (land x y) | .or => pure (lor x y) | .xor => pure (lxor x y)
      | .shl => do need (0 ≤ y && y < 32) "C12 a shift that leaves nothing"; pure (x * 2 ^ y.toNat)
      | .shr => do need (0 ≤ y && y < 32) "C12 a shift that leaves nothing"; pure (x / 2 ^ y.toNat)
      | .eq | .ne | .lt | .le | .gt | .ge | .lAnd | .lOr => throw "C13 this operator in a constant"
    need (-2147483648 ≤ v && v ≤ 4294967295) "C14 more than 32 bits"
    need (shift || a.ty.isNone || b.ty.isNone || a.ty == b.ty) "E20 two integers of one type"
    let any := v < 0 && (a.any || b.any)
    match a.ty.or (if shift then none else b.ty) with
    | some t => fit { v, any } t
    | none => return { v, any }
  -- Every other expression says so by its name.
  | .str _ | .call .. | .index .. | .slice .. | .field .. | .deref _ | .print .. | .try_ .. | .addr _ | .addrMut _ | .ref .. | .mut _ | .new _ | .variant .. | .callP .. | .closure ..
  | .range .. | .let_ .. | .unsafe_ _ | .stmt _ | .list _ => throw "C15 an expression that is no constant"
partial def constant (file : Nat) (t : Option TK) (val : EK) : R Const := do
  let c ← const file val
  let some t := t | return c
  let t ← ty file [] t
  need (match c.ty with | none => t.int | some x => x == t) "C16 a constant of another type"
  fit c t
end
/-- The names in a constant. -/
partial def named : EK → List String
  | .name n => [n]
  | .un _ a | .as a _ | .call "usize" [a] => named a
  | .bin _ a b => named a ++ named b
  | _ => []
/-- A constant leads to its value in so many steps. -/
partial def circle (path : List String) (n : String) : Bool := path.contains n || match N.consts.lookup n with
  | some { item := .const _ _ val, .. } => (named val).any (circle (n :: path))
  | _ => false
/-! ## What a global variable begins with -/
variable (D : Defs)
partial def begins (file : Nat) (t : Ty) (e : EK) : R Unit := do
  let enumOf (e : EK) : Option (String × List EK) := match e with | .name n => some (n, []) | .call n a => some (n, a) | _ => none
  match e, t with
  | .list l, .list n x => do need (l.length ≤ n) "G1 more than there is room for"; for e in l do begins file x e
  | .list l, .arr n x => do need (l.length = n) "G2 as many as the array has"; for e in l do begins file x e
  | .list _, _ => throw "G3 a list for what is no array"
  | .str s, .arr n .u8 => need (s.length ≤ n) "G4 a text longer than the array"
  | .str _, .ptr .u8 => return ()
  | .str s, .slice .u8 m => need (!m || s.isEmpty) "W4 into a text"
  | _, .fn p r => match e with
    | .name n => match N.funcs.findIdx? (· = n) with | some f => need ((D.sigs.getD f default).params == p && (D.sigs.getD f default).ret == r) "E32 the type of a function" | none => throw "E25 no such function"
    | _ => throw "G5 the name of a function"
  | _, _ => match D.niche t, t, enumOf e with
    | some k, .enum i a, some (n, l) => do
      let v := (D.enums.getD i default).variants
      if l.isEmpty then need ((v[1 - k]?).map (·.1) == some n) "E29 no such variant"
      else do need ((v[k]?).map (·.1) == some n && l.length = 1) "E29 no such variant"; begins file ((D.variants i a).getD k [] |>.headD .void) (l.headD (.int 0))
    | _, .struct i a, some (n, l) => do
      need (N.struct n = some i) "G6 a value of another type"
      need (!D.own t) "G7 what has one owner as the first value"
      let f := D.fields i a
      need (f.length = l.length) "A1 the number of values"
      for (t, e) in f.zip l do begins file t e
    | _, _, _ => do
      let c ← const N file e
      need (match c.ty with | none => t.int | some x => x == t) "C16 a constant of another type"
      need (t.int || t == .bool || D.tagOnly t || (match t with | .ptr _ => true | _ => false)) "G8 no first value for this type"
      discard <| fit c t
/-- The type of a global variable that says none. -/
def firstType (file : Nat) (e : EK) : R Ty := match e with
  | .str _ => return .ptr .u8
  | .call n a => match N.struct n with
    | some i => do need ((D.structs.getD i default).params = 0) "G9 type parameters that are not known"; return .struct i []
    | none => num (.call n a)
  | e => num e
where num (e : EK) : R Ty := do
  let c ← const N file e
  return c.ty.getD (if c.v < -32768 then .i32 else if c.v ≤ 32767 then .i16 else if c.v ≤ 65535 then .u16 else .u32)
def views (t : Ty) : Bool := D.some_ (fun | .slice .. | .lent .. | .clo .. => true | _ => false) Defs.deep t
/-- Zeros are a value of this type that holds nothing owned. -/
def zeros : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, t => match t with
    | .enum i a => ((D.variants i a).headD []).all (zeros d)
    | .struct i a => !(D.structs.getD i default).own && (D.fields i a).all (zeros d)
    | .arr _ t => zeros d t
    | _ => true
/-- **All that a program declares.** -/
def declare (p : Program) : R Defs := do
  let N := Names.of p
  let fnOf (n : String) : R Nat := match N.funcs.findIdx? (· = n) with | some f => .ok f | none => throw s!"D2 no such function {n}"
  let all := (p.map fun t => match t.item with | .func f => f.name | .global n .. | .const n .. | .struct n .. | .enum n .. => n)
  need (all.eraseDups.length = all.length) "N2 a name twice"
  for n in all do need (!["u8", "i8", "u16", "i16", "u32", "i32", "bool"].contains n) "N3 the name of a type of the language"
  for (n, t) in N.consts do
    need (!circle N [] n) "C17 a constant that needs itself"
    if let .const _ k v := t.item then discard <| constant N t.module k v
  let mut D : Defs := default
  for (t, n) in N.structs do
    let .struct _ own ps f d nx r := t.item | throw "N0"
    D := { D with structs := D.structs.push { name := n, params := ps.length, own, node := r.isSome && !own, fields := ← f.mapM fun x => return (x.1, ← ty N t.module ps x.2), drop := ← d.mapM fnOf, next := ← nx.mapM fnOf, room := ← r.mapM fnOf } }
  for (t, n) in N.enums do
    let .enum _ ps c v r := t.item | throw "N0"
    D := { D with enums := D.enums.push { name := n, params := ps.length, common := c.map (·.1), node := r.isSome, room := ← r.mapM fnOf, variants := ← v.mapM fun x => return (x.1, ← (c.map (·.2) ++ x.2).mapM (ty N t.module ps ·)) } }
  for t in p do
    if let .func f := t.item then
      let (ps, r) ← sig N t.module (f.params.map fun x => (x.ty, x.lend)) f.ret
      let some_ := (List.range ps.length).filter fun i => views D (ps.getD i .void)
      let from_ ← match f.from_ with
        | none => pure (if views D r then some_ else [])
        | some l => do
          need (views D r) "N4 from behind what leads nowhere"
          l.mapM fun n => match f.params.findIdx? (·.name = n) with
            | some i => do need (some_.contains i) "N5 nothing can lead into this"; return i
            | none => throw "D25 from what is no parameter"
      D := { D with sigs := D.sigs.push { name := f.name, params := ps, ret := r, never := f.never, bare := f.bare, root := f.root, text := f.text, from_ := some from_ } }
  for t in p do
    if let .global n m k e := t.item then
      need (k.isSome || e.isSome) "G10 a type or a first value"
      let g ← match k, e with | some k, _ => ty N t.module [] k | none, some e => firstType N D t.module e | none, none => throw "G10 a type or a first value"
      if let some e := e then begins N D t.module g e
      else do
        need (!D.own g || zeros D Defs.deep g) "G11 zeros that would have an owner"
        need (!D.points Defs.deep g) "S28 a pointer without a value"
      D := { D with globals := D.globals.push { name := n, ty := g, mutable := m } }
  return D
end Ku
