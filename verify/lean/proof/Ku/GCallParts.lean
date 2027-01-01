import Ku.GPlaces
/-! # G 4: what `calls` does, in parts

The same steps in the same order as `Judge.calls` (`calls_split`); each part has a name here, so that something can be proven of each. The text is
that of `calls`, cut by a script. -/
namespace Ku.G
open Ku.Base Ku.Judge
set_option linter.unusedVariables false
/-- What it uses: nothing there is changed by another name, all is there, and is looked at. -/
def callUse (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (via : List Loan) : J (List (Loc × List Loan) × Option (List Loc)) := do
  let outer (l : Loc) : Bool := match l with | .var _ => true | .out x _ => !(args.any (·.1 == x)) | _ => false
  let told := g.caught.all fun x => via.any (·.loc == .var x)
  let used ← (s.touch.filter (!lost ·)).mapM fun l => do return (l, ← as_ { loc := l, w := true })
  for (l, way, turn) in s.writes do
    let a ← as_ { loc := l, way, w := true }
    -- By one name, too, if that is more than one reference there: one may lead to a list, and another one to what is in it.
    for (m, b) in used do if m == l && !oneRef g.types l && !turn.isEmpty then
      for x in a do for y in b do
        let one ← exact x.loc
        if x.loc == y.loc && (!one || meets x.way y.way) && (insides (if one then y.way.drop x.way.length else y.way)).any turn.contains then
          err s!"R4 {g.name} changes by one reference what another one leads into ({reprStr l} {reprStr x.loc})"
    for (m, b) in used do if m != l && !(outer l && outer m && !told) then
      for x in a do for y in b do
        let own := match x.loc with | .var _ | .out .. | .glob _ => true | _ => false
        let deep := !turn.isEmpty && ((insides y.way).any turn.contains || s.inner.any fun (u, e) => u == m && turn.contains e)
        if x.loc == y.loc && (own && !(x.far || y.far) || deep) && (!(← exact x.loc) || meets x.way y.way) then err s!"R8 {g.name} changes by one name what it uses by another one ({reprStr l} {reprStr m} {reprStr x.loc})"
  let busy ← lentNow
  if known then for g in s.needs do looks (.glob g)
  for (l, b) in used do
    let by1 := match l with | .out x _ => (match args.lookup x with | some g => (g.v.loans.map (·.by_)).flatten | none => [x]) | _ => []
    for a in b do
      if !(l matches .glob _) then looks a.loc
      touch a.loc
      if let .var y := a.loc then if let .bad w := (← vf y).has then err s!"{w} ({y}, in {g.name})"
      act a .read (a.by_ ++ by1) busy
  for (l, _) in s.inner do for a in ← as_ { loc := l } do if a.loc matches .glob _ | .node | .text then err s!"R4 a reference into an enum or a list that is in no variable, in {g.name}"
  return (used, busy)
/-- What it writes. -/
def callWrite (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (busy : Option (List Loc)) : J Unit := do
  for (l, e) in s.inner do for a in ← as_ { loc := l } do if !(← mine a.loc) then tell fun s => { s with inner := un s.inner [(a.loc, e)] }
  for (l, way, turn) in s.writes do do
    let by1 := match l with | .out x _ => (match args.lookup x with | some g => (g.v.loans.map (·.by_)).flatten | none => [x]) | _ => []
    for a in ← as_ { loc := l, way, w := true } do write a (.of turn) (a.by_ ++ by1) busy
/-- (H) The nodes that it makes, and of which arenas. -/
def callMade (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J (List (Option Loc × List Arena)) := do
  let mut rooms : List Arena := []
  for (a, t) in s.rooms do rooms := un rooms ((← as_ { loc := a }).map fun b => (b.loc, t))
  tell fun u => { u with rooms := un u.rooms rooms }
  let made ← s.made.mapM fun (l, ar) => do return (l, ← ar.mapM fun (a, t) => do return (← as_ { loc := a }).map fun b => (b.loc, t))
  let made : List (Option Loc × List Arena) := made.map fun (l, ar) => (l, ar.flatten)
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  classes (made.flatMap fun (_, ar) => one ar)
  return made
/-- What it puts into places of others. -/
def callStore (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J Unit := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  for (l, m) in s.stores do if !lost l then
    if lost m.loc then err "R6 a closure puts what it gets into a variable outside of it" else
    let g' : Got := { v := { has := .full, loans := ← as_ m }, young := ← oldOf [m.loc] }
    for a in ← as_ { loc := l } do store a g' (.lent .void false) false false
  for (l, j) in s.funs do if !lost l then for a in ← as_ { loc := l } do store a { v := { has := .full, codes := [j] }, sure := ← allMarks } (.fn [] .void) false false
/-- (H) How old the nodes are that it puts there. -/
def callAge (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (made : List (Option Loc × List Arena)) : J Unit := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for (l, ar) in made do if let some l := l then if !lost l then let y ← since ar; goes l y (y.filterMap fun (m, h) => if h then some m else none)
  if !s.olds.isEmpty then
    -- Any that it had got or could get at.
    let mut y ← ages ((← (s.touch.filter fun l => l matches .glob _ | .node).mapM src).flatten ++ [.node])
    for (_, a) in args do y := y ++ a.young
    for x in g.caught do y := y ++ (← ages (← src (.out x 1)))
    for l in s.olds do if !lost l then
      goes l y
      for a in ← as_ { loc := l } do if !(← mine a.loc) && a.loc != .text && a.loc != .raw then
        let t ← match nodeOf l with | some a => do pure (← baseOf a).loc | none => pure a.loc
        if c.o.tell && t == .node then err s!"note: {g.name} puts something that may be old into a node that may be old"
        tell fun s => { s with olds := un s.olds [t] }
/-- (H) What it uses after an arena began again. -/
def callPast (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J Unit := do
  for l in s.past do if !lost l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
/-- (H) An arena begins again. -/
def callAnew (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J Unit := do
  if s.anew then anew
/-- (H) The arena that gave memory last. -/
def callLast (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J Unit := do
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
/-- (H) Marks. -/
def callMarks (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (made : List (Option Loc × List Arena)) : J (List Nat) := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  return marks
/-- (H) What it left behind. -/
def callLeft (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) : J Unit := do
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
/-- What comes back. -/
def callRes (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (made : List (Option Loc × List Arena)) (marks : List Nat) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  let mut marks := marks
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom0 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let mut rooms : List Arena := []
  for (a, t) in s.rooms do rooms := un rooms ((← as_ { loc := a }).map fun b => (b.loc, t))
  tell fun u => { u with rooms := un u.rooms rooms }
  let made ← s.made.mapM fun (l, ar) => do return (l, ← ar.mapM fun (a, t) => do return (← as_ { loc := a }).map fun b => (b.loc, t))
  let made : List (Option Loc × List Arena) := made.map fun (l, ar) => (l, ar.flatten)
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  classes (made.flatMap fun (_, ar) => one ar)
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for (l, m) in s.stores do if !lost l then
    if lost m.loc then err "R6 a closure puts what it gets into a variable outside of it" else
    let g' : Got := { v := { has := .full, loans := ← as_ m }, young := ← oldOf [m.loc] }
    for a in ← as_ { loc := l } do store a g' (.lent .void false) false false
  for (l, j) in s.funs do if !lost l then for a in ← as_ { loc := l } do store a { v := { has := .full, codes := [j] }, sure := ← allMarks } (.fn [] .void) false false
  for (l, ar) in made do if let some l := l then if !lost l then let y ← since ar; goes l y (y.filterMap fun (m, h) => if h then some m else none)
  if !s.olds.isEmpty then
    -- Any that it had got or could get at.
    let mut y ← ages ((← (s.touch.filter fun l => l matches .glob _ | .node).mapM src).flatten ++ [.node])
    for (_, a) in args do y := y ++ a.young
    for x in g.caught do y := y ++ (← ages (← src (.out x 1)))
    for l in s.olds do if !lost l then
      goes l y
      for a in ← as_ { loc := l } do if !(← mine a.loc) && a.loc != .text && a.loc != .raw then
        let t ← match nodeOf l with | some a => do pure (← baseOf a).loc | none => pure a.loc
        if c.o.tell && t == .node then err s!"note: {g.name} puts something that may be old into a node that may be old"
        tell fun s => { s with olds := un s.olds [t] }
  for l in s.past do if !lost l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom1 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for (l, m) in s.stores do if !lost l then
    if lost m.loc then err "R6 a closure puts what it gets into a variable outside of it" else
    let g' : Got := { v := { has := .full, loans := ← as_ m }, young := ← oldOf [m.loc] }
    for a in ← as_ { loc := l } do store a g' (.lent .void false) false false
  for (l, j) in s.funs do if !lost l then for a in ← as_ { loc := l } do store a { v := { has := .full, codes := [j] }, sure := ← allMarks } (.fn [] .void) false false
  for (l, ar) in made do if let some l := l then if !lost l then let y ← since ar; goes l y (y.filterMap fun (m, h) => if h then some m else none)
  if !s.olds.isEmpty then
    -- Any that it had got or could get at.
    let mut y ← ages ((← (s.touch.filter fun l => l matches .glob _ | .node).mapM src).flatten ++ [.node])
    for (_, a) in args do y := y ++ a.young
    for x in g.caught do y := y ++ (← ages (← src (.out x 1)))
    for l in s.olds do if !lost l then
      goes l y
      for a in ← as_ { loc := l } do if !(← mine a.loc) && a.loc != .text && a.loc != .raw then
        let t ← match nodeOf l with | some a => do pure (← baseOf a).loc | none => pure a.loc
        if c.o.tell && t == .node then err s!"note: {g.name} puts something that may be old into a node that may be old"
        tell fun s => { s with olds := un s.olds [t] }
  for l in s.past do if !lost l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom2 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for (l, ar) in made do if let some l := l then if !lost l then let y ← since ar; goes l y (y.filterMap fun (m, h) => if h then some m else none)
  if !s.olds.isEmpty then
    -- Any that it had got or could get at.
    let mut y ← ages ((← (s.touch.filter fun l => l matches .glob _ | .node).mapM src).flatten ++ [.node])
    for (_, a) in args do y := y ++ a.young
    for x in g.caught do y := y ++ (← ages (← src (.out x 1)))
    for l in s.olds do if !lost l then
      goes l y
      for a in ← as_ { loc := l } do if !(← mine a.loc) && a.loc != .text && a.loc != .raw then
        let t ← match nodeOf l with | some a => do pure (← baseOf a).loc | none => pure a.loc
        if c.o.tell && t == .node then err s!"note: {g.name} puts something that may be old into a node that may be old"
        tell fun s => { s with olds := un s.olds [t] }
  for l in s.past do if !lost l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom3 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  for l in s.past do if !lost l then for a in ← as_ { loc := l } do
    if a.loc == .node then err s!"R5 {g.name} lets an arena begin again, and then uses a node that it gets" else
    if !(← mine a.loc) then tell fun u => { u with past := un u.past [a.loc] }
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom4 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  if s.anew then anew
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom5 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  if !s.last.isEmpty then
    let mut ar : List Arena := []
    for (a, t) in s.last do ar := un ar ((← as_ { loc := a }).map fun b => (b.loc, t))
    upd fun f => { f with last := if s.idle then oneOf f.last ar else ar }
  -- Marks.
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom6 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  let mut marks : List Nat := []
  let had := (← get).f.marks
  for (p, a) in args do if a.marks.isEmpty && !a.cared && holdsMark c.D Defs.deep (g.types.getD p .void) then err s!"R5 nobody knows what the mark is of that {g.name} gets"
  for (p, a) in args do for m in a.marks do
    if s.keeps.contains p then
      -- Some of it comes back, and some of it may go: then it is known by another name.
      if s.backs.contains p then
        upd fun f => { f with marks := (f.marks.filter (·.var == m)).map (fun n => { n with var := 1000006 }) ++ f.marks }
        marks := un marks [1000006]
      else marks := un marks [m]
    if s.backs.contains p then
      for x in had do if x.var == m && s.needs.any (fun g => x.young.contains (.glob g)) then err s!"R5 {g.name} gets a mark, and looks at a global variable that may lead to a node of its time"
      for (_, b) in args do if b.young.any (fun (n, y) => n == m && y) then err s!"R5 {g.name} gets a mark and a node of its time"
      back m
    else if !s.keeps.contains p then upd fun f => { f with marks := f.marks.filter (·.var != m) }
  -- One that was lent is another one now: all nodes that are made from the call on are of its time.
  for l in s.swaps do if !lost l then
    let p := match l with | .var x | .out x _ => x | _ => 0
    for l in ← as_ { loc := l } do match ← (match l.loc with | .out x _ => do return (if ← ofClo l.loc then some (BEHIND x) else l.loc.mark) | l => pure l.mark) with
      | none => err "R5 a mark is taken out of what nobody follows"
      | some y =>
        if !(← mine l.loc) then tell fun u => { u with swaps := un u.swaps [l.loc] }
        let was := (← get).f.marks.find? (·.var == y)
        if s.keeps.contains p then if let some m := was then
          upd fun f => { f with marks := { m with var := 1000003 } :: f.marks }
          marks := un marks [1000003]
        if s.backs.contains p then
          let time := ((← get).f.marks.find? (·.var == y)).map (·.young) |>.getD []
          if args.any (fun (_, b) => b.young.any fun (n, h) => n == y && h) || used.any (fun (_, b) => b.any fun a => time.contains a.loc && a.loc matches .var _) || s.needs.any (fun g => time.contains (.glob g)) then
            err s!"R5 {g.name} gets a mark and a node of its time"
          back y
        upd fun f => { f with marks := ⟨y, [], [], [], (was.map (·.of)).getD []⟩ :: f.marks.filter (·.var != y) }
        -- What it made may be of the time of the new one.
        for (m, _) in made do if let some m := m then if !lost m then goes m [(y, true)]
  for (l, p) in s.puts do if !lost l then
    if !known && g.params.contains p then err "R5 a closure puts a mark that it gets into a variable outside of it" else
    for a in ← as_ { loc := l } do match a.loc.mark with
      | none => err "R5 a mark goes where nobody follows"
      | some y => for m in had do if ((args.lookup p).map (·.marks)).getD [p] |>.contains m.var then
          upd fun f => { f with marks := { m with var := 1000004 } :: f.marks }
          renames 1000004 y
  -- What it left behind.
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
/-- From there on. -/
def callFrom7 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) (marks : List Nat) : J Got := do
  let src (l : Loc) : J (List Loc) := do match l with
    | .out x d => do
      let own ← if d == 1 && (args.lookup x).isNone then as_ { loc := .var x } else pure []
      return (← as_ { loc := l }).map (·.loc) ++ own.map (·.loc)
    | l => return [l]
  let oldOf (l : List Loc) : J (List (Nat × Bool)) := do
    let mut y : List (Nat × Bool) := []
    for m in l do
      if let .out x _ := m then if let some a := args.lookup x then y := y ++ a.young
      y := y ++ (← ages (← src m))
    return y
  let one (ar : List Arena) : List (List Arena) := if ar.isEmpty then [[]] else ar.map fun a => [a]
  let since (ar : List Arena) : J (List (Nat × Bool)) := do
    return (← get).f.marks.map fun m => (m.var, if isClass m.var then (one ar).contains m.arenas else m.arenas.isEmpty || ar.isEmpty || ar.any m.arenas.contains)
  -- The node that this argument leads to.
  let baseOf (g : Got) : J Base := do
    let loc : Loc ← match g.from_ with
      | [.var y] => do pure (if (c.f.params ++ c.f.caught).contains y && !views c.D (← ty y) then .out y 1 else .node)
      | _ => pure .node
    return { loc, young := g.young, sure := g.sure }
  let nodeOf (l : Loc) : Option Got := match l with | .out x 1 => (args.lookup x).filter fun _ => !views c.D (g.types.getD x .void) && shares c.D (g.types.getD x .void) | _ => none
  -- Who gets it: this place, or the node.
  let goes (l : Loc) (y : List (Nat × Bool)) (sure : List Nat := []) : J Unit := do
    match nodeOf l with
    | some a => agedIn (← baseOf a) y
    | none => for a in ← as_ { loc := l } do if a.loc == .node then agedIn {} y else aged a.loc y sure false
  let mut marks := marks
  if known then
    let one := !(← get).many_
    let mut left : List Loc := []
    for l in s.leaves do for a in ← as_ { loc := l } do match a.loc with
      | .var y => let v ← vf y; if v.has == .full || v.has == .maybe then setV y { v with has := .bad s!"R5 its node went with a mark in {g.name}" }
      | .node => err s!"R5 a mark goes in {g.name}, and an older node may lead to one of its time"
      | l => left := un left [l]
    upd fun f => { f with stale := un (if one then f.stale.filter fun | .glob g => !s.sets.contains g | _ => true else f.stale) left, fresh := if one then un f.fresh s.sets else f.fresh }
  -- What it put there is there when it is called again.
  caught
  let mut loans : List Loan := []
  for l in s.res.loans do loans := un loans (← as_ l)
  let y1 ← oldOf s.from_
  let y2 := (← (made.filter (·.1 == none)).mapM fun (_, ar) => since ar).flatten
  let y := y1 ++ y2
  let sure ← if s.older then pure [] else allMarks
  -- A new node may hold one that was there before: then this one's result does too.
  if !s.from_.isEmpty then modify fun w => { w with mixed := true }
  let from_ ← s.from_.mapM src
  if let some ar := s.mark then
    let mut ar' : List Arena := []
    for (a, t) in ar do ar' := un ar' ((← as_ { loc := a }).map fun b => (b.loc, t))
    -- It gets its name where the result goes.
    upd fun f => { f with marks := ⟨1000000, ar', [], [], []⟩ :: f.marks }
    marks := un marks [1000000]
  let r : Got := { v := { has := if s.comes then .full else .none, loans, codes := s.res.codes }, young := y, sure, marks, from_ := un from_.flatten [] }
  -- A mark that comes back is known by another name, and a node that was made there may be of the time of one that was made there.
  let r := if marks.contains 1000006 then r.named (args.flatMap (·.2.marks)) 1000006 else r
  return if marks.contains 1000000 && made.any (·.1 == none) then { r with young := r.young ++ [(1000000, true)] } else r
theorem from_0 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) : callFrom0 c s g args known lost as_ used caught = (callMade c s g args known lost as_ >>= fun made => callFrom1 c s g args known lost as_ used caught made) := by
  funext c0 w; cases known <;> rfl
theorem from_1 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom1 c s g args known lost as_ used caught made = (callStore c s g args known lost as_ >>= fun _ => callFrom2 c s g args known lost as_ used caught made) := by
  funext c0 w; cases known <;> rfl
theorem from_2 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom2 c s g args known lost as_ used caught made = (callAge c s g args known lost as_ made >>= fun _ => callFrom3 c s g args known lost as_ used caught made) := by
  funext c0 w; unfold callFrom2 callAge callFrom3; cases s.olds.isEmpty <;> rfl
theorem from_3 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom3 c s g args known lost as_ used caught made = (callPast c s g args known lost as_ >>= fun _ => callFrom4 c s g args known lost as_ used caught made) := by
  funext c0 w; cases known <;> rfl
theorem from_4 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom4 c s g args known lost as_ used caught made = (callAnew c s g args known lost as_ >>= fun _ => callFrom5 c s g args known lost as_ used caught made) := by
  funext c0 w; unfold callFrom4 callAnew callFrom5; cases s.anew <;> rfl
theorem from_5 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom5 c s g args known lost as_ used caught made = (callLast c s g args known lost as_ >>= fun _ => callFrom6 c s g args known lost as_ used caught made) := by
  funext c0 w; unfold callFrom5 callLast callFrom6; cases s.last.isEmpty <;> rfl
theorem from_6 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) : callFrom6 c s g args known lost as_ used caught made = (callMarks c s g args known lost as_ used made >>= fun marks => callFrom7 c s g args known lost as_ used caught made marks) := by
  funext c0 w; cases known <;> rfl
theorem from_7 (c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan)) (used : List (Loc × List Loan)) (caught : J Unit) (made : List (Option Loc × List Arena)) (marks : List Nat) : callFrom7 c s g args known lost as_ used caught made marks = (callLeft c s g args known lost as_ >>= fun _ => (caught >>= fun _ => callRes c s g args known lost as_ made marks)) := by
  funext c0 w; cases known <;> rfl

def callLost (known : Bool) (g : FunI) (l : Loc) : Bool := !known && match l with | .out x _ => g.params.contains x | _ => false
def callAs (args : List (Nat × Got)) (via : List Loan) (known : Bool) (g : FunI) (l : Loan) : J (List Loan) := if callLost known g l.loc then pure [] else seenAs args via l
def callCaught (k : Nat) (g : FunI) (via : List Loan) : J Unit := 
  for x in g.caught do for a in (let m := via.filter (·.loc == .var x); if m.isEmpty then via else m) do match a.loc with
    | .var y => getsFuns k x (← vf y)
    | .out y _ => do let l ← behind y; if !l.isEmpty then modify fun w => { w with gets := w.gets ++ [(k, x, l), (k, FUNS x, l)] }
    | _ => pure ()
theorem calls_split (k : Nat) (args : List (Nat × Got)) (known : Bool) (via : List Loan) : calls k args known via = (do
    let c ← read
    modify fun w => { w with asked := un w.asked [k] }
    let s := c.t.sums.getD k {}
    let g := c.fs.getD k default
    let lost := callLost known g
    let as_ := callAs args via known g
    if g.evs.isEmpty && g.prim == .no then err s!"no tree of {g.name}"
    callCaught k g via
    let (used, busy) ← callUse c s g args known lost as_ via
    callWrite c s g args known lost as_ busy
    callFrom0 c s g args known lost as_ used (callCaught k g via)) := by
  funext c w
  cases known <;> rfl
/-- **All parts in their order.** -/
theorem calls_parts (k : Nat) (args : List (Nat × Got)) (known : Bool) (via : List Loan) : calls k args known via = (do
    let c ← read
    modify fun w => { w with asked := un w.asked [k] }
    let s := c.t.sums.getD k {}
    let g := c.fs.getD k default
    let lost := callLost known g
    let as_ := callAs args via known g
    if g.evs.isEmpty && g.prim == .no then err s!"no tree of {g.name}"
    callCaught k g via
    let (used, busy) ← callUse c s g args known lost as_ via
    callWrite c s g args known lost as_ busy
    let made ← callMade c s g args known lost as_
    callStore c s g args known lost as_
    callAge c s g args known lost as_ made
    callPast c s g args known lost as_
    callAnew c s g args known lost as_
    callLast c s g args known lost as_
    let marks ← callMarks c s g args known lost as_ used made
    callLeft c s g args known lost as_
    callCaught k g via
    callRes c s g args known lost as_ made marks) := by
  rw [calls_split]
  simp only [from_0, from_1, from_2, from_3, from_4, from_5, from_6, from_7]
#print axioms calls_parts
end Ku.G
