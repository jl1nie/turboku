import Ku.FirstScope
import Ku.FContracts
import Ku.EventIntSite

/-! # The whole theorem, for the programs of `Scope`

`first_right`: a program in the scope that the judge takes does not break, whatever comes in and however long it runs.

*That the judge takes it* is here `accepts p C`. `solve` of the judge looks for what is true at each event, and that search is not a function
that Lean reasons about. So what it found is handed over, `C`, and `accepts` has the judge go over each event once more (`goes`, the
judge's own function): it has no complaint, what it then knows is no less than what `C` says of the next event, and nothing is done that the
tables do not say. `C` is not trusted: a wrong one is not accepted. `certify` (FirstCertify.lean) makes one from `solve`.

*What is still open* is `Left`: one field for each part, with who shows it. It is a hypothesis of `first_right` and no axiom. -/
namespace Ku.First
open Ku Ku.Base Ku.Judge Ku.Cover Ku.Event.Revised
set_option autoImplicit false

/-! ## What the judge found -/

structure FnCert where
  /-- what is known at each event; nothing: nobody gets there -/
  facts : Array (Option Fact) := #[]
  /-- what is cleaned up behind it -/
  gone : Array (List (Nat × Bool)) := #[]
  /-- the variables that may have ended there -/
  dead : Array (List Nat) := #[]
  /-- the names that stand for something there, with or without a value -/
  bound : Array (List Nat) := #[]
  /-- the literal that the event before put into a variable -/
  lit : Array (Option (Nat × Int)) := #[]
  /-- a node that was there before was put into one that was made here -/
  mixed : Bool := false
  deriving Inhabited

structure Cert where
  t : Tables
  fns : Array FnCert
  deriving Inhabited

section
variable (p : Loaded) (C : Cert)

def fn (k : Nat) : FunI := p.fs.getD k default
def fc (k : Nat) : FnCert := C.fns.getD k default

/-- The function as the judge looks at it: what is cleaned up is settled. -/
def jf (k : Nat) : FunI := { fn p k with gone := some (fc C k).gone }

def cx (k : Nat) : Cx :=
  { D := p.D, fs := p.fs, code := p.code, t := C.t, me := k, f := jf p C k, o := {atUse := true}, nums := true }

def fact (k i : Nat) : Fact := ((fc C k).facts.getD i none).getD {vs := #[]}

/-- From where event `i` is looked at. What the tables say of the whole function counts from the first event on. -/
def at_ (k i : Nat) : W := { f := fact C k i, sum := C.t.sums.getD k {}, mixed := (fc C k).mixed }

/-! ## The program for the machine -/

def mev (k i : Nat) : Base.Ev :=
  let f := fn p k
  let e := f.evs.getD i default
  { what := e.what, to := e.to, by_ := e.by_, gone := (fc C k).gone.getD i [], anew := writesArena p.D f.types e.what }

def mfun (k : Nat) : Base.Fun :=
  let f := fn p k
  let was := p.case.pr.funs.getD k { params := f.params, evs := [] }
  { was with params := f.params, prim := f.prim, solo := (List.range f.types.size).filter fun x => p.D.own (f.types.getD x .void),
             evs := (List.range f.evs.size).map (mev p C k) }

def globs : List Val := p.case.pr.globs.zipIdx.map fun (v,i) => if i = 0 then v else Mean.globalSlots p.D Defs.deep ((p.D.globals.getD (i-1) default).ty) v

/-- **The machine's program**: the events of the compiler's meaning, with what the judge has cleaned up. -/
def pr : Prog := { funs := (List.range p.fs.size).map (mfun p C), globs := globs p }

def main : Nat := (p.fs.findIdx? (·.name == "main")).getD ((p.fs.findIdx? (·.name.startsWith "t_")).getD 0)

/-! ## The types -/

def S : World :=
  { D := p.D, ty := fun k x => (fn p k).types.getD x .void, params := fun k => (fn p k).params.map fun x => (fn p k).types.getD x .void
    ret := fun k => match (fn p k).sig with
      | some s => s.ret
      | none => ((fn p k).evs.toList.findSome? fun e => match e.what with | .ret (some x) => some ((fn p k).types.getD x .void) | _ => none).getD .void
    globs := p.case.pr.globs.length
    -- 0 is the memory that nobody names
    glob := fun g => if g = 0 then .arr 256 .u8 else (p.D.globals.getD (g - 1) default).ty
    -- what the scope leaves out is not in memory either
    bare := Scope p }

/-! ## The checks -/

def dead (k i : Nat) : List Nat := (fc C k).dead.getD i []
def bound (k i : Nat) : List Nat := (fc C k).bound.getD i []
def lit (k i : Nat) : Option (Nat × Int) := (fc C k).lit.getD i none

/-- The variables that end with the event. -/
def ended : Do → List Nat | .end_ l | .turn l | .fail l => l | _ => []

/-- Whose slot may have ended behind the event, if that is so of `l` before it: a name that begins has a new one. -/
def deadAfter (e : Do) (l : List Nat) : List Nat := (match e with | .begin_ x _ => l.filter (· != x) | _ => l) ++ ended e

/-- All ways on from here lead to where no more is taken for known than is. -/
def waysOk (k i : Nat) : Bool := (goes (cx p C k) i (at_ C k i)).2.all fun (t,f) =>
  ((fc C k).facts.getD t none).isSome && (fact C k t).vs.size == f.vs.size && (fact C k t).has f

def namesOk (k i : Nat) : Bool :=
  let e := mev p C k i
  e.to.all fun t => (deadAfter e.what (dead C k i)).all (dead C k t).contains &&
    (bound C k t).all (fun x => (bound C k i).contains x || (Ku.Event.Revised.binds e.what).contains x) &&
    match lit C k t with
    | none => true
    | some (x,n) => e.gone.isEmpty && isAny e.by_ && match e.what with | .def_ y .same [.num (.lit m)] => y == x && m == n | _ => false

/-- What the event does is in the tables: the whole of it, as `solve` asks at its end. -/
def tablesOk (k i : Nat) : Bool :=
  let w := (goes (cx p C k) i (at_ C k i)).1
  let t := C.t
  t.sums.getD k {} == (t.sums.getD k {}).join (w.sum.less fun _ => false) &&
  (w.globs.all fun (x,v) => { (t.globs.getD x {}).join v with has := .full } == t.globs.getD x {}) &&
  (let v := t.nodes.join w.nodes; v.loans == t.nodes.loans && v.codes == t.nodes.codes) &&
  (w.gets.all fun (j,x,l) => l.all (((t.gets.getD j []).lookup x).getD []).contains) &&
  w.gives.all fun (j,l) =>
    let h := fn p j
    h.params.all fun x => match ((t.given.getD j none).getD []).lookup x with
      | some (some (a,b)) => match ((l.lookup x).getD none).or ((fullOf h.types (.var x)).or (fullOf h.types (.len x))) with
        | some (a',b') => a ≤ a' && b' ≤ b
        | none => false
      | _ => true

/-- What the names say is asked of every event, the rest where somebody gets to. -/
def eventOk (k i : Nat) : Bool := namesOk p C k i && (!((fc C k).facts.getD i none).isSome ||
  (decide (Ok (cx p C k) (goes (cx p C k) i (at_ C k i)).1) && waysOk p C k i && tablesOk p C k i &&
   (Ku.Event.Revised.evShapeExtended (S p) k (fn p k |>.evs.getD i default).what).isNone))

def entryOk (k : Nat) : Bool :=
  let f := fn p k
  ((fc C k).facts.getD 0 none).isSome && (fact C k 0).vs.size == (begins (cx p C k)).vs.size && (fact C k 0).has (begins (cx p C k)) &&
  (bound C k 0).all f.params.contains && (lit C k 0).isNone && decide f.params.Nodup && f.params.all (· < f.types.size)

def funOk (k : Nat) : Bool := (fn p k).evs.size > 0 && (fc C k).facts.size == (fn p k).evs.size && entryOk p C k &&
  (List.range (fn p k).evs.size).all (eventOk p C k)

/-- **The judge takes it**: of each function that runs, each event that somebody gets to. -/
def accepts : Bool := functionScopeCheck p (functionScope p) && (functionScope p).contains (main p) && main p < p.fs.size && (fn p (main p)).params.isEmpty &&
  p.fs.size == p.case.pr.funs.length && (functionScope p).all fun k => k < p.fs.size && funOk p C k

end
end Ku.First
