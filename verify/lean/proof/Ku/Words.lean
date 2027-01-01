import Ku.Load
import Ku.Shape
/-! `usize` is a number of 16 bits: the types of a program, and its world, with that said. -/
namespace Ku
partial def Ty.word_ : Ty → Ty
  | .usize => .u16
  | .ptr t => .ptr t.word_ | .lent t m => .lent t.word_ m | .ref t => .ref t.word_ | .arr n t => .arr n t.word_ | .slice t m => .slice t.word_ m | .list n t => .list n t.word_
  | .fn p r => .fn (p.map word_) r.word_ | .clo p r => .clo (p.map word_) r.word_
  | .struct n l => .struct n (l.map word_) | .enum n l => .enum n (l.map word_)
  | t => t
def Defs.words (D : Defs) : Defs := { D with structs := D.structs.map fun s => { s with fields := s.fields.map fun (n, t) => (n, t.word_) }, enums := D.enums.map fun e => { e with variants := e.variants.map fun (n, l) => (n, l.map (·.word_)) } }
end Ku
open Ku Ku.Judge Ku.Cover in
def world (p : Loaded) : World :=
  let f (k : Nat) : FunI := p.fs.getD k default
  let ty (k x : Nat) : Ty := ((f k).types.getD x .void).word_
  { D := p.D.words, ty, params := fun k => (f k).params.map (ty k),
    ret := fun k => match (f k).sig with
      | some s => s.ret.word_
      | none => ((f k).evs.toList.findSome? fun e => match e.what with | .ret (some x) => some (ty k x) | _ => none).getD .void
    globs := p.case.pr.globs.length, glob := fun g => (p.D.globals.getD (g - 1) default).ty.word_ }
