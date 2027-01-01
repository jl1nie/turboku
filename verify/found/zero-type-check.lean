import Ku.EventZeroFit
import Ku.Load
open Ku Ku.Judge Ku.Cover Ku.Base

def main (args : List String) : IO Unit := do
  for file in args do
    let txt ← IO.FS.readFile file
    let mut cases := 0
    let mut allBegins := 0
    let mut badBegins := 0
    let mut allGlobals := 0
    let mut badGlobals := 0
    for c in (txt.splitOn "### ").drop 1 do
      match Ku.load c 1 with
      | .error _ => pure ()
      | .ok p =>
        cases := cases + 1
        for f in p.fs do
          for e in f.evs do
            match e.what with
            | .begin_ x _ =>
              let t := f.types.getD x .void
              if Ku.Mean.hasArray p.D t then
                allBegins := allBegins + 1
                unless zeroReady p.D Defs.deep t do
                  badBegins := badBegins + 1
                  IO.println s!"BAD_BEGIN {p.name} {f.name} {x} {repr t}"
            | _ => pure ()
        for (v,i) in p.case.pr.globs.zipIdx do
          if i != 0 then
            allGlobals := allGlobals + 1
            let t := (p.D.globals.getD (i-1) default).ty
            unless globalInputOk p.D Defs.deep t v do
              badGlobals := badGlobals + 1
              IO.println s!"BAD_GLOBAL {p.name} {i} {repr t}"
    IO.println s!"{file}: cases {cases}; array begins {allBegins} failures {badBegins}; globals {allGlobals} failures {badGlobals}"
