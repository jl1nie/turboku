"""Generate observational final-pass replay checker from actual Judge.flow.
No changes to Judge, no reimplementation of its control flow."""
import pathlib,re,sys
root,out=map(pathlib.Path,sys.argv[1:])
ku=root/"verify/lean/proof/Ku"
data=(ku/"Judge.lean").read_text()
flow=data[data.index("partial def flow (c : Cx)"):data.index("/-- Whom a function names.")]
flow=flow.replace("partial def flow (c : Cx) : W × Array (List (Nat × Bool)) :=", "partial def flowReplay (c : Cx) (l : Array (List (Nat × Bool))) : W × Array (List (Nat × Bool)) × Nat × List Nat :=")
flow=flow.replace("  let mut turned :","  let mut checked := 0\n  let mut bad : List Nat := []\n  let mut turned :")
flow=flow.replace("      let (w', l) := goes c k w","      if last then\n        checked := checked + 1\n        if !goneReplayCheck c l k w then bad := k :: bad\n      let (w', l) := goes c k w")
flow=flow.replace("  return (w, gone)","  return (w, gone,checked,bad)")
assert "goneReplayCheck" in flow and "return (w, gone,checked,bad)" in flow
defs=(ku/"EventGoneReplay.lean").read_text()
a=defs.index("deriving instance DecidableEq for Fact");b=defs.index("theorem gone_replay_exact")
scope=(ku/"EventScope.lean").read_text()
scope=scope[scope.index("def scopeRoots"):scope.index("def eventScope")]
scanner=(root/"verify/found/gone-replay-scan.lean").read_text()
out.write_text("import Ku.Load\nnamespace Ku.Event.Revised\nopen Ku Ku.Base Ku.Judge\n"+defs[a:b]+scope+flow+"\nend Ku.Event.Revised\n"+scanner)
