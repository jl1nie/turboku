"""The scanner of event-forms-scan.lean with the judge's own `flow`, which also hands out what each event of the last pass
lacks (Ku/EventForms.lean). Judge is not changed and its control flow is not written again."""
import pathlib,sys
root,out=map(pathlib.Path,sys.argv[1:])
ku=root/"verify/lean/proof/Ku"
data=(ku/"Judge.lean").read_text()
flow=data[data.index("partial def flow (c : Cx)"):data.index("/-- Whom a function names.")]
def sub(a,b):
    global flow
    assert flow.count(a)==1,(a,flow.count(a)); flow=flow.replace(a,b)
sub("partial def flow (c : Cx) : W × Array (List (Nat × Bool)) :=","partial def flowForms (c : Cx) : W × Array (List (Nat × Bool)) × List (Nat × List String) :=")
sub("  let mut turned :","  let mut forms : List (Nat × List String) := []\n  let mut turned :")
sub("      let (w', l) := goes c k w","      if last && !forms.any (·.1 == k) then forms := (k, Forms.formGaps c w.f k) :: forms\n      let (w', l) := goes c k w")
sub("  return (w, gone)","  return (w, gone, forms)")
scope=(ku/"EventScope.lean").read_text()
scope=scope[scope.index("def scopeRoots"):scope.index("def eventScope")]
types=(ku/"ShapeRun.lean").read_text()
types=types[types.index("namespace Ku"):types.index("/-- The events that somebody")]
out.write_text("import Ku.Load\nimport Ku.EventForms\nnamespace Ku.Event.Revised\nopen Ku Ku.Base Ku.Judge\n"+scope+flow+"\nend Ku.Event.Revised\n"+types+"\n"+(root/"verify/found/event-forms-scan.lean").read_text())
