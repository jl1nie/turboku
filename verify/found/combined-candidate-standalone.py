"""Build candidate loader from exact checked executable definitions.
Judge selection is provided by the separate old/new build directories."""
import pathlib,re,sys
root,out=map(pathlib.Path,sys.argv[1:])
ku=root/"verify/lean/proof/Ku"
def get_def(name,data):
    m=re.search(r"^def "+re.escape(name)+r"\b[\s\S]*?(?=^\S|\Z)",data,re.M)
    if not m: raise ValueError(name)
    return m.group(0).rstrip()
modules={
 "EventScope":["scopeGrow","scopeClose","closedScope"],
 "EventNicheMatch":["nicheDestination"],
 "EventNicheRewrite":["nichePlaceUses","nicheNumUses","nichePartUses","nicheEventUses",
    "nicheResets","nicheFalseSafe","nicheShapeWorld","nichePair","nicheEvents","normalizeBareEvents"],
}
chunks=[]
for module,names in modules.items():
    data=(ku/(module+".lean")).read_text()
    chunks += [get_def(name,data) for name in names]
data=(ku/"EventEachCursor.lean").read_text()
chunks.append(data[data.index("\nmutual\n"):data.index("\ndef eachCursorNames")])
chunks += [get_def(name,data) for name in
 ["eachCursorNames","eachCursorVar","eachCursorType","eachCursorFn","eachEventsT","loadEachCandidate"]]
scanner=(root/"verify/found/combined-candidate-audit.lean").read_text()
out.write_text("import Ku.Load\nimport Ku.Shape\nnamespace Ku.Event.Revised\nopen Ku.Base Ku.Judge Ku.Cover\n"+
 "\n\n".join(chunks)+"\nend Ku.Event.Revised\n\n"+scanner)
