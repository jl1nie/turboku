"""Generate the cursor comparison from the exact executable definitions."""
import pathlib,re,sys
root,out=map(pathlib.Path,sys.argv[1:])
ku=root/"verify/lean/proof/Ku"
def get_def(name,data):
    m=re.search(r"^def "+re.escape(name)+r"\b[\s\S]*?(?=^\S|\Z)",data,re.M)
    if not m: raise ValueError(name)
    return m.group(0).rstrip()
modules={
 "EventShapeIterator":["iteratorPartShape","partShapeExtended"],
 "EventShapeMakeExtended":["partsShapeExtended","makeShapeExtended","evShapeExtended"],
 "EventScope":["scopeRoots","scopeNames","scopeGrow","scopeClose","functionScope"],
}
chunks=[]
for module,names in modules.items():
    data=(ku/(module+".lean")).read_text()
    chunks += [get_def(name,data) for name in names]
data=(ku/"EventEachCursor.lean").read_text()
chunks.append(data[data.index("\nmutual\n"):data.index("\ndef eachCursorNames")])
chunks += [get_def(name,data) for name in ["eachCursorNames","eachCursorVar","eachCursorType","eachCursorFn","eachEventsT","loadEachCandidate"]]
scanner=(root/"verify/found/each-cursor-scan.lean").read_text()
scanner=re.sub(r"^import Ku\.(EventScope|EventBareMake|EventEachCursor)\s*\n","",scanner,flags=re.M)
out.write_text("import Ku.Load\nimport Ku.Shape\nimport Ku.Library\nnamespace Ku.Event.Revised\nopen Ku.Base Ku.Judge Ku.Cover\n"+"\n\n".join(chunks)+"\nend Ku.Event.Revised\n\n"+scanner)
