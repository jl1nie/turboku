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
 "EventScope":["scopeRoots","scopeNames","scopeGrow","scopeClose","functionScope","closedScope"],
}
chunks=[]
for module,names in modules.items():
    data=(ku/(module+".lean")).read_text()
    chunks += [get_def(name,data) for name in names]
data=(ku/"EventNicheMatch.lean").read_text()
chunks.append(get_def("nicheDestination",data))
data=(ku/"EventNicheRewrite.lean").read_text()
chunks += [get_def(name,data) for name in ["nichePlaceUses","nicheNumUses","nichePartUses","nicheEventUses",
    "nicheResets","nicheFalseSafe","nicheShapeWorld","nichePair","nicheEvents","normalizeBareEvents","loadNicheEventCandidate"]]
scanner=(root/"verify/found/niche-match-scan.lean").read_text()
scanner=re.sub(r"^import Ku\.(EventScope|EventBareMake|EventNicheRewrite)\s*\n","",scanner,flags=re.M)
out.write_text("import Ku.Load\nimport Ku.Shape\nimport Ku.Library\nnamespace Ku.Event.Revised\nopen Ku.Base Ku.Judge Ku.Cover\n"+"\n\n".join(chunks)+"\nend Ku.Event.Revised\n\n"+scanner)
