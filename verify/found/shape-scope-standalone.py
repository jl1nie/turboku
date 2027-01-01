"""Extract executable checks verbatim from checked Lean modules.

No proof module is reimplemented here. This keeps the independent corpus
sample runner small without having to build all of F for each measurement.
"""
import pathlib, re, sys
root=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
ku=root/"verify/lean/proof/Ku"
sources={
 "EventShapeIterator": ["iteratorPartShape","partShapeExtended"],
 "EventShapeMakeExtended": ["partsShapeExtended","makeShapeExtended","evShapeExtended"],
 "EventBareMake": ["barePartShape"],
 "EventScope": ["scopeRoots","scopeNames","scopeGrow","scopeClose","functionScope","eventScope",
   "closedScope","machineNamed","scopeMachineNamed","functionScopeCheck",
   "scopePromise","isExternalScope","eventScopeCheck","scopedShapeCheck","externalByPolicy","scopedPolicyCheck"],
}
def get_def(name, data):
    pattern=r"^def "+re.escape(name)+r"\b[\s\S]*?(?=^\S|\Z)"
    m=re.search(pattern,data,re.M)
    if not m: raise ValueError(name)
    return m.group(0).rstrip()
chunks=[]
for module,names in sources.items():
    data=(ku/(module+".lean")).read_text()
    chunks += [get_def(name,data) for name in names]
scanner=(root/"verify/found/shape-scope-scan.lean").read_text()
scanner=re.sub(r"^import Ku\.(EventScope|EventBareMake)\s*\n","",scanner,flags=re.M)
out.write_text("import Ku.Load\nimport Ku.Shape\nimport Ku.Library\nnamespace Ku.Event.Revised\nopen Ku.Base Ku.Judge Ku.Cover\nset_option autoImplicit true\n"+"\n\n".join(chunks)+"\nend Ku.Event.Revised\n\n"+scanner)
