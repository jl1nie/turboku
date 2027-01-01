"""One common-dump comparison for running holders, each and bare.
Old actual owner-aware Mean is used for candidate selection. Print counts
and stop on a bad/lost accepted complete tree in either version."""
import concurrent.futures, json, lzma, os, pathlib, re, subprocess, sys
root=pathlib.Path(os.environ["COMBINED_ROOT"]);root.mkdir(parents=True,exist_ok=True)
old,new=os.environ["COMBINED_OLD"],os.environ["COMBINED_NEW"]
dumper,ku=os.environ["NEW_DUMPER"],os.environ["KU_DIR"]
runid=os.environ.get("RUN_ID","default")
seeds=int(os.environ.get("SEEDS",12));batch=int(os.environ.get("BATCH",32))
def run(exe,dump,n,mode):
    return subprocess.run([exe,str(dump),str(n),mode],check=True,capture_output=True,text=True).stdout.splitlines()
def select(dump,force=False):
    selected={}
    for line in run(old,dump,1,"select_all" if force else "select"):
        if line.startswith("SELECT\t"):
            _,name,held,bare,slots=line.split("\t")
            if name in selected:raise RuntimeError("duplicate program")
            selected[name]=(held=="true",int(bare),int(slots))
    return selected
def machine(exe,dump,n,mode):
    result={}
    for line in run(exe,dump,n,mode):
        if line.startswith("NO_TREE\t"):raise RuntimeError("selected program became NO_TREE")
        if not line.startswith("MACHINE\t"):continue
        _,name,verdict,res=line.split("\t",3)
        m=re.fullmatch(r"ok (\d+) stop (\d+) changed (\d+) lost (\d+) bad (\[.*\]) (\d+)",res)
        if not m or verdict not in ("true","false") or name in result:raise RuntimeError(line)
        result[name]=(verdict=="true",m.groups(),line)
    return result
def clean(m):return int(m[3])==0 and int(m[5])==0
for path in map(pathlib.Path,sys.argv[1:]):
    with (lzma.open(path,"rt") if path.suffix==".xz" else path.open()) as f:
        corpus=f.read().split("### ")[1:]
    counts=dict(programs=0,selected=0,held=0,bare=0,each=0,bare_sites=0,each_slots=0,
        old_accept=0,new_accept=0,old_accept_new_reject=0,old_reject_new_accept=0,
        old_bad_lost=0,new_bad_lost=0,accepted_zero_ok=0,old_accept_new_reject_bad12=0,
        old_accept_new_reject_bad96=0,old_accept_new_reject_no_bad96=0)
    print("START",path.name,len(corpus),flush=True)
    for i in range(0,len(corpus),batch):
        source=[f"@{i+j} "+s for j,s in enumerate(corpus[i:i+batch])]
        probe=root/f"probe-{runid}.txt";dump=root/f"dump-{runid}.txt"
        filtered=root/f"filtered-{runid}.txt";probe.write_text("".join("### "+s for s in source));dump.unlink(missing_ok=True)
        subprocess.run([dumper,"dump"],cwd=ku,env={**os.environ,"PROBE":str(probe),"DUMP":str(dump)},capture_output=True,text=True,check=True)
        raw=dump.read_text().split("### ")[1:]
        if len(raw)!=len(source) or any(len(x.splitlines())<2 or x.splitlines()[1]=="! CRASH" for x in raw):
            raise RuntimeError("dump count/crash mismatch")
        eligible=select(dump,path.name=="holders-running-examples.txt")
        subset={a.splitlines()[0]:(a,b) for a,b in zip(source,raw) if a.splitlines()[0] in eligible}
        if set(subset)!=set(eligible):raise RuntimeError("selection mismatch")
        counts["programs"]+=len(source)
        if subset:
            filtered.write_text("".join("### "+b for a,b in subset.values()))
            with concurrent.futures.ThreadPoolExecutor(2) as ex:
                f=ex.submit(machine,old,filtered,seeds,"old")
                g=ex.submit(machine,new,filtered,seeds,"new")
                o,n=f.result(),g.result()
            if set(o)!=set(n) or set(o)!=set(subset):raise RuntimeError("machine result mismatch")
            for name,(src,entry) in subset.items():
                ov,om,ol=o[name];nv,nm,nl=n[name]
                held,bare,each=eligible[name]
                counts["selected"]+=1;counts["held"]+=held;counts["bare"]+=bare>0;counts["each"]+=each>0
                counts["bare_sites"]+=bare;counts["each_slots"]+=each
                counts["old_accept"]+=ov;counts["new_accept"]+=nv
                if ov and not clean(om) or nv and not clean(nm):
                    counts["old_bad_lost"]+=ov and not clean(om);counts["new_bad_lost"]+=nv and not clean(nm)
                    (root/f"failure-{runid}.txt").write_text(f"{path.name} {name}\n{ol}\n{nl}\n")
                    print("STOP accepted bad/lost",path.name,name,ol,nl,flush=True);sys.exit(1)
                counts["accepted_zero_ok"]+=nv and int(nm[0])==0
                if ov and not nv:
                    counts["old_accept_new_reject"]+=1
                    print("NEW_REJECTION",path.name,name,ol,nl,flush=True)
                    if not clean(nm):counts["old_accept_new_reject_bad12"]+=1
                    else:
                        one=root/f"recheck-{runid}.txt";one.write_text("### "+entry)
                        _,m96,l96=machine(new,one,96,"new")[name]
                        counts["old_accept_new_reject_bad96"]+=not clean(m96)
                        counts["old_accept_new_reject_no_bad96"]+=clean(m96)
                        print("RECHECK",path.name,name,l96,flush=True)
                if not ov and nv:
                    counts["old_reject_new_accept"]+=1
                    print("NEW_ACCEPTANCE",path.name,name,ol,nl,flush=True)
        print("progress",path.name,i+len(source),json.dumps(counts),flush=True)
    print("DONE",path.name,json.dumps(counts),flush=True)
