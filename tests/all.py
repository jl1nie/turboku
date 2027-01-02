#!/usr/bin/env python3
# all.py [-j JOBS] [-p K/N] [-o FOLDER] [NAME...]: all tests, as `cargo test --release` runs them, but in
# parts that do not depend on each other, several at once. Before a release; otherwise run what has
# to do with the change.
#   -j   how many parts at once: half of the cores when nothing is said, as many tests use
#        several threads themselves. They run with a low priority.
#   -p   only the K-th of N shares, for N machines. Together the shares are everything.
#   -o   where the output of each part goes (target/all)
#   NAME only these files of tests/, to try this script
# In the end as many tests must have passed as the programs list, by name. One that did not run counts
# as a mistake.
import json, os, re, subprocess, sys, threading, time
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
# These take the longest: each is a part of its own, and they begin first. If one is missing here, it
# only takes longer.
LONG = """compiles_itself what_is_too_large_is_told what_nests_is_right_or_told a_file_that_is_too_large_is_told
as_many_as_a_byte_counts ku_borrow_is_smaller_than_ku_parse a_large_function_before_many_others
no_way_to_an_element_goes_without_a_check outside_stops_and_inside_costs_nothing everything_is_checked
nothing_beyond_an_end programs_under_the_debugger what_the_spec_says all_there random_programs random_collections
random_chains random_flights random_ranges random_lives random_calls marks_of_arenas functions_from_before
answers indexes verdicts nodes_that_went arrays_that_went""".split()
args, only, jobs, share, out = sys.argv[1:], [], max(1, (os.cpu_count() or 2) // 2), (1, 1), "target/all"
while args:
    a = args.pop(0)
    if a == "-j": jobs = int(args.pop(0))
    elif a == "-p": share = tuple(int(n) for n in args.pop(0).split("/"))
    elif a == "-o": out = args.pop(0)
    elif a.startswith("-"): sys.exit("all.py [-j JOBS] [-p K/N] [-o FOLDER] [NAME...]")
    else: only.append(a)

begin = time.time()
r = subprocess.run(["cargo", "test", "--release", "--no-run", "--message-format=json"], stdout=subprocess.PIPE, text=True)
if r.returncode: sys.exit("the tests do not compile")
programs = {}
for l in r.stdout.splitlines():
    m = json.loads(l)
    if m.get("reason") == "compiler-artifact" and m["profile"]["test"] and m.get("executable"):
        kind = m["target"]["kind"][0]
        programs[m["target"]["name"] if kind == "test" else kind + "-" + m["target"]["name"]] = m["executable"]
if only: programs = {n: e for n, e in programs.items() if n in only}

def names(e, *more):
    t = subprocess.run([e, "--list", *more], stdout=subprocess.PIPE, text=True, check=True).stdout
    return re.findall(r"^(\S+): test$", t, re.M)
first, rest, want = [], [], []
for n, e in sorted(programs.items()):
    left = set(names(e, "--ignored"))
    all_ = [t for t in names(e) if t not in left]
    want += [(n, t) for t in all_]
    long_ = [t for t in LONG if t in all_]
    first += [(n, e, [t]) for t in long_]
    few = [t for t in all_ if t not in long_]
    k = max(1, len(few) // 12)
    rest += [(n, e, few[i::k]) for i in range(k) if few[i::k]]
first.sort(key=lambda p: LONG.index(p[2][0]))
parts = (first + rest)[share[0] - 1::share[1]]
want = {(n, t) for n, _, ts in parts for t in ts} if share[1] > 1 else set(want)

os.makedirs(out, exist_ok=True)
said, bad, lock, todo = [], [], threading.Lock(), list(enumerate(parts))
def work():
    while True:
        with lock:
            if not todo: return
            i, (n, e, ts) = todo.pop(0)
        t0 = time.time()
        name = f"{out}/{share[0]}-{i:02}-{n}.txt"
        with open(name, "w") as f:
            c = subprocess.run(["nice", e, "--exact", *ts], stdout=f, stderr=subprocess.STDOUT).returncode
        text = open(name).read()
        with lock:
            total = re.search(r"^test result: \w+\. (\d+) passed; (\d+) failed", text, re.M)
            whole = total and int(total[1]) + int(total[2]) == len(ts)
            fell = re.findall(r"^    (\S+)$", text[text.rfind("\nfailures:\n"):], re.M) if whole and int(total[2]) else []
            good = c == 0 and whole and not int(total[2])
            if whole and len(fell) == int(total[2]): said.extend((n, t) for t in ts if t not in fell)
            if not good: bad.append(name)
            print(f"{'ok    ' if good else 'FAILED'} {time.time() - t0:5.0f} s  {n}: {ts[0] if len(ts) == 1 else f'{len(ts)} tests'}", flush=True)
ws = [threading.Thread(target=work) for _ in range(jobs)]
for w in ws: w.start()
for w in ws: w.join()
missing = sorted(want - set(said))
print(f"{len(said)} of {len(want)} tests passed, {len(parts)} parts, {jobs} at once, {time.time() - begin:.0f} s" + (f", share {share[0]} of {share[1]}" if share[1] > 1 else ""))
if missing or len(said) != len(want):
    for n, t in missing: print(f"not passed: {n}: {t}")
    for b in bad: print(f"see {b}")
    sys.exit(1)
