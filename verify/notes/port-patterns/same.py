#!/usr/bin/env python3
# Trial of the first test: functions by name, enums by their variants, and which variants each function names.
# same.py RUST_FOLDER KU_FOLDER [file ...]   (owner.ku stands for own.rs: `own` is a word of ku)
import re, sys, glob, os
def strip(s, rust):
    s = re.sub(r'//[^\n]*', '', s); s = re.sub(r'"(\\.|[^"\\])*"', '""', s)
    return re.sub(r"'(\\.|[^'\\])'", "0", s)
def body(s, i):
    j = s.index('{', i); d = 0
    for k in range(j, len(s)):
        d += (s[k] == '{') - (s[k] == '}')
        if d == 0: return s[j + 1:k], k
def enums(s, rust):
    out = {}
    for m in re.finditer(r'\benum (\w+)', s):
        b, _ = body(s, m.end()); b = re.sub(r'#\[[^\]]*\]', '', b); d = 0; flat = ''
        for c in b:
            if c in '({': d += 1
            if d == 0: flat += c
            if c in ')}': d -= 1
        names = [w.strip() for w in re.split(r'[,\n]', flat) if w.strip() and ':' not in w]
        out[m[1]] = [n for n in names if re.match(r'^[A-Z]\w*$', n)]
    return out
def fns(s):
    return {m[1]: body(s, m.end())[0] for m in re.finditer(r'\bfn (\w+)\s*(?:<[^>]*>)?\s*\(', s) if '{' in s[m.end():]}
def main():
    r, k = sys.argv[1:3]; only = sys.argv[3:]; bad = 0
    for p in sorted(glob.glob(r + '/*.rs')):
        n = os.path.basename(p)[:-3]
        if n == 'mod' or only and n not in only: continue
        q = f'{k}/{"owner" if n == "own" else n}.ku'
        a = strip(open(p).read(), True); ea, fa = enums(a, True), fns(a)
        if not os.path.exists(q): print(f'{n}: no {q}; {len(fa)} functions'); bad += 1; continue
        b = strip(open(q).read(), False); eb, fb = enums(b, False), fns(b)
        for e in ea:
            if e in eb and ea[e] != eb[e]: print(f'{n}: enum {e}: only Rust {[x for x in ea[e] if x not in eb[e]]}, only ku {[x for x in eb[e] if x not in ea[e]]}'); bad += 1
        for f in sorted(set(fa) ^ set(fb)): print(f'{n}: fn {f}: only {"Rust" if f in fa else "ku"}'); bad += 1
        for f in set(fa) & set(fb):
            for e in ea:
                x = {v for v in ea[e] if re.search(rf'\b{e}::{v}\b', fa[f])}; y = {v for v in eb.get(e, []) if re.search(rf'\b{v}\b', fb[f])}
                if x != y: print(f'{n}: fn {f}: {e}: {sorted(x ^ y)}'); bad += 1
    sys.exit(bad > 0)
main()
