#!/usr/bin/env python3
"""m68k.py PROGRAMS: the same as ku-version, but by the compiler written in ku on the m68k, in QEMU.
KIT: the folder that `ku --target netbsd kit FOLDER` has made. KU68K: the program ku68k. For example:
  KIT=/tmp/kit KU68K=target/release/ku68k KU=./m68k.py ./check.py"""
import os, sys, re, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
KIT, KU68K = os.environ['KIT'], os.path.abspath(os.environ['KU68K'])
def run(d, *a):
    r = subprocess.run([KU68K, '-t', '30', '-r', d, *a], capture_output=True)
    return r.returncode, (r.stdout + r.stderr).decode('latin1')
def one(c):
    name, src = c.split('\n', 1)
    to = src.replace(' Told[Many] = n\n Many += 1\n', " con.putn(u16(n))\n con.putc(' ')\n")
    d = tempfile.mkdtemp(prefix='ku-fuzz68-')
    try:
        os.mkdir(d + '/lib')
        for f in os.listdir(KIT):
            if os.path.isfile(f'{KIT}/{f}'): os.link(f'{KIT}/{f}', f'{d}/{f}')
        for f in os.listdir(KIT + '/lib'): os.link(f'{KIT}/lib/{f}', f'{d}/lib/{f}')
        with open(d + '/main.ku', 'w', encoding='latin1') as o: o.write(src if to == src else 'use con\n' + to)
        n, said = run(d, '/ku', '-L', '.', '-o', 'out', 'main.ku')
        if n:
            said = '\n'.join(l for l in said.strip().split('\n') if not re.match(r'\d+ bytes of .*free$|\d+ bytes were free$', l))
            return name, said if n == 1 else f'CRASH {n}: {said}', '-'
        n, said = run(d, '/out')
        return name, 'takes', 'stop' if n == 255 else ('done ' + said.strip()).strip() if n == 0 else f'CRASH {n} {said}'
    finally: shutil.rmtree(d)
with open(sys.argv[1], encoding='latin1') as f: cases = f.read().split('### ')[1:]
with ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as p:
    for n, v, r in p.map(one, cases): print(f"{n}\t{v}\t{r}".replace('\n', ' | '))
