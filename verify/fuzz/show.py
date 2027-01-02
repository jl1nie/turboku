"""show.py FILE EXAMPLE: the program, and what was said of it."""
import sys
f, n = sys.argv[1:3]
for c in open(f + '.ku').read().split('### ')[1:]:
    if c.split('\n', 1)[0] == n: print(c)
for l in open(f + '.say'):
    if l.split('\t')[0] == n: print(l.rstrip().replace('\t', '\n  '))
