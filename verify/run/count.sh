#!/bin/bash
# count.sh FILE...: judge.py in parts (PART programs each, 2,500), one after another; FILE.j. A part that is done is not done again, so it can be stopped and started again
R=$(cd "$(dirname "$0")" && pwd); N=${PART:-2500}
for f in "$@"; do [ -f "$f.j" ] && { echo "$f is done"; continue; }
  case $f in *.xz) xz -dk "$f"; f=${f%.xz};; esac; [ -f "$f.j" ] && { echo "$f is done"; continue; }
  python3 - "$f" $N <<'P'
import sys,os
f,n=sys.argv[1],int(sys.argv[2]); c=open(f).read().split('### ')[1:]
for i in range(0,len(c),n):
    p=f'{f}.p{i//n:03d}'
    if not os.path.exists(p): open(p,'w').write(''.join('### '+x for x in c[i:i+n]))
P
  ok=1; for p in "$f".p???; do [ -f "$p.j" ] || python3 "$R/judge.py" "$p" || ok=0; echo "$p $(date +%H:%M)"; done
  [ $ok = 1 ] && cat "$f".p???.j > "$f.j" && rm -f "$f".p???*; python3 "$R/cnt.py" "$f.j"
done
