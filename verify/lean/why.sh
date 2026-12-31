# why.sh DUMP: where something goes into a node that may be old, without the calls that only pass it on
cd ~/w/lean; bin/judge $1 1 t | grep 'note' | sed 's/^ *//' | grep -v ' puts ' | sed 's/^\([^:]*\):.*#\([0-9]*\)$/\1 \2/' | sort -u > /tmp/why.l
bash ~/w/one/ev.sh $1 0 $(cut -d' ' -f1 /tmp/why.l | sed 's/\.[0-9]*$//' | sort -u) | tr -s ' ' > /tmp/why.ev
python3 - <<'P'
import re
E={};N={};cur=None
for l in open('/tmp/why.ev'):
    if l.startswith('== '):
        m=re.match(r'== (\S+)\.(\d+) (.*)',l); cur=m[1]+('' if m[2]=='0' else '.'+m[2]); E[cur]={}; N[cur]=dict((int(a),b) for a,b in re.findall(r'\((\d+), \(([^,]*),',m[3])); continue
    m=re.match(r'(\d+) (.*)',l)
    if m: E[cur][int(m[1])]=m[2]
for l in open('/tmp/why.l'):
    f,n=l.split(); e=E.get(f,{}).get(int(n),'?')
    if e.startswith('Do.call'): continue
    print(f,n,re.sub(r'«(\d+)',lambda m:'«'+N[f].get(int(m[1]),m[1]),e)[:150])
P
