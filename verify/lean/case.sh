# case.sh FILE NAME [functions]: one program, what the judge says of it, and its events
python3 - "$1" "$2" <<'P'
import sys
s=open(sys.argv[1]).read(); a,b=s.split('%%\n'); i=b.index('### '+sys.argv[2]+'\n'); j=b.find('\n### ',i+1)
open('/tmp/one_case.txt','w').write(a+'%%\n'+b[i:j+1 if j>0 else None]); print(b[i:j if j>0 else None])
P
bash ~/w/one/ju.sh /tmp/one_case.txt 1 0 12; cut -c1-240 /tmp/ju.out; [ -n "$3" ] && bash ~/w/one/ev.sh /tmp/ju.dump 0 "${@:3}" | cut -c1-190
