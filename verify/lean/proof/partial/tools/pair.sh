# pair.sh OUT FILES: dumps, both judges (pf, pf3) with no machine, what differs (lines of a program sorted)
cd $HOME/w; O=$1; shift; D=/tmp/pair; rm -rf $D; mkdir -p $D
cat "$@" 2>/dev/null >/dev/null; ./cmp/t-dmp/release/verd-dmp "$@" > $D/all
python3 - $D ${CH:-150} <<'P'
import sys
D,n=sys.argv[1],int(sys.argv[2]); c=open(D+'/all',errors='replace').read().split('### ')[1:]
for k in range(0,len(c),n): open(f'{D}/p{k//n:05}','w').write(''.join('### '+x for x in c[k:k+n]))
P
rm $D/all
for d in ${A:-pf} ${B:-pf3}; do s=$(date +%s); ls $D/p????? | xargs -P4 -I{} sh -c "timeout 500 $HOME/w/$d/bin/judge {} 1 ${AT:-0} 0 > {}.$d 2>&1 || echo TIME {}"; echo "$d $(($(date +%s)-s))s"; done
python3 - $D ${A:-pf} ${B:-pf3} $O <<'P'
import sys,glob
D,a,b,o=sys.argv[1:]
def rd(d):
    r=[]
    for f in sorted(glob.glob(f'{D}/p?????.{d}')):
        for l in open(f,errors='replace'):
            l=l.rstrip('\n')
            if l.startswith('  ') and r: r[-1].append(l)
            else: r.append([l])
    return r
x,y=rd(a),rd(b); n=v=0
with open(o,'w') as f:
    for p,q in zip(x,y):
        if p[0]!=q[0] and p[0].split('\t')[:3]!=q[0].split('\t')[:3]: v+=1
        if [p[0]]+sorted(p[1:])!=[q[0]]+sorted(q[1:]): n+=1; f.write('\n'.join(['-']+p+['+']+q)+'\n')
print(len(x),len(y),'programs; verdict differs',v,'; anything differs',n)
P
rm -rf $D
