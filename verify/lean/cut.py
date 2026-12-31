import sys
f=sys.argv[1]; c=open(f).read().split('### ')[1:]
for k in range(0,len(c),12): open(f'{f}.{k//12:04}','w').write(''.join('### '+x for x in c[k:k+12]))
