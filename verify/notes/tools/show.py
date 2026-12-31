import sys
# show.py PATTERN-of-kind PATTERN-in-old-or-new COUNT [c n]
kind,pat,cnt=sys.argv[1],sys.argv[2],int(sys.argv[3]); dirs=sys.argv[4:] or ['n']
rows=[l.rstrip('\n').split('\t') for l in open('diff',errors='replace')]
rows=[r for r in rows if r[0]==kind and (pat in r[2] or pat in r[3])]
st=max(1,len(rows)//cnt); seen={}
for r in rows[::st][:cnt]:
    f,n=r[1].split(':',1)
    print('\n#####',r[1],'\n  OLD',r[2][:170],'\n  NEW',r[3][:170])
    for d in dirs:
        t=open(f'{d}/{f}').read(); pre,_,q=t.partition('%%\n')
        if not _: pre,q='',t
        for x in ('\n'+q).split('\n### ')[1:]:
            if x.split('\n',1)[0]==n: print('--',d); print((pre if d=='n' else '')+x.split('\n',1)[1])
