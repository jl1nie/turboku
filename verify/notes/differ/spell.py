import sys
# spell.py NAME...: the examples of one/NAME.txt (with _@) as programs of their own: cmpset/NAME.txt
for n in sys.argv[1:]:
    t=open(f'verify/lean/{n}.txt').read(); pre,t=t.split('%%\n') if '%%\n' in t else ('',t)
    pre='\n'.join(l for l in pre.split('\n') if l.startswith('use'))+'\n'; o=''
    for i,c in enumerate(t.split('### ')[1:]):
        a,b=c.split('\n',1); o+=f'### {a}\n'+pre+b.replace('_@',f'_{i}').replace(f't_{i}(c9: bool)','main()')
    open(f'cmpset/{n}.txt','w').write(o)
