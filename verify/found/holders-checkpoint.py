from pathlib import Path
import json,sys
root=Path(sys.argv[1]); old=Path(sys.argv[2]) if len(sys.argv)>2 else None
checkpoint=json.loads(old.read_text()) if old and old.exists() else {'groups':{}}
current={}
for p in sorted(root.glob('*.log')):
    index={}
    for line in p.read_text().splitlines():
        if line.startswith('START '):
            _,name,total,start=line.split();index[name]=(int(total),int(start));continue
        if line.startswith('progress '):
            _,name,end,counts=line.split(' ',3);total,start=index[name];end=int(end)
        elif line.startswith('DONE '):
            _,name,counts=line.split(' ',2);total,start=index[name];end=total
        else:continue
        try:c=json.loads(counts)
        except json.JSONDecodeError:continue
        assert c['programs']==end-start, (name,end,start,c['programs'])
        current[name]={'end':end,'start':start,'total':total,'counts':c,'log':p.name}
for name, row in current.items():
    prev=checkpoint['groups'].get(name)
    if prev:
        assert prev['end']==row['start'], (name,prev['end'],row['start'])
        row['counts']={k:v+prev['counts'].get(k,0) for k,v in row['counts'].items()}
    checkpoint['groups'][name]=row
checkpoint['summary']={k:sum(row['counts'].get(k,0) for row in checkpoint['groups'].values()) for k in next(iter(checkpoint['groups'].values()))['counts']} if checkpoint['groups'] else {}
checkpoint['judge']='5c7bbf078ff0de70db6fd08df9999ec6582b028b';checkpoint['compared_to']='f20c3a2';checkpoint['expected']=186220;checkpoint['stop']=(root/'STOP').exists();print(json.dumps(checkpoint,ensure_ascii=False,indent=2))
