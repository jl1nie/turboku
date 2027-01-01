"""Merge completed, same-corpus audit summaries; affected old Mean
runs are replaced, not added. Inputs: JSON maps group filename -> DONE counts.
The caller extracts only verified completed groups. Never finalize partial runs."""
import json,sys
from pathlib import Path
old=json.loads(Path(sys.argv[1]).read_text());new=json.loads(Path(sys.argv[2]).read_text())
assert old.keys()==new.keys(), (set(old)-set(new),set(new)-set(old))
rows={}; totals={}
for name,a in old.items():
 b=new[name]
 assert a['programs']==b['programs']==b['selected']+b['unaffected'],name
 assert a['accept_bad']==a['accept_lost']==b['accept_bad']==b['accept_lost']==0, name
 assert b['old_accepted']+b['old_rejected']+b['no_tree']==b['selected'],name
 assert b['new_accepted']+b['new_rejected']+b['no_tree']==b['selected'],name
 assert b['old_accepted']<=a['new_accepted'] and b['old_rejected']<=a['new_rejected'] and b['no_tree']<=a['no_tree'],name
 assert b['old_accepted_zero_ok']<=a['accepted_zero_ok'],name
 r={'programs':a['programs'],'old_mean_unaffected':b['unaffected'],'new_mean_selected':b['selected'],
    'compiler_accepted':a['compiler_accepted'],
    'accepted':a['new_accepted']-b['old_accepted']+b['new_accepted'],
    'rejected':a['new_rejected']-b['old_rejected']+b['new_rejected'],
    'no_tree':a['no_tree'],'accepted_zero_ok':a['accepted_zero_ok']-b['old_accepted_zero_ok']+b['accepted_zero_ok'],
    'accept_bad':0,'accept_lost':0}
 for k in ('old_accept_new_reject','old_reject_new_accept','old_accept_new_reject_empty12','old_accept_new_reject_empty96','old_accept_new_reject_no_empty96','old_accept_new_reject_other_bad12','old_accept_new_reject_no_bad12'):r[k]=b[k]
 assert r['accepted']+r['rejected']+r['no_tree']==r['programs'],name
 assert r['old_accept_new_reject']==r['old_accept_new_reject_empty12']+r['old_accept_new_reject_empty96']+r['old_accept_new_reject_no_empty96'],name
 rows[name]=r
 for k,v in r.items():totals[k]=totals.get(k,0)+v
assert totals['programs']==189720, totals['programs']
assert totals['old_mean_unaffected']+totals['new_mean_selected']==totals['programs']
print(json.dumps({'groups':rows,'totals':totals,'judge':'5c7bbf0','selected_mean':'bdbe94b','unaffected_mean':'5c7bbf0','seeds':12},indent=2))
