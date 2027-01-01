# Cuts the text of Judge.calls into the parts of Ku/GCallParts.lean. Run it again when calls changes; Lean then checks that the parts are the whole.
import os,re
K=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../Ku/')
L=open(K+'Judge.lean').read().split('\n')
i=next(n for n,l in enumerate(L) if l.startswith('def calls (k : Nat)'))
j=next(n for n in range(i+1,len(L)) if L[n].startswith('/--'))
b=L[i:j]
def at(s): 
    r=[n for n,l in enumerate(b) if l.startswith(s)]; assert len(r)>=1,s; return r[0]
cu=at('  caught'); u0=at('  let used ←'); w0=at('  for (l, e) in s.inner do'); w1=at('  let src (l : Loc)')
use=b[u0:w0]; wr=b[w0:w1]
R0=at('  let mut rooms'); one=at('  let one (ar'); cls=at('  classes (made'); since=at('  let since'); st=at('  for (l, m) in s.stores'); ag=at('  for (l, ar) in made do'); pa=at('  for l in s.past'); mk=at('  let mut marks : List Nat'); an=at('  if s.anew'); la=at('  if !s.last'); lv=at('  if known then\n') if 0 else next(n for n,l in enumerate(b) if l=='  if known then'); ca=[n for n,l in enumerate(b) if l=='  caught'][1]; ca0=ca-1
src=b[w1:R0]; ones=b[one:cls]; sinces=b[since:st]
P='(c : Cx) (s : Sum) (g : FunI) (args : List (Nat × Got)) (known : Bool) (lost : Loc → Bool) (as_ : Loan → J (List Loan))'
A='c s g args known lost as_'
def fix(t): return '\n'.join(t).replace('!skip ·','!lost ·').replace('!skip ','!lost ').replace('skip ','lost ')
def part(doc,name,extra,ty,t,end=''): return '/-- %s -/\ndef %s %s%s : J %s := do\n%s%s\n'%(doc,name,P,extra,ty,fix(t),end)
M=' (made : List (Option Loc × List Arena))'
out='''import Ku.GPlaces
/-! # G 4: what `calls` does, in parts

The same steps in the same order as `Judge.calls` (`calls_split`); each part has a name here, so that something can be proven of each. The text is
that of `calls`, cut by a script. -/
namespace Ku.G
open Ku.Base Ku.Judge
set_option linter.unusedVariables false
'''
outerL=b[at('  let outer (l : Loc)')]; toldL=b[at('  let told :=')]
out+=part('What it uses: nothing there is changed by another name, all is there, and is looked at.','callUse',' (via : List Loan)','(List (Loc × List Loan) × Option (List Loc))',[outerL,toldL]+use,'\n  return (used, busy)')
out+=part('What it writes.','callWrite',' (busy : Option (List Loc))','Unit',wr)
H=src+ones+sinces
AL=' c s g args known lost as_'
parts=[ # doc, name, extra params, extra args, type, body, returned names
 ('(H) The nodes that it makes, and of which arenas.','callMade','','','(List (Option Loc × List Arena))',H[:0]+b[R0:cls+1],'made',b[R0:]),
 ('What it puts into places of others.','callStore','','','Unit',src+b[st:ag],'',src+ones+sinces+b[st:]),
 ('(H) How old the nodes are that it puts there.','callAge',M,' made','Unit',H+b[ag:pa],'',H+b[ag:]),
 ('(H) What it uses after an arena began again.','callPast','','','Unit',b[pa:an],'',H+b[pa:]),
 ('(H) An arena begins again.','callAnew','','','Unit',b[an:la],'',H+b[an:]),
 ('(H) The arena that gave memory last.','callLast','','','Unit',b[la:mk],'',H+b[la:]),
 ('(H) Marks.','callMarks',' (used : List (Loc × List Loan))'+M,' used made','(List Nat)',H+b[mk:lv-1],'marks',H+b[mk:]),
 ('(H) What it left behind.','callLeft','','','Unit',b[lv:ca0],'',H+['  let mut marks := marks']+b[lv:]),
]
rx=' (used : List (Loc × List Loan)) (caught : J Unit)'
RA=' used caught'
for n,(doc,name,ex,ea,ty,body,ret,_) in enumerate(parts): out+=part(doc,name,ex,ty,body,'\n  return '+ret if ret else '')
out+=part('What comes back.','callRes',M+' (marks : List Nat)','Got',src+ones+b[since:at('  -- The node that this argument')]+['  let mut marks := marks']+b[ca+1:])
have=[]
for n,(doc,name,ex,ea,ty,body,ret,tail) in enumerate(parts):
    hp=''.join({'made':M,'marks':' (marks : List Nat)'}[h] for h in have); ha=''.join(' '+h for h in have)
    out+=part('From there on.','callFrom%d'%n,rx+hp,'Got',(src if n==0 else [])+tail)
    if ret: have.append(ret)
    parts[n]+=(ha,)
hp=M+' (marks : List Nat)'
thm=''
have=[]
for n,(doc,name,ex,ea,ty,body,ret,tail,ha) in enumerate(parts):
    hv=''.join({'made':M,'marks':' (marks : List Nat)'}[h] for h in have)
    if ret: have.append(ret)
    nxt='callFrom%d%s%s%s'%(n+1,AL,RA,''.join(' '+h for h in have)) if n+1<len(parts) else '(caught >>= fun _ => callRes%s made marks)'%AL
    thm+='theorem from_%d %s%s%s : callFrom%d%s%s%s = (%s%s%s >>= fun %s => %s) := by\n  %s\n'%(n,P,rx,hv,n,AL,RA,ha,name,AL,ea,ret or '_',nxt,{2:'funext c0 w; unfold callFrom2 callAge callFrom3; cases s.olds.isEmpty <;> rfl',4:'funext c0 w; unfold callFrom4 callAnew callFrom5; cases s.anew <;> rfl',5:'funext c0 w; unfold callFrom5 callLast callFrom6; cases s.last.isEmpty <;> rfl'}.get(n,'funext c0 w; cases known <;> rfl'))
out+=thm
out+='''
def callLost (known : Bool) (g : FunI) (l : Loc) : Bool := !known && match l with | .out x _ => g.params.contains x | _ => false
def callAs (args : List (Nat × Got)) (via : List Loan) (known : Bool) (g : FunI) (l : Loan) : J (List Loan) := if callLost known g l.loc then pure [] else seenAs args via l
def callCaught (k : Nat) (g : FunI) (via : List Loan) : J Unit := 
%s
theorem calls_split (k : Nat) (args : List (Nat × Got)) (known : Bool) (via : List Loan) : calls k args known via = (do
    let c ← read
    modify fun w => { w with asked := un w.asked [k] }
    let s := c.t.sums.getD k {}
    let g := c.fs.getD k default
    let lost := callLost known g
    let as_ := callAs args via known g
    if g.evs.isEmpty && g.prim == .no then err s!"no tree of {g.name}"
    callCaught k g via
    let (used, busy) ← callUse %s via
    callWrite %s busy
    callFrom0 %s used (callCaught k g via)) := by
  funext c w
  cases known <;> rfl
/-- **All parts in their order.** -/
theorem calls_parts (k : Nat) (args : List (Nat × Got)) (known : Bool) (via : List Loan) : calls k args known via = (do
    let c ← read
    modify fun w => { w with asked := un w.asked [k] }
    let s := c.t.sums.getD k {}
    let g := c.fs.getD k default
    let lost := callLost known g
    let as_ := callAs args via known g
    if g.evs.isEmpty && g.prim == .no then err s!"no tree of {g.name}"
    callCaught k g via
    let (used, busy) ← callUse %s via
    callWrite %s busy
    let made ← callMade %s
    callStore %s
    callAge %s made
    callPast %s
    callAnew %s
    callLast %s
    let marks ← callMarks %s used made
    callLeft %s
    callCaught k g via
    callRes %s made marks) := by
  rw [calls_split]
  simp only [from_0, from_1, from_2, from_3, from_4, from_5, from_6, from_7]
#print axioms calls_parts
end Ku.G
'''%('\n'.join([b[at('  let caught : J Unit')].replace('  let caught : J Unit := ','  ')]+b[at('  let caught : J Unit')+1:cu]),A,A,A,A,A,A,A,A,A,A,A,A,A,A)
open(K+'GCallParts.lean','w').write(out)
