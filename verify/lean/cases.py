# cases.py TREE OUT : every case of the tree, the events and the types of the compiler, and what stands for it in the model.
# Stops if a case has no line here, or a line has no case any more.
import re,sys
T,OUT=sys.argv[1:3]
def variants(f,name):
    s=open(f'{T}/src/{f}').read(); i=re.search(r'enum '+name+r'\b[^{]*\{',s).end(); d=1; j=i
    while d: d+={'{':1,'}':-1}.get(s[j],0); j+=1
    b=re.sub(r'//.*','',s[i:j-1]); b=re.sub(r'#\[[^\]]*\]','',b); out=[]; d=0; w=''
    for c in b+',':
        if c in '({<[': d+=1
        if c in ')}>]': d-=1
        if c==',' and d==0:
            m=re.match(r'\s*(\w+)',w)
            if m: out.append(m.group(1))
            w=''
        else: w+=c
    return out
A,M,U='ある','まだ','外'
# case -> (the form in the model, state)
G=[('型（sema.rs の Ty）','sema.rs','Ty',{
 **{k:('num',A) for k in 'U8 I8 U16 I16 U32 I32 Usize Bool'.split()},
 'Void':('num。使う所はない',A),'Ptr':('num。follow は unsafe。コンパイラが作った隠れた物（for、chain）は ref',U),
 'Lent':('ref（&T は読むだけ、&mut T は書ける）',A),'Ref':('ref で、先はノードの物',A),'Arr':('tup。添字は誰も知らない数',A),
 'Slice':('ref と長さ。[]mut は書ける',A),'List':('list。長さが変わる',A),'Fn':('code',A),'Clo':('code と、外の変数の場所',A),
 'Struct':('tup。片付けのある物は own、印は mark',A),'Enum':('alt（番号と中身）',A),'Param':('型が決まった後の形だけを見る。決まる前は無い',A),'Var':('同じ。型が決まった後には無い',A)}),
('出来事（safe/trace.rs の Do）','safe/trace.rs','Do',{
 'Join':('join',A),'Either':('either',A),'Head':('head',A),'Out':('out',A),'Begin':('begin_',A),'Def':('def_',A),'Put':('put',A),'Swap':('swap',A),'Fill':('fill',A),
 'Look':('look',A),'Aim':('aim',A),'Tag':('tag',A),'Change':('change',A),'Open':('open_',A),'Call':('call',A),'Drop':('drop',A),'End':('end_',A),'Turn':('turn',A),'Fail':('fail',A),
 'Return':('ret',A),'Point':('point。片付けは出来事ごとの一覧 gone にある',A)}),
('値の元（Part）','safe/trace.rs','Part',{'Take':('take（写す、または渡す）',A),'Lend':('lend',A),'Uses':('clo の場所の一覧',A),'New':('new',A),'Code':('fn、clo',A)}),
('場所の1歩（Step）','safe/trace.rs','Step',{'Part':('part',A),'Elem':('elem',A),'To':('to',A),'In':('in_',A)}),
('場所の元（Root）','safe/trace.rs','Root',{'Var':('var。外の変数も同じ',A),'Global':('glob',A)}),
('呼ぶ相手（Who）','safe/trace.rs','Who',{'Fn':('fn',A),'Value':('val',A)}),
('貸し方（ast.rs の Lend）','ast.rs','Lend',{'No':('take で渡す',A),'Read':('lend、読むだけ',A),'Write':('lend、書ける',A)}),
('式（sema.rs の TEK）','sema.rs','TEK',{
 'Int':('num',A),'Local':('場所',A),'Global':('場所',A),'Str':('text（消えない物への ref）',A),'Deref':('場所の to',A),'Index':('場所の elem と look',A),'Field':('場所の part',A),
 'Bin':('look 2つ。&& と || は道が分かれて either',A),'Un':('look',A),'Cast':('中身のまま。ポインタから参照へは new',A),'Call':('call',A),'Addr':('lend',A),'Make':('def_ の tup か alt',A),'Replace':('swap',A),
 'Func':('fn',A),'CallP':('call の val',A),'Closure':('clo',A),'Plain':('中身のまま',A),'At':('検査の後にしか無い',A),'Is':('検査の後にしか無い',A),'Do':('先に文の出来事',A),
 'Slice':('ref と長さ',A),'Half':('slice の先か長さ',A),'Empty':('list の空',A),'Panic':('look、そこで終わり',A),'Check':('look 2つ。はずれたら止まる',A),'Show':('look と、書く先の look',A)}),
('文（sema.rs の TS）','sema.rs','TS',{
 'Update':('look と put',A),'Init':('begin_ と def_。ノードなら fill',A),'Set':('put。リストの長さなら change',A),'Expr':('drop',A),'If':('道が分かれて join',A),'While':('head、turn、out',A),'Loop':('head、turn、out',A),
 'Steps':('head、turn、out',A),'For':('head、def_、turn、out',A),'Each':('lend、head、def_、turn、out',A),'Match':('道が分かれて join',A),'MatchE':('tag、open_、join',A),'Break':('turn、out への道',A),
 'Continue':('turn、head への道',A),'Return':('ret',A),'Take':('open_（構造体をばらす）',A),'Never':('先が無い',A),'Fail':('fail',A),'Decl':('begin_',A),'End':('end_',A),'Point':('point',A)}),
('変数の種類（sema.rs の Kind）','sema.rs','Kind',{'Named':('同じ変数。判定だけが見る',A),'Walks':('同じ',A),'Kept':('同じ',A),'Made':('同じ',A)}),
('書いた式（ast.rs の EK）','ast.rs','EK',{
 **{k:('同じ名前の TEK',A) for k in 'Int Str Un Bin Call Index Slice Field Deref CallP Closure Addr Unsafe'.split()},
 'Bool':('Int',A),'Name':('Local、Global、Func、定数',A),'Print':('Show',A),'Try':('MatchE と Return',A),'AddrMut':('誤りになる',A),'Ref':('open_ の lend',A),'Mut':('open_ の take',A),'As':('Cast',A),
 'New':('Cast と Init（new と fill）',A),'SizeOf':('Int',A),'Variant':('Make',A),'Range':('For、Steps',A),'Let':('MatchE と Fail',A),'Stmt':('Do',A),'List':('グローバルの初めの値、Empty',A)}),
('書いた文（ast.rs の SK）','ast.rs','SK',{
 'Var':('Decl、Init',A),'Take':('Take',A),'LetElse':('MatchE',A),'Assign':('Set、Update',A),'Expr':('Expr',A),'If':('If',A),'While':('While',A),'Loop':('Loop',A),'For':('For',A),'Each':('Each',A),
 'Chain':('Steps（chain.rs が普通の文に直す）',A),'Match':('Match、MatchE',A),'Break':('Break',A),'Continue':('Continue',A),'Return':('Return',A),'Block':('End までの文',A),'Unsafe':('中の文',A)}),
('書いた型（ast.rs の TK）','ast.rs','TK',{'Name':('Ty',A),'Gen':('型を入れた後の Ty',A),'Ptr':('Ptr',U),'Lent':('Lent',A),'Ref':('Ref',A),'Arr':('Arr',A),'Slice':('Slice',A),'List':('List',A),'Fn':('Fn、Clo',A)}),
('ファイルの物（ast.rs の Item）','ast.rs','Item',{'Func':('Fun。extern fn は中が見えない: unsafe の約束',A),'Global':('グローバルの物と初めの値',A),'Const':('Int',A),'Struct':('Ty::Struct。drop の関数は own の番号',A),'Enum':('Ty::Enum',A)}),
('片付け（safe/own.rs の Act）','safe/own.rs','Act',{'Drop':('gone',A),'Flag':('持っているかどうかを値が覚えている。旗は要らない',A),'DropIf':('gone の「あれば」',A)})]
# chapters of LANGUAGE.md -> what says it
C={'2':'例','3':'型の表','4':'型が決まった後の形を見る','5':'文の表','6':'Enum、MatchE、open_','7':'式の表','9':'Lend、call','13':'own、take の渡す方、gone','14':'code、call の val','15':'num',
 '16':'1つのプログラムにしてから見る。見える範囲は、判定の前に決まる','18':'ref、list、Each、Steps','19':'普通の関数','20':'main は呼ばれる関数。extern は unsafe の約束','21':'tup','23':'MatchE と Return','24':'Show',
 '25':'num。値は見ない','26':'lend と、判定の loans','27':'elem の長さの検査','28':'new、fill、mark'}
s=open(f'{T}/LANGUAGE.md').read(); ch=re.findall(r'^## (\d+)\. (.*)$',s,re.M)
sub={}; cur=None
for l in s.split('\n'):
    m=re.match(r'## (\d+)\.',l); cur=m.group(1) if m else cur
    if l.startswith('### ') and cur: sub.setdefault(cur,[]).append(l[4:])
import os,json
CNT=json.load(open(os.environ['COUNT'])) if 'COUNT' in os.environ else None
def rule(name,x):
    if name in('TEK','TS') and x in('At','Is','Point'): return 'ある（ここには無い、という規則）'
    if name in('TEK','TS','Ty','Kind'): return 'ある'
    if name in('Item','TK'): return 'ある'
    if name=='Lend': return 'ある'
    if name in('EK','SK'): return 'まだ（型の付いた木の側で見る）'
    return '—'
o=['# 言語の場合の一覧と、1つのモデルでの形','',f'`cases.py` がソースから作った表。場合が増えると、行が無いと言って止まる。もとにした版: {sys.argv[3] if len(sys.argv)>3 else "?"}','',
'「形」は、モデルの定義（Base.lean）に形があるか。**証明した、という意味ではない。**','','- **型の規則**: Types.lean か Declare.lean が、その場合を1つずつ見るか。','- **通した数**: 型の規則に通したプログラムの中に、その場合が何回あったか。0 は、一度も通っていない。','- **判定** と **証明** は、1つのモデルでは、まだどの場合にもない。前の小さなモデルの証明は、ここに数えない。','','- **写していない所**: 関数の中で、書いた式と文を、型の付いた木へ直す所（sema.rs と chain.rs の約5,000行）は、Leanに写していない。直した後の木を、型の規則で確かめる。','- **ある**: 形がある。','- **まだ**: 無い。','- **外**: `unsafe` で、書いた人の責任。境目の条件は下にある。','']
n={A:0,M:0,U:0}; bad=[]
for title,f,name,m in G:
    v=variants(f,name)
    bad+=[f'{name}::{x} has no line' for x in v if x not in m]+[f'{name}::{x} is not there any more' for x in m if x not in v]
    o+=[f'## {title}','','| 場合 | モデルの形 | 形 | 型の規則 | 通した数 | 判定 | 証明 |','|---|---|---|---|---|---|---|']
    for x in v:
        a,b=m.get(x,('?',M)); n[b]+=1; o.append(f'| `{x}` | {a} | {b} | {rule(name,x)} | {CNT.get(name+"::"+x,0) if CNT and name in ("TEK","TS","Ty","Kind","EK","SK","TK","Item") else "—"} | まだ | まだ |')
    o.append('')
o+=['## 文書の章（LANGUAGE.md）','','| 章 | 見る所 |','|---|---|']
for k,t in ch:
    if k not in C: bad.append(f'chapter {k} has no line')
    o.append(f'| {k}. {t} | {C.get(k,"?")} |')
if bad: print('\n'.join(bad)); sys.exit(1)
o+=['']
open(OUT,'w').write('\n'.join(o)); print(n,'chapters',len(ch))
# the constructors of Ku/Syntax.lean are the cases of ast.rs
def lean(f,name):
    s=open(f).read(); i=re.search(r'^(?:mutual\n(?:/--.*?-/\n)?)?inductive '+name+r'\b',s,re.M|re.S); i=re.search(r'^inductive '+name+r'\b.*$',s,re.M).end() if not re.search(r'^inductive '+name+r'\b.*\|',s,re.M) else re.search(r'^inductive '+name+r'\b',s,re.M).end()
    j=re.search(r'^(inductive|structure|end|instance|/--|  deriving)',s[i:],re.M).start()+i
    b=re.sub(r'/--.*?-/','',s[i:j],flags=re.S); return re.findall(r'\|\s*(\w+)',b)
import os
bad=[]; n={}
D=os.path.expanduser(os.environ.get('KULEAN','~/w/lean/Ku'))
for tree,rs,names in [('Syntax','ast.rs','BinOp UnOp Lend Pat TK EK SK Item'),('Typed','sema.rs','Ty TEK TS Kind')]:
    n[tree]=0
    for name in names.split():
        a=[x[0].lower()+x[1:] for x in variants(rs,name)]; b=[x.rstrip('_') for x in lean(D+'/'+tree+'.lean',name)]; n[tree]+=len(a)
        if a!=b: bad.append((name,[x for x in a if x not in b],[x for x in b if x not in a]))
print('cases:',n,'differences:',bad or 0)
t=open(D+'/Types.lean').read(); r=sorted(set(re.findall(r'"([TDVWEASF]\d+) ',t)),key=lambda x:(x[0],int(x[1:])))
print('rules of types:',len(r),{k:len([x for x in r if x[0]==k]) for k in 'TDVWEASF'})
if bad: sys.exit(1)
