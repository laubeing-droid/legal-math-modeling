"""Replay the pinned Actions audit. No build, new proof, or release claim."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json, subprocess, re, sys, gzip

D = Path(__file__).resolve().parent
root = D.parents[2]
rev = 'bcee3977508b1dee1406c60a9d10ec7a330d807a'
audit = 'proofs/lean/juris_lean/JurisLean/'
def git(*args):
    return subprocess.check_output(['git','-C',str(root),*args])
def file(path):
    return git('show',rev+':'+path).decode('utf8')

# These five references are shortened by explicit open at 316,320,323.
# Every other name, including unqualified global declarations, is literal.
opens = {'FiniteMonotoneSystem':['exists_fixpoint_le_card','fixed_at_card'],
         'DungAAF':['grounded_is_least_fixed_point'],
         'HornSystem':['horn_completeness','horn_result_unique_least_fixed_point']}

def names(source):
    active=set()
    s=re.sub(r'/-.*?-/','',source,flags=re.S)  # pinned source, non-nested headers only
    if '/-' in s or '-/' in s: raise ValueError('unsupported comment structure')
    for i in s.splitlines():
        line=i.split('--',1)[0].strip()
        if line.startswith('open '): active.add(line[5:])
        if line.startswith('#print axioms '):
            name=line[14:].strip()
            if not name or len(name.split())!=1:raise ValueError(line)
            for ns,short in opens.items():
                if name in short:
                    if ns not in active:raise ValueError('short name without open')
                    name=ns+'.'+name
            yield name

entry=re.compile(r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)[ \t]*$",re.M)
def match(plan,log,excluded=()):
    obs=entry.findall(log)
    count=Counter(n for n,_ in obs)
    seen={}
    for name,ax in obs:
        seen.setdefault(name,set()).add(tuple(a.strip() for a in ax.split(',') if a.strip()))
    expected=set(plan)
    independent=set(excluded)
    bad=sorted(n for n,sets in seen.items() if any(set(s)-{'propext','Classical.choice','Quot.sound'} for s in sets))
    result=dict(planned=len(plan),observed=len(obs),hits=len(expected & set(count)),
        missing=sorted(expected-set(count)),unexpected=sorted(set(count)-expected-independent),
        excluded=sorted(independent),overlap=sorted(expected & independent),
        planDuplicates=sorted(n for n,k in Counter(plan).items() if k>1),
        duplicates=sorted(n for n,k in count.items() if k>1),
        conflicts=sorted(n for n,v in seen.items() if len(v)>1),abnormal=bad)
    result['ok']=bool(plan) and not any(v for k,v in result.items() if k not in
        ('planned','observed','hits','excluded'))
    return result,seen

a="'K.a' depends on axioms: [propext]\n"
b="'K.b' does not depend on any axioms\n"
c="'Other.c' does not depend on any axioms\n"
probes={name:match(['K.a','K.b'],lines,['Other.c'])[0] for name,lines in {
    'both':a+b,'permutation':b+a,'foreignExtra':a+b+c,'swap':a+c,'empty':'','duplicate':a+a,
    'conflict':a+b+a.replace('propext','Quot.sound'),'unknownAxiom':a.replace('propext','unsanctioned')+b,
    'unplanned':a+b+c.replace('Other.c','K.c')}.items()}
if {n for n,d in probes.items() if d['ok']}!={'both','permutation','foreignExtra'}: raise ValueError(probes)
if list(names('/-\n#print axioms K.a\n-/\n#print axioms K.b'))!=['K.b']: raise ValueError('comment')

raw=gzip.decompress((D/'axiom-audit.raw.txt.gz').read_bytes())
digest=sha256(raw).hexdigest()
if digest!='93811d11d0177a3977de82d300f1aec47ce673ae44d7c59c2152272d0188befd': raise ValueError('wrong historical run')
source=file(audit+'AxiomAudit.lean')
plan=list(names(source))
summary,found=match(plan,raw.decode())
summary.update(run=50978984785,attempt=1,head=rev,raw=digest,planBlob=git('rev-parse',rev+':'+audit+'AxiomAudit.lean').decode().strip())
if not summary['ok'] or not len(plan)==source.count('\n#print axioms '): raise ValueError(summary)

rows=['target\taxioms']
for name in plan:
    rows.append(name+'\t'+','.join(next(iter(found[name]))))
scope='JurisLean.UnifiedOntology2026.'
inventory=['file\tline\tname\tstatus']
public=[]
for child in git('ls-tree','--name-only',rev+':'+audit+'UnifiedOntology2026').decode().splitlines():
    for i,line in enumerate(file(audit+'UnifiedOntology2026/'+child).splitlines(),1):
        m=re.match(r'^(private )?theorem (\S+)',line)
        if not m:continue
        n=scope+m[2]
        status='private-source-only' if m[1] else 'public-in-audit' if n in found else 'missing'
        if not m[1]:public.append(n)
        inventory.append(f'{child}\t{i}\t{n}\t{status}')
summary.update(public=len(public),privateSourceOnly=len(inventory)-1-len(public))
if set(public)!={n for n in plan if n.startswith(scope)}:raise ValueError('public coverage mismatch')
out={'targets.tsv':'\n'.join(rows)+'\n','ontology.tsv':'\n'.join(inventory)+'\n',
     'replay.json':json.dumps(dict(summary=summary,negative_and_positive=probes),ensure_ascii=False,indent=2)+'\n'}
for name,value in out.items():
    path=D/name
    if '--record' in sys.argv:path.write_text(value,encoding='utf8',newline='\n')
    if path.read_text(encoding='utf8')!=value:raise ValueError(name)
print(json.dumps(summary))
