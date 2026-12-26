"""python -B resolve.py <changed-module.log> [<archive repo> <theory repo>]
The archive checkout must have the three edition git blobs as well as archiveCommit.
Only the already-visible wind excerpt is decoded. No key or ID alone establishes support."""
from pathlib import Path
from hashlib import sha256
import json,sys,subprocess

D=Path(__file__).resolve().parent
book=json.loads((D/'anchors.json').read_text(encoding='utf8'))
def check(v,label):
    if not v:raise ValueError(label)
def git(repo,key):
    return subprocess.check_output(['git','-C',repo,'show',key])
def sha(x):return sha256(x).hexdigest()
def locate(observed,archives=None):
    rows=book['tokens']
    check(len(observed)==len(rows),'incomplete witnesses')
    out=[]
    for line,row in zip(observed,rows,strict=True):
        i,ver,k,name,fact,src,ns=row
        check(line==list(map(str,row[:5])),('wrong version/line/fact',i))
        if src=='mutation':
            check('@MUTATION_TEST_M1:' in name and ver==2 and k==ns[0],'synthetic')
            path=book['theory']+book['script']
            if archives:
                code=git(archives[1],path).decode().splitlines()
                check(all(part in code[n-1] for part,n in zip(name.split('@'),ns,strict=True)),'wrong script')
                check(fact in code[k+1],'wrong injection')
            out.append(dict(id=i,kind='synthetic',script=path,lines=ns))
            continue
        meta=book['anchors'][src]
        check('MUTATION' not in name and k==ns[0] and ver==1,'original')
        unit=dict(id=i,kind='document',version=ver,source=name,
                  edition=meta['editionCommit']+':'+meta['editionPath'],
                  archive=meta['archiveCommit']+':'+meta['archivePath'],lines=[])
        if archives:
            raw=git(archives[0],unit['archive'])
            edition=git(archives[0],meta['editionBlob'])
            check(sha(raw)==meta['archiveSHA'] and sha(edition)==meta['editionSHA'],'wrong source')
            if src==2:
                raw=raw.split('## 裁判结果'.encode())[0]
                edition=b'\n'.join(edition.splitlines()[:18])
            check(meta['archiveSHA'].encode() in edition.splitlines()[5],'carrier')
        for n in ns:
            r=meta['lineMap'][str(n)]
            j=r['archiveLine']
            if archives:
                check(src!=2 or (n==17 and j==23),'visibility')
                check(sha(raw.splitlines()[j-1])==r['lineDigest']==sha(edition.splitlines()[n-1]),'wrong passage')
            unit['lines'].append([n,j,r['lineDigest']])
        out.append(unit)
    return out

if __name__=='__main__':
    log=Path(sys.argv[1]).read_text(encoding='utf8')
    check('Build completed successfully' in log and 'error:' not in log and 'sorryAx' not in log,'not a successful build')
    observed=[s.split('TRACE|',1)[1].split('|') for s in log.splitlines() if 'TRACE|' in s]
    response=locate(observed,sys.argv[2:] or None)
    killed=0
    for index in range(len(observed)):
        for field in (0,1,2,3,4):
            bad=[r[:] for r in observed]
            bad[index][field]+='x'
            try:locate(bad)
            except ValueError:killed+=1
            else:raise ValueError('accepted a mutation')
    print(json.dumps(dict(sourceBytesChecked=bool(sys.argv[2:]),rejected=killed,witnesses=response),ensure_ascii=False,indent=2))
