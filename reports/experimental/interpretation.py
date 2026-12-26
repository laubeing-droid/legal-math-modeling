"""Run against actual W4 callers. Only the reviewed scope below is decidable."""
from dataclasses import replace
import sys,json
from pathlib import Path
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'tools/full_math/implementation'))
import interpretation_ref as w

# Synthetic finite reading set. An omission is not an exclusion. Each grant fixes
# an entire proposition, its provenance, adopting body, matter, purpose and period.
def permission(c,actor,case,purpose,t,register):
    if not c.authority_id or not c.reason_id:return 'missing-id'
    entries=[g for g in register if g[0]==c.authority_id and g[6].candidate_id==c.candidate_id]
    if len(entries)!=1:return 'unverified'
    _,who,matter,role,start,stop,reading,verified=entries[0]
    if not verified:return 'unverified'
    if (actor,case,purpose)!=(who,matter,role) or not start<=t<stop or reading!=c:return 'out-of-scope'
    return 'authorized'

def relation(x,y,facts,exclusions):
    if (x.target,x.scope)!=(y.target,y.scope):return 'unresolved'
    if x.effect!=y.effect or x.input!=y.input:return 'unresolved'
    if x.rule.premises!=y.rule.premises:return 'unresolved'
    if x.rule.conclusion==y.rule.conclusion:return 'equivalent-in-this-fragment'
    if not set(x.rule.premises)<=facts:return 'unresolved'
    key=(x.target,x.scope,frozenset([x.rule.conclusion,y.rule.conclusion]))
    return 'inconsistent' if key in exclusions else 'unresolved'

def reviewed(candidates,context,register,facts,pairs):
    # Keep the full comparison. Do not turn unresolved comparisons into authorizations.
    structure=w.build_interp_layer(candidates)
    decisions=[permission(c,*context,register) for c in candidates]
    admitted=[c for c,d in zip(candidates,decisions,strict=True) if d=='authorized']
    checks=[relation(x,y,facts,pairs) for x,y in combinations(admitted,2)]
    return dict(legacy_pool=structure.pool,legacy_referrals=structure.referral,authorization=decisions,
        compared=checks,eligible=[c.candidate_id for c in admitted] if all(
           s=='equivalent-in-this-fragment' for s in checks) else [])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    x=w.mk_candidate(w.InterpMethod.LITERAL,'x',w.InterpInput('doc@1',('c',)),'filing','case-1',
        w.InterpEffect.ADD_RULE,w.RuleAst('r1',('pending',),'accept'),'reason','auth-x')
    y=replace(x,candidate_id='y',rule=replace(x.rule,rule_id='r2'),authority_id='auth-y')
    z=replace(y,candidate_id='z',rule=replace(y.rule,conclusion='reject'),authority_id='auth-z')
    grants=[(c.authority_id,'panel','case-1','filing',2,6,c,True) for c in (x,y,z)]
    ctx=('panel','case-1','filing',4)
    facts={'pending'}
    pairs={('filing','case-1',frozenset(('accept','reject')))}
    def go(rows,g=grants,context=ctx,ff=facts,pp=pairs):return reviewed(rows,context,g,ff,pp)
    out=[go([x,y]),go([x,z]),go([x,z],pp=set()),go([x,z],ff=set())]
    assert w.conflict_on(x,y) and out[0]['legacy_referrals'] and out[0]['eligible']==['x','y']
    assert [v['compared'][0] for v in out[1:]]==['inconsistent','unresolved','unresolved']
    assert all(not v['eligible'] for v in out[1:])
    out+= [go([replace(x,authority_id=None)]),go([x],[]),go([x],[grants[0][:-1]+(False,)]),
      go([x],context=('panel','case-2','filing',4)),go([x],context=(*ctx[:3],6)),
      go([replace(x,rule=z.rule)]),go([replace(x,reason_id='replacement')]),go([x])]
    assert [v['authorization'][0] for v in out[4:]]==['missing-id','unverified','unverified']+['out-of-scope']*4+['authorized']
    assert out[5]['legacy_pool']==('x',) and not any(v['eligible'] for v in out[4:-1])
    assert out[-1]['eligible']==['x']
    print(json.dumps(out,indent=1))
