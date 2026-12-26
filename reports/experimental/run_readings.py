"""W4 differential trial on the actual run_case API, with no declared priority edge.
The unmodified call is recorded first. Each reviewed reading gets a separate real run.
Only the comparison is reported. Neither a technical completion nor an admitted
reading is a legal decision. The sealed grants and exclusion are synthetic premises.
"""
import sys,json
from dataclasses import replace
from pathlib import Path
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(root),str(root/'tools/unified_math_v2'),str(root/'tools/unified_math_v2/tests')]
import test_interpretation_branch as fixture
from interpretation import permission,relation
if not __debug__:raise RuntimeError('assertions required')

case=fixture._case()
a,other,missing=fixture._interp_cands()
b=replace(a,candidate_id='c2',rule=replace(a.rule,rule_id='new-number'))
c=replace(b,rule=replace(b.rule,conclusion='payment_not_due'))
ctx=('panel',case.case_id,'trial',case.initial_state.as_of_day)
accepted={'contract_signed'}
exclusive={(a.target,a.scope,frozenset(('payment_due','payment_not_due')))}

def call(cs):
    response=fixture.run_case(case,fixture._env(cs))
    assert response.status==fixture.RunStatus.COMPLETE and response.branches,response.failures
    for branch in response.branches:
        check=fixture.K.check_interp_layer(cs,(),branch.interp_layer)
        assert check.ok,check.reasons
    layer=response.branches[0].interp_layer
    return dict(pool=list(layer.pool),applied=list(layer.resolved),referrals=layer.referral,
        pending=response.pending,branches=len(response.branches),rules=sorted(r.rule_id for r in layer.rule_base))

def trial(cs,ledger,pairs):
    before=call(cs)
    result=[]
    allowed=[]
    for x in cs:
        # Ledger rows here identify one permission per candidate, even for a shared body.
        status=permission(x,*ctx,ledger)
        result.append(status)
        if status=='authorized':allowed.append(x)
    # Scope of this pair test: one or two readings, same provision, no priority.
    after=[call([x]) for x in allowed] or [call([])]
    assert all(not d['referrals'] and not any('referral' in s for s in d['pending']) for d in after)
    if len(allowed)==2:
        state=relation(*allowed,accepted,pairs)
    else:state='one-authorized' if allowed else 'insufficient-authority'
    return dict(raw=before,permission=result,isolated=after,comparison=state,
        commonEffect=allowed[0].rule.conclusion if state=='equivalent-in-this-fragment' else None)

def grant(x):
    return (x.authority_id,'panel','case-1','trial',0,12,x,True)
x,y,z=grant(a),grant(b),grant(c)
tests=dict(renamed=trial([a,b],[x,y],exclusive),
    exclusive=trial([a,c],[x,z],exclusive),unresolved=trial([a,c],[x,z],set()),
    different_context=trial([a,other],[x,grant(other)],exclusive),
    missing=trial([missing],[],exclusive),id_only=trial([a],[],exclusive),
    wrong_case=trial([a],[(*x[:2],'case-2',*x[3:])],exclusive),
    expired=trial([a],[(*x[:5],10,*x[6:])],exclusive),
    authorized=trial([a],[x],exclusive))
assert tests['renamed']['raw']['referrals'] and any('conflict requires referral' in s for s in tests['renamed']['raw']['pending'])
assert tests['renamed']['commonEffect']=='payment_due'
assert tests['exclusive']['comparison']=='inconsistent'
for t in ('unresolved','different_context'):
    assert tests[t]['comparison']=='unresolved' and tests[t]['commonEffect'] is None
for t in ('missing','id_only','wrong_case','expired'):
    assert not tests[t]['isolated'][0]['pool'] and not tests[t]['isolated'][0]['rules']
    if t!='missing':assert tests[t]['raw']['pool']==['c1']
assert tests['authorized']['isolated'][0]['pool']==['c1']
print(json.dumps(tests,ensure_ascii=False,indent=2))
