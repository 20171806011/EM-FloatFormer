from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import json
PLAN=json.loads(Path(__file__).with_name('plan.json').read_text())
G=PLAN['groups']; OLD=tuple(PLAN['profile_training'])
@dataclass(frozen=True)
class Twin:
    root: str
    group: int
    lane: int
    votes: tuple
@dataclass(frozen=True)
class Truth:
    root: str
    group: int
    lane: int
    word: int

def qualifier(arm):
    recipe={};seen=set()
    bill=dict(attempts=0,independent_roots=0,swap_scores=0,truth_anchors=0,duplicate_rejected=0,no_contrast=0)
    for i,pair in enumerate(PLAN['training_twin_words']):
        g=next(j for j in range(G) if j not in recipe)
        bill['attempts']+=1
        root='qualification/'+str(0 if arm=='latched_training' and i==1 else i)
        if root in seen:
            bill['duplicate_rejected']+=1
            continue
        seen.add(root);bill['independent_roots']+=1
        t=Twin(root,g,0,tuple(pair));bill['swap_scores']+=2
        if t.votes[0]==t.votes[1]:
            bill['no_contrast']+=1;continue
        assert bill['truth_anchors']<PLAN['qualification_anchor_cap']
        held_truth=Truth(root,g,0,t.votes[OLD[g]]);bill['truth_anchors']+=1
        recipe[g]=compare(t,held_truth)[1]
    return recipe,bill

def compare(twin,truth):
    if (twin.root,twin.group,twin.lane)!=(truth.root,truth.group,truth.lane):
        return ('wrong_root_no_coverage',None)
    if twin.votes[0]==twin.votes[1]:
        return ('no_contrast_no_coverage',None)
    if truth.word not in twin.votes:return ('out_of_contract',None)
    return ('identified',twin.votes.index(truth.word))

def seal(payload,recipe):
    archive={}
    for g in range(G):
        for j in range(2):
            archive[g,j]={b:payload[g][j][b] for b in ((recipe[g]^j,) if g in recipe else (0,1))}
    return archive

def read(archive,g,j,tag,fault=False):
    k=tag^j^int(fault and g==2)
    return archive[g,j].get(k)

def run(arm):
    recipe,bill=qualifier(arm)
    required=4*G-2*len(recipe)
    result=dict(qualification=bill,certified_recipe=recipe,required_words=required)
    if required>PLAN['archive_cap_words']:
        result.update(release_status='insufficient_archive',released=0)
        return result
    # The guard receipts arrive only after this seal and raw disposal.
    archive=seal(PLAN['production_words'],recipe)
    del_raw_reader=lambda *args:read(archive,*args)
    archive_words=sum(map(len,archive.values()))
    assert archive_words==required
    current=list(OLD)
    if arm=='drift':current[0]^=1
    guards=[];gcost=dict(independent_roots=0,swap_scores=0,truth_anchors=0,late_canary_tags=0,canary_archive_words=0)
    twins=[]
    for g in range(G):
        v=tuple(PLAN['held_out_twin_words'][g])
        if arm=='heldout_no_contrast' and g==0:v=(v[0],v[0])
        twins.append(Twin('guard/'+str(g),g,0,v))
    for twin in twins:
        g=twin.group;gcost['independent_roots']+=1
        if g in recipe:
            gcost['swap_scores']+=2
            if twin.votes[0]==twin.votes[1]:
                guards.append('no_contrast_no_coverage')
                continue
            signer=twins[1] if arm=='source_shuffle' and g==0 else twin
            obs=Truth(signer.root,signer.group,0,signer.votes[current[signer.group]])
            gcost['truth_anchors']+=1
            outcome,new=compare(twin,obs)
            guards.append(('pass' if new==recipe[g] else 'profile_contradiction') if outcome=='identified' else outcome)
        else:
            gcost['late_canary_tags']+=1;gcost['canary_archive_words']+=2
            gcost['truth_anchors']+=1
            known_tag=current[g]
            obs=Truth(twin.root,g,0,twin.votes[known_tag])
            canary_archive={(g,0):dict(enumerate(twin.votes))}
            val=read(canary_archive,g,0,known_tag,arm=='reader_fault')
            guards.append('pass' if val==obs.word else 'reader_contradiction')
    assert gcost['truth_anchors']<=PLAN['guard_anchor_cap']
    tags={g:current[g] for g in range(G) if g not in recipe}
    assert len(tags)<=PLAN['production_late_tag_cap']
    tag_for={**recipe,**tags}
    actual=[del_raw_reader(g,j,tag_for[g],arm=='reader_fault') for g,j in product(range(G),range(2))]
    # Production truth is read below only by forensic scorer, not by gate or reader.
    truth=[PLAN['production_words'][g][j][current[g]^j] for g,j in product(range(G),range(2))]
    allowed=[i for i in range(2*G) if guards[i//2]=='pass']
    result.update(guard_cost=gcost,guard_status=guards,archive_words=archive_words,
                  alternate_words=archive_words-2*G,production_late_tags=len(tags),forensic_truth_scores=2*G,
                  unguarded_hits=sum(a==b for a,b in zip(actual,truth)),
                  released=len(allowed),released_hits=sum(actual[i]==truth[i] for i in allowed),
                  postcut_wrong_alternative_present=[
                      (truth[i] in archive[i//2,i%2].values()) for i in range(2*G) if actual[i]!=truth[i]])
    return result
def resampled_control():
    cases=0;passed=0;good=0
    for guards,prod in product(product((0,1),repeat=2),repeat=2):
        cases+=1
        if guards!=OLD[:2]:continue
        passed+=1
        good+=prod==OLD[:2]
    return dict(cases=cases,blind_guard_pass=str(F(passed,cases)),
                full_production_success_given_blind_pass=str(F(good,passed)),
                release_status='no_stable_profile_contract')
arms={a:run(a) for a in ('stable','drift','reader_fault','heldout_no_contrast','source_shuffle','latched_training')}
assert arms['stable']['released_hits']==6
assert arms['drift']['unguarded_hits']==arms['reader_fault']['unguarded_hits']==4
assert arms['drift']['released_hits']==arms['reader_fault']['released_hits']==4
assert arms['drift']['postcut_wrong_alternative_present']==[False,False]
assert arms['reader_fault']['postcut_wrong_alternative_present']==[True,True]
assert arms['latched_training']['required_words']==10 and arms['latched_training']['released']==0
assert arms['heldout_no_contrast']['guard_status'][0]=='no_contrast_no_coverage'
assert arms['source_shuffle']['guard_status'][0]=='wrong_root_no_coverage'
print(json.dumps(dict(arms=arms,resampled_control=resampled_control()),indent=2,sort_keys=True))
