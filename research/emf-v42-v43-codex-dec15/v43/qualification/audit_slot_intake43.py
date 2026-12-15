"""Independent stdlib-only V43 intake readback. No seeds, raw I/Q or generator imports."""
from collections import Counter,defaultdict
from hashlib import sha256
import argparse,json
from pathlib import Path

M=('boundary_dual_tags','fractional_interior_dual_tags')
R=('true0','true1','one_edit','wrong_mother')
N=192
EXPECT={'boundary_dual_tags':{'0':96,'1':96},'fractional_interior_dual_tags':{str(k):48 for k in range(4)}}
LOCK='060e13c31012d3e3801939df5e3efe021575677293fb8ef0c9400d9e8ab40ba8'
RESULT='dcf2cfa25515dda5e029a4149b5b8b8d940080d513c0b44b4cdb1a28d6dd1542'
SCALAR='V43-SLOT-INTAKE-RESULT.json'
TAPE='INTAKE-COVERAGE.jsonl'

def digest(p):return sha256(p.read_bytes()).hexdigest()
def need(c,msg):
    if not c:raise ValueError(msg)
def run(root):
    root=Path(root)
    f=root/SCALAR; t=root/TAPE
    need(digest(root/'V43-SLOT-INTAKE-LOCK.json')==LOCK and digest(f)==RESULT,'official source/result precommit')
    official=json.loads(f.read_text())
    need(official['source_lock']==LOCK and official['tape_sha']==digest(t),'intake binding')
    need(official['independent_mothers']==384 and official['raw_digests_compared']==1920,'record/denominator')
    groups={k:Counter() for k in M}; counts={k:Counter() for k in M}
    panel={k:Counter() for k in M}; roots={k:set() for k in M}
    for line in t.read_text().splitlines():
        x=json.loads(line); m=x['mechanism'];i=x['ordinal']
        need(m in M and i not in roots[m] and 0<=i<N,'scope/unique independent root')
        need(x['unique_code_precheck'] and x['same_main_four_unique_captures'],'dedup/branch contract')
        need(set(x['raw'])==set(R),'all four cases required')
        roots[m].add(i);panel[m][x['panel']]+=1
        weak=set();direct=False
        need(len(x['main_clock'])==2,'two slots')
        for j,rec in enumerate(x['main_clock']):
            v=rec['groups']
            need(0<len(v)<=3 and set(z[0] for z in v)=={z[0] for z in v if z[0] in (4,6,8,10,12)},'clock menu and group count')
            need(len({z[0] for z in v})==len(v) and abs(sum(z[1] for z in v)-1)<2e-6,'grouped normalized posterior')
            need(all(y[1]>=z[1]>0 for y,z in zip(v,v[1:])),'nonmonotone posterior')
            need(rec['top_period_mass']==v[0][1],'top mass receipt')
            ok=len(v)>1 and v[0][1]<=.90
            pair=tuple(sorted(z[0] for z in v[:2]))
            need(ok==rec['qualified'],'independent admission predicate')
            groups[m][('weak' if ok else 'nonweak')+'/'+ '+'.join(map(str,pair))]+=1
            if ok:weak.add(pair);direct|=pair==(8,12)
        full=True
        for branch in R:
            r=x['raw'][branch];true=branch.startswith('true')
            need(r['role']==('true' if true else 'near_negative') and r['admit']+r['reject']+r['abstain']==1,'branch semantics')
            need(not r['correct'] or r['admit']==int(true),'must locate or actually reject')
            full &= bool(r['correct'] and r['admit']==int(true) and not r['abstain'])
        need(full==x['raw_fully_readable'],'raw strict all-four receipt')
        b=counts[m];b.update(dict(roots=1,any_weak_period_root=int(bool(weak)),direct_8_12_root=int(direct),
            direct_8_12_raw_readable_root=int(direct and full),direct_8_12_raw_not_readable_root=int(direct and not full),
            raw_readable_root_all_192=int(full),raw_not_readable_root_all_192=int(not full),
            clean_power_profile_separates_all_four=int(x['clean_power_profile_separates_all_four']),
            amp_only_both_true_located=int(x['amp_both_true_located']),
            amp_only_false_admit_branches=len(x['amp_false_admissions'])))
    for m in M:
        need(roots[m]==set(range(N)) and panel[m]==EXPECT[m],'complete mothers and fixed nuisance groups')
        need(all(official['aggregation']['by_mechanism'][m][k]==v for k,v in counts[m].items()),'official counts mismatch')
        need(official['aggregation']['meets_prospective_reader_entry'][m]==(counts[m]['direct_8_12_raw_readable_root']>=16),'entry mismatch')
    out=dict(status='PASS_INDEPENDENT_INTAKE_TAPE_RECOUNT',ns_mother_counts=dict(counts),pair_slot_counts=groups,
             panel_sizes=panel,declared_lock=LOCK,scalar_result=RESULT,raw_count_tape=digest(t))
    print(json.dumps(out,sort_keys=True,separators=(',',':')))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('receipt_directory');run(p.parse_args().receipt_directory)
