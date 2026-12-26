"""Derive compact deterministic CSV tables from the verified JSON, no inference."""
import json, csv, sys, hashlib, time
from pathlib import Path
from fractions import Fraction as F
r=Path(__file__).resolve().parents[1]
def get(name):return json.loads((r/name).read_bytes())
if not __debug__:raise SystemExit('Use assertions')
def put(name,data):
    with (r/'results'/name).open('w',newline='',encoding='utf-8') as f:csv.writer(f,lineterminator='\n').writerows(data)
s=[['scenario','D','rule','words','q_vectors','scalar_checks','alpha','uniform_LB','strong_support_LB','K','fixed_bits','max_excess','max_perpos','max_word_avg','prior_mean_excess','prior_mean_raw','prior_refuse_rate','maximal_sets','pair_lower','max_class_worst','grid2TV','grid_robust']]
u=[['scenario','D','rule','label_budget','excluded_uniform','excluded_exact','excluded_strong_support','achievable_abstract','verdict']]
v=[['scenario','x','mass','p00','p01','p10','p11','q','c0','c1','cR','r0','r1','rR']]
a=[['scenario','D','rule','word_index','x1','x2','label']]
b=[['scenario','D','rule','label','position','question','a0','a1','refuse']]
for name in ('main','B1','B2','H_only','class_only','one_bit','cheaper_refusal','near_boundary','snapped'):
    d0=get('results/'+name+'.json')
    parts=[d0]+([d0['grid']['result']] if 'grid' in d0 else [])
    for d in parts:
        tag=d['name'];m=len(d['rows'])
        for x in d['rows']:
            for j,(c,z) in enumerate(zip(x['c'],x['r'])):
                v.append([tag,x['x'],x['mass'],*x['posterior'],j,*c,*z])
        for t in d['checks']:
            h=t['audit'];q=len(d['queries'])**(1 if t['rule']=='single' else 2)
            pack=[tag,t['D'],t['rule']]
            s.append([*pack,t['N'],q,h['scalar_denominator'],t['alpha'],t['coarse'],t['core_count'],t['K'],t['bits'],h['worst'],h['worst_position'],h['worst_mean'],h['prior_mean_excess'],h['prior_mean_raw'],h['prior_refuse_rate'],len(t['family']),t['lower'] or '',str(max(F(z['worst']) for z in t['family'])),d.get('grid',{}).get('bound',''),int(all(t['grid_checks'].values())) if 'grid_checks' in t else ''])
            for B in sorted(map(int,t['candidates'])):
                u.append([*pack,B,int(B<t['coarse']),int(B<t['K']),int(B<t['core_count']),int(B>=t['K']),t['candidates'][str(B)]])
            for i,z in enumerate(t['encoding']):
                a.append([*pack,i,*((i,'') if t['rule']=='single' else divmod(i,m)),z])
            for k,policy in enumerate(t['decoder']):
                for i,dec in enumerate(policy):
                    for j,act in enumerate(dec):b.append([*pack,k,i,j,*act])
for n,t in [('summary.csv',s),('candidate_decisions.csv',u),('posterior_risk.csv',v),('encoding.csv',a),('decoder.csv',b)]:put(n,t)
f=get('results/frontier.json')
put('frontier.csv',[['rule','capacity','optimal_risk','policy_key','labels_used']]+[[rule,j['labels'],j['risk'],j['policy'],j['used']] for rule in ['single','pos2','avg2'] for j in f['frontier'][rule]])
print('summary, candidate verdicts, risk rows, assignments, decoder rows',*(len(i)-1 for i in [s,u,v,a,b]),'CPU',time.process_time())
