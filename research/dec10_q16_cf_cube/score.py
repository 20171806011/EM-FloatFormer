"""Read already committed predictions and only then unseal D cube observations."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
import math
from pathlib import Path
import statistics as stat

def canonical_uid(d):return json.dumps(d,sort_keys=True,separators=(',',':'))
def mean_loss(p,a):return max(0.,1-(p*a.conjugate()).real)
def get_receipt(path):
    return sha256(path.read_bytes()).hexdigest()
def roundf(x): return None if x is None else round(x,12)
def score(root,receipt):
    if get_receipt(root/'predictions.json')!=receipt: raise ValueError('prediction receipt changed')
    pred=json.loads((root/'predictions.json').read_bytes())
    assert get_receipt(root/'visible.json')==pred['visible_sha256']
    truth=json.loads((root/'sealed.json').read_bytes())
    assert truth['max_calibrated_cube_difference']<1e-12 and truth['max_independent_ratio_difference']<1e-12
    rr={canonical_uid(i['id']):i for i in truth['pairs']}
    pp={canonical_uid(i['id']):i for i in pred['rows']}
    assert len(rr)==len(truth['pairs'])==len(pp)==len(pred['rows'])==48
    assert set(rr)==set(pp)
    result={}
    gate=[]
    for name in ('cf14','cf15'):
        counters=defaultdict(int); gt=[]; blocks=defaultdict(lambda:defaultdict(list)); all_loss=defaultdict(list)
        gaps=[]
        for uid,r in sorted(rr.items()):
            j=r['id']; pv=pp[uid]['pred']
            if j['parent']!=name:continue
            counters['planned_pairs']+=1
            gaps.append(j['times'][1]-j['times'][0])
            d=r['cubes']['D']
            if d is None:
                counters['missing_truth']+=1
                continue
            if any(v is None for v in pv.values()):
                counters['missing_predictor']+=1
                continue
            counters['common_scored']+=1
            a=complex(*d)
            gt.append(a)
            for k,z in pv.items():
                loss=mean_loss(complex(*z),a)
                blocks[j['window']][k].append(loss)
                all_loss[k].append(loss)
        losses={k:roundf(stat.mean(v)) for k,v in sorted(all_loss.items())}
        ok=len(gt)>=12 and losses['zero_calibration']<=.95*min(losses['identity'],losses['visible_cyclic_previous'])
        gate.append(ok)
        result[name]={'counts':dict(counters),'median_pair_spacing_s':roundf(stat.median(gaps)),
                      'mean_truth_resultant':roundf(abs(sum(gt))/len(gt)) if gt else None,
                      'truth_angles_abs_gt_0p1_rad':sum(abs(math.atan2(x.imag,x.real))>.1 for x in gt),
                      'losses':losses,'window_losses':{i:{k:roundf(stat.mean(v)) for k,v in sorted(b.items())}
                                                    for i,b in sorted(blocks.items())},
                      'zero_calibration_go_in_run':ok}
    meta={k:v for k,v in pred.items() if k!='rows'}
    return {'runs':result,'go_both_runs':all(gate),'old':meta,'prediction_sha256':receipt,
            'referee':{k:v for k,v in truth.items() if k!='pairs'},
            'sealed_truth_sha256':get_receipt(root/'sealed.json')}
def main():
    p=argparse.ArgumentParser()
    p.add_argument('folder',type=Path)
    p.add_argument('--prediction-digest',required=True)
    a=p.parse_args()
    print(json.dumps(score(a.folder,a.prediction_digest),sort_keys=True,indent=2))
if __name__=='__main__':main()
