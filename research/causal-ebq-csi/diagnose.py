"""Post-stop audit. Never overrides the original clock or registration gate.
The diagnostic uses native LiDAR values unaltered; it is NOT a successful
cross-calibrated benchmark. No change of frame, holdout, grid or prompts.
"""
from pathlib import Path
import sys
import json
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from run import (blind,ask,extract,ROWS,require,rank_outcomes,tasks,score,
                 registration_pair,baselines,substitutions,round_report)


def support(lidar,leica,t):
    """Use the first exact repeated 3D reading as a support diagnostic.
    Only report aggregate evidence; don't infer which individual times fail.
    """
    require(np.isfinite(lidar).all() and np.isfinite(leica).all() and
            np.isfinite(t).all(),'nonfinite')
    same=np.all(leica==leica[:1],axis=1)
    end=int(next((k for k,b in enumerate(same) if not b),len(same)))
    diff=np.linalg.norm(lidar-leica[:,:2],axis=1)
    spread=np.linalg.norm(lidar[:end,None,:]-lidar[None,:end,:],axis=2)
    centered=leica[:6,:2]-leica[:1,:2]
    rank=int(np.linalg.matrix_rank(centered)) if np.any(centered) else 0
    require(np.all(np.diff(t)<0) and end>=8 and rank==0,'changed observed blockage')
    return dict(
        strictly_negative_gaps=int(np.sum(np.diff(t)<0)),
        first_last_time_s=[float(t[0]),float(t[-1])],
        test_time_span_s=float(t[8]-t[-1]),
        all_finite_nonzero=int(np.sum(np.isfinite(leica).all(axis=1)&np.any(leica!=0,axis=1))),
        early_eight_unique=int(len(np.unique(leica[:8],axis=0))),
        early_six_centered_reference_rank=rank,
        early_six_native_max_m=float(diff[:6].max()),
        constant_prefix_count=end,constant_prefix_duration_s=float(t[0]-t[end-1]),
        distinct_lidar_xy_during_plateau=int(len(np.unique(lidar[:end],axis=0))),
        lidar_diameter_m_during_plateau=float(np.max(spread)),
        native_xy_discrepancy_during_plateau_m=[float(diff[:end].min()),float(diff[:end].max())],
        other_native_xy_discrepancy_m=diff[end:].tolist(),
        lidar_finite_and_nonzero=int(np.sum(np.isfinite(lidar).all(axis=1)&np.any(lidar!=0,axis=1))))


def diagnose(base):
    roster,sealed,control,mean=blind(base)
    normal=ask(roster,sealed)
    minus=ask(roster,control)
    # Both response tables are final before invoking the reference parser.
    lidar,leica,t=map(np.array,zip(*(extract(base,i,'ref') for i in ROWS)))
    meta=support(lidar,leica,t)
    x,y=lidar[8:].T
    refs=(np.rad2deg(np.arctan2(-y,-x)),np.hypot(x,y),np.abs(y),t[8:])
    truth=tasks(refs)
    a,near,gaps,axis=truth
    metrics=score(normal,truth)
    wide=int((gaps>=1).sum())
    report=dict(session='dichasus-0158',acquisition_parents=1,queries=56,
        status='NO_GO_REFERENCE',primary_scores=None,
        primary_stop='ValueError: clock',instrument=meta,
        canonical_main_sha256=normal[3],canonical_uncalibrated_sha256=minus[3],
        native_lidar_only_diagnostic=dict(
            range_wide_eligible=wide,
            true_exact_range_ties=int((gaps==0).sum()),
            true_extremum_ties=int(((axis==axis.max(axis=1)[:,None]).sum(axis=1)>1).sum()),
            bearings_outside_grid=int((np.abs(a)>89).sum()),
            main=metrics,no_calibration=score(minus,truth),
            no_chart=registration_pair(sealed,normal,truth),
            constant_broadside_mae_deg=float(np.mean(abs(a))),
            best_constant_oracle_mae_deg=float(np.mean(abs(a-np.median(a)))),
            nuisance=baselines(truth,refs[3],np.asarray([mean[roster.index(i)] for i in range(32)])),
            wrong_alignment=substitutions(sealed,roster,truth)))
    return round_report(report)


if __name__=='__main__':
    print(json.dumps(diagnose(Path(sys.argv[1]).resolve(strict=True)),allow_nan=False,
                     indent=2,sort_keys=True))

