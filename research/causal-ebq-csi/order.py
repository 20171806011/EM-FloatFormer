"""No-gate, post-stop diagnostic correcting one documented input convention."""
from pathlib import Path
import json
import sys
import subprocess
import secrets
from tempfile import TemporaryDirectory
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from run import (read_inputs,extract,TEST_ROWS,ask,require,tasks,score,
                 registration_pair,substitutions,round_report,baselines)


def order(z):
    """DICHASUS tutorial: FFT-shift OFDM bins BEFORE the k/1024 convention."""
    shifted=np.fft.fftshift(z,axes=-1)
    require(np.array_equal(shifted[...,:512],z[...,512:]) and
            np.array_equal(shifted[...,512:],z[...,:512]),'wrong subcarrier map')
    return shifted


def measure(base):
    spec,offset=read_inputs(base)
    roster=list(range(32))
    secrets.SystemRandom().shuffle(roster)
    panel=np.asarray([extract(base,TEST_ROWS[i],'csi') for i in roster],dtype='<c16')
    wire=json.dumps([spec,offset]).encode()+b'\n'+order(panel).tobytes()
    with TemporaryDirectory() as wd:
        env={k:'1' for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS')}
        p=subprocess.run([sys.executable,'-I','-B',str(HERE/'estimate.py')],
                         input=wire,capture_output=True,check=True,cwd=wd,env=env,timeout=180)
    main,ablate,power=json.loads(p.stdout)
    require(len(main)==len(ablate)==len(power)==32,'missing prediction')
    sealed=tuple(tuple(x) for x in main)
    control=tuple(tuple(x) for x in ablate)
    normal,minus=ask(roster,sealed),ask(roster,control)
    # Only after responses are fixed. Do NOT align, adapt or exclude any row.
    lidar,_,t=map(np.array,zip(*(extract(base,i,'ref') for i in TEST_ROWS)))
    x,y=lidar.T
    truth=tasks((np.rad2deg(np.arctan2(-y,-x)),np.hypot(x,y),np.abs(y),t))
    summary=dict(status='POST_STOP_DIAGNOSTIC_ONLY',registration_or_alignment_fit=False,
        convention='fftshift on subcarriers before CPO/STO and band centers',
        shifted_main_sha256=normal[3],shifted_uncalibrated_sha256=minus[3],
        native_lidar_only_diagnostic=dict(
            main=score(normal,truth),no_calibration=score(minus,truth),
            no_chart=registration_pair(sealed,normal,truth),
            nuisance=baselines(truth,t,np.asarray([power[roster.index(i)] for i in range(32)])),
            wrong_alignment=substitutions(sealed,roster,truth)))
    return round_report(summary)


if __name__=='__main__':
    print(json.dumps(measure(Path(sys.argv[1]).resolve(strict=True)),allow_nan=False,
                     indent=2,sort_keys=True))

