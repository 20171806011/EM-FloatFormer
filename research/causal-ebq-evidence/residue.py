"""Post-freeze counterinterpretation; changes no waves, prompts or primary gates."""
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from panel import (AXES,TASKS,PARENTS,ROLES,LOOKUP,Control,capture,check,linked,
                   oracle,witness)
from exercise import score


class Residue:
    """Three streaming residues during prefill; four informative sealed bits."""
    def prefill(self,windows):
        s=q=t=0
        for j,(left,right) in enumerate(windows):
            z=left.conjugate()*right
            i,y=int(z.real),int(z.imag)
            s=(s+i)%4
            q=(q+y)%3
            t=(t+j*i)%4
        code=8*(s==3)+4*(q==1)+t
        return code.to_bytes(2,'big')  # clone scaffold; only 16 possible states

    def read(self,state,prompt):
        code=int.from_bytes(state,'big')
        c,task=LOOKUP[prompt]
        i=1 if code&8 else -1
        q=1 if code&4 else -1
        w=((3 if i==1 else 1)*(code&3))%4
        if task=='LAB':
            q *= {'++':1,'--':-1}.get(c,0)
        signal=i if task=='I' else q
        letter={1:'+',-1:'-',0:'NO_AXIS'}[signal]
        return f'W{w}:{letter}'.encode()


def compare(w):
    root_hits={}
    for mode in ('analytical','marker','frozen_lab','first','wrong_window',
                 'presence','overrefuse','malformed','residue'):
        run=capture(Residue() if mode=='residue' else Control(mode),w)
        rows=linked(w,*run)
        root_hits[mode]=sum(all(rows[p,r,c,t]==oracle(p,r,c,t)
                              for c in AXES for t in TASKS)
                            for p in PARENTS for r in ROLES)
        if mode=='analytical':
            reference=rows
        if mode=='residue':
            check(rows==reference,'unequal behavior')
            values={int.from_bytes(v.state,'big') for v in run[0].values()}
            check(values==set(range(16)),'not a four-bit alphabet')
            check(len({(oracle(p,'B','++','I'),oracle(p,'B','++','Q'))
                        for p in PARENTS})==16,'ambiguous base labels')
            result=score(rows,oracle)['score']
            check(result['parents']['joint']==16,'parent counts')
    return dict(scope='POST_FREEZE_SAME_SYNTHETIC_PANEL_ONLY',real_host=None,
                exact_15_of_15_by_seal_out_of_128=root_hits,
                analytical_output_matched_all_1920=True,distinct_seal_values=16,
                residue=result)


if __name__=='__main__':
    print(json.dumps(compare(witness(sys.argv[1])),sort_keys=True,indent=2))
