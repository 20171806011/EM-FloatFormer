"""Rebuild, serialize, independently check, and cross-check the start-name example."""
from fractions import Fraction as Q
from itertools import product
from json import dumps
import closure
import verify_closure

def check_stall(t=12):
    # Each bit position is a full input word. Work with sets of input words,
    # then enumerate every coin tape and update the reached-name sets.
    n=1<<t
    all_words=(1<<n)-1
    ones=[sum(1<<i for i in range(n) if (i>>j)&1) for j in range(t)]
    assert Q(2,3)**(t-1)>Q(11,1000)>=Q(2,3)**t
    denom=3**t
    success=total=patterns=0
    def run(tape,initial):
        states=[0]*3
        states[initial]=all_words
        for even,coin in zip(ones,tape):
            new=[0,0,0]
            table=(0,0,0,2 if coin else 1,0,2)
            for z,m in enumerate(states):
                new[table[2*z]]|=m&~even
                new[table[2*z+1]]|=m&even
            states=new
        return states[2]==(1<<(n-1))
    for tape in product((0,1),repeat=t):
        good=run(tape,1)
        assert good==bool(sum(tape))
        w=2**(t-sum(tape))
        total+=w
        if good:
            success+=w
            patterns+=1
    assert total==denom and success==denom-2**t
    orig=run((0,)*t,1)
    changed=run((0,)*t,2)
    assert changed and not orig
    return dict(T=t,inputs=n,tapes=n,joint_patterns=patterns,
                success=str(Q(success,total)),modal_from_1=orig,modal_from_2=changed)


def reject_invalid(d,a,b,name):
    try:
        verify_closure.verify(d,a,b,only=name)
    except AssertionError:
        return
    raise AssertionError(('accepted invalid record',name))


def mutation_tests(text):
    # Find one table per clause for which a missing record breaks its obligation.
    tests=set()
    for d,(a,b) in zip(closure.MODES,text):
        aa=[closure.BANDS[k]+(i,j) for k,i,j in a]
        bb=[e+(i,) for e,i in b]
        if 'terminal' not in tests:
            reject_invalid(d,[],bb,'terminal')
            tests.add('terminal')
        if 'finish' not in tests and bb:
            reject_invalid(d,aa,bb+[bb[0][:3]+(0,)],'finish')
            tests.add('finish')
        for name in ('back','branch','ignoreBit'):
            if name in tests:continue
            # Remove just one record, preserving its predecessor if different.
            rows=aa if name=='back' else bb
            for i in range(len(rows)):
                new=rows[:i]+rows[i+1:]
                try:
                    verify_closure.verify(d,new if name=='back' else aa,
                                          bb if name=='back' else new,only=name)
                except AssertionError:
                    tests.add(name)
                    break
        if len(tests)==5:break
    assert tests==set(verify_closure.CLAUSES)
    return sorted(tests)


def main():
    if not __debug__:raise RuntimeError('Require Python assertions.')
    cert=closure.generate()
    built=closure.stats(cert)
    independent=verify_closure.main(closure.encode(cert))
    assert built['sha256']==independent['sha256']
    assert independent['active']==built['active_states']
    assert independent['idle']==built['idle_states']==independent['nonempty_masks']
    assert independent['tables']==3**6==built['modal_tables']
    return dict(generator=built,checker=independent,
                mutation_rejections=mutation_tests(cert),start_example=check_stall())

if __name__=='__main__':
    print(dumps(main(),indent=2,sort_keys=True))
