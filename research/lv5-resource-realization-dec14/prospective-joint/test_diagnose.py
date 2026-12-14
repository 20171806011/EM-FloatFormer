"""Deterministic parser checks only; these are NOT independent draws."""
from diagnose import N,score,sha256
from exact import A,B,SYMS

def fixture(tasks):
    roster=['session,role,frame,slot,x,y','c,calibration,ff,,,','d,deployment,ff,,,']
    recv=['session,frame,slot,x,y,b,time,receipt']
    for t,(u,v,k) in enumerate(tasks):
        for n in range(N):
            triple=SYMS[n%4]
            x,y,z=triple
            a=2*triple[u]+k*triple[v]
            b=1 if (n//4)%8 < 4+a else -1
            sid=N*t+n
            roster.append(f'{sid},diagnostic,ff,{t},{x},{y}')
            recv.append(f'{sid},ff,{t},{x},{y},{b},ts,{sid:064x}')
    return ('\n'.join(roster)+'\n').encode(), ('\n'.join(recv)+'\n').encode()

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    for tasks,want in [(A,'C'),(B,'F')]:
        r,d=fixture(tasks)
        pin=sha256(r).hexdigest()
        a=score(r,d,pin)
        assert a['decision']==want and a['dominant']==['XYZ'[t[0]] for t in tasks]
        print('FIXTURE_ONLY',want,16*N,pin)
    for bad_r,bad_d,reason in [
        (r+b'\n',d,'roster digest'),
        (r,d.replace(b'\n0,ff,',b'\nc,ff,',1),'membership'),
        (r,d.replace(b'\n0,ff,0,',b'\n0,ff,1,',1),'binding'),
        (r,d.replace(b'\n1,ff,',b'\n0,ff,',1),'membership'),
        (r,d.replace(b'\n0,ff,',b'\n0,xf,',1),'membership'),
        (r,d.replace(b'0'*63+b'1\n',b'0'*64+b'\n',1),'receipt'),
        (r,d[:d.rfind(b'\n',0,len(d)-1)+1],'missing')]:
        try: score(bad_r,bad_d,pin)
        except ValueError as e: assert str(e)==reason
        else: raise AssertionError(reason)
    print('MALFORMED_REJECTED',7)

