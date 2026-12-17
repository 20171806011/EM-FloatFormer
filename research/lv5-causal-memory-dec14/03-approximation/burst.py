"""Adaptive X-backlog scheduler, with a sidecar cross-check not available to the policy."""
from audit import lag


def run(n,D,L):
    S=1 << L
    r=D-L
    assert L>0 and n>=D+S-1 and r>=S-1+2*L

    def fold(t,phase,buf):
        if phase==0: return 'w',0,buf
        if phase==2*L: return 'p',0,buf
        j=(t-r-phase)//2
        pos=r-L-j-max(phase-L,0)
        assert t==r+phase+2*j and 0<=j<S
        assert pos>=0 and buf[pos:pos+L]==format(j,f'0{L}b')
        return 'b',phase,buf[:pos]+buf[pos+L:]

    def transition(t,tag,bit):
        # The only inputs here are t, the previous code, and the new
        # signal bit. The separate route cue is taken on every read.
        mode,k,buf,sign=tag
        if mode=='w':
            if t<r or (t-r)%2==1:
                side='X'
            else:
                j=(t-r)//2
                xi=j if sign else int(buf[r-L-j:r-j],2)
                assert 0<=j<=xi<S
                side='X' if xi==j else 'Y'
                if side=='X': mode='b'
        elif mode=='b':
            j=(t-r-k)//2
            pos=r-L-j-max(k-L,0)
            assert t==r+k+2*j and 0<=j<S and pos>=0
            if not sign: buf=buf[:pos]+format(j,f'0{L}b')+buf[pos:]
            side='X' if k<L else 'Y'
        else:
            assert mode=='p'
            side='Y' if t>=2*n-r or (t-r)%2==0 else 'X'
        if side=='X':
            buf+=bit
        else:
            sign=sign or ((buf[0]>bit)-(buf[0]<bit))
            buf=buf[1:]
        if mode=='b':
            if sign:
                k+=1
                if k==2*L: mode,k='p',0
            else:
                mode,k,buf=fold(t+1,k+1,buf)
        if sign: buf=''  # resolved; complete a legal burst without a payload
        return side,(mode,k,buf,sign)

    states={('w',0,'',0):(0,0,'',0,False)}
    peak=0
    edges=0
    for t in range(2*n):
        evolved={}
        for tag,(i,j,raw,sig,done) in states.items():
            assert i+j==t and (len(raw)==i-j if not sig else not raw)
            sides=set()
            for bit in '01':
                side,out=transition(t,tag,bit)
                sides.add(side)
                i2,j2=i+int(side=='X'),j+int(side=='Y')
                assert 0<=j2<=i2<=n
                raw2=raw+bit if side=='X' else raw[1:]
                sig2=sig if side=='X' or sig else (int(raw[0])-int(bit))
                assert sig2==out[-1]
                if sig2: raw2=''
                stamp=(i2,j2,raw2,sig2,done or i2-j2>=D)
                assert evolved.setdefault(out,stamp)==stamp
                edges+=1
            assert len(sides)==1
        states=evolved
        peak=max(peak,len(states))
        assert len(states)<=15*(1<<r)
    assert all(i==j==n and done and not raw for i,j,raw,_,done in states.values())
    assert {sig for _,_,_,sig,_ in states.values()}=={-1,0,1}
    print(f"Burst n={n}, D={D}, selector bits={L}, peak total names incl. cue={2*peak}, best fixed={1<<(D+1)}, checked edges={edges}.")
    return peak


def reversal():
    for a in range(1,101):
        x='XY'*(2*a)+'X'*(2*a)+'Y'*(2*a)
        y=('X'*a+'Y'*a)*4
        assert (lag(x,2*a),lag(y,2*a),lag(x,4*a),lag(y,4*a))==(1,a,2*a,a)
    print("Exclusive mode reversal: all 100 lag profiles (a=1..100) match (1,a) for mean resolution and (2a,a) for pathwise.")


def main():
    if not __debug__: raise RuntimeError("Do not disable assertions.")
    reversal()
    for n,D,L in ((5,4,1),(12,9,2),(16,9,2),(23,16,3)):
        run(n,D,L)
    print("PASS. Full reachable scheduler-state enumeration, independent raw pending-word/counter sidecar, no observation or action log in the transition.")


if __name__=="__main__": main()
