#!/usr/bin/env python3
"""Actual continuous-source cache/query/one-read/reader reproduction.
Decimal arithmetic for the codec; SciPy quadrature only for a separately
labelled extra-information two-state Bayes diagnostic. Neither is a proof.
"""
from dataclasses import dataclass
from decimal import Decimal as D, localcontext, ROUND_FLOOR
import json, math, platform, random
from scipy.integrate import quad
from scipy.special import expit
import scipy


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def F(s):
    return s+s.exp()


def invF(u):
    s=(u-1)/D('2.5')
    for _ in range(30):
        e=s.exp()
        nxt=s-(s+e-u)/(1+e)
        if nxt==s:
            break
        s=nxt
    return s


@dataclass(frozen=True)
class Message:
    mode: int
    anchor: int
    iu: int
    iz: int
    iw: int=0


class Protocol:
    def __init__(self,power):
        self.r=D(2)**(-power)
        self.sigma=self.r.sqrt()
        self.h=self.sigma.sqrt()/2
        self.delta=self.r/64
        self.L=D(2).ln()
        self.full=floor(self.L/self.h)
        self.calls=0
    def params(self,j):
        s0=D(j)*self.h
        c=1+s0.exp()
        u0=F(s0)
        step=(F(s0+self.h)-u0)/2
        return s0,c,u0,step
    def encode(self,state):
        s,v,z=state
        assert 0<=s<=self.L and 0<=v<=self.L and 0<=z<=1
        j=floor(s/self.h)
        u=F(s)
        if j>=self.full:
            return Message(1,0,floor(u/self.delta),floor(z/self.delta))
        s0,c,u0,step=self.params(j)
        branch=int(u>=u0+step)
        return Message(0,j,floor((u-branch*step-u0)/self.delta),
                       floor((z-D(branch)*step/2)/self.delta),
                       floor((z-c*v)/(step/64)))
    def action(self,msg,t):
        return D(0)  # Chosen before the one fresh read; no hidden state input.
    def observe(self,state,a,noise):
        self.calls+=1
        s,v,z=state
        return v-a*s+self.sigma*noise
    def candidates(self,msg):
        if msg.mode:
            return [(self.delta*(D(msg.iu)+D('.5')),
                     self.delta*(D(msg.iz)+D('.5')),D(0))]
        s0,c,u0,step=self.params(msg.anchor)
        uq=u0+self.delta*(D(msg.iu)+D('.5'))
        zq=self.delta*(D(msg.iz)+D('.5'))
        wq=step/64*(D(msg.iw)+D('.5'))
        return [(uq+D(b)*step,zq+D(b)*step/2,
                 (zq+D(b)*step/2-wq)/c) for b in (0,1)]
    def decode(self,msg,t,y):
        candidates=self.candidates(msg)
        u,z,v=min(candidates,key=lambda c:abs(y-c[2]))
        return min(D(1),max(-F(self.L),z-t*u))
    def run(self,state,t,noise):
        msg=self.encode(state)  # No query available here.
        old=self.calls
        a=self.action(msg,t)
        y=self.observe(state,a,noise)
        result=self.decode(msg,t,y)
        assert self.calls==old+1
        return result,msg


def bayes_factor(standard_mean_gap):
    """Risk / target_gap^2 for an equiprobable pair, oracle knows the exact pair."""
    d=standard_mean_gap
    f=lambda z: math.exp(-z*z/2)/math.sqrt(2*math.pi)*expit(d*z-d*d/2)
    return quad(f,-12,12,epsabs=2e-13,epsrel=2e-13)[0]/2


def main():
    rng=random.Random(2026112917)
    output={'seed':2026112917,'python':platform.python_version(),'scipy':scipy.__version__,
            'precision':110,'scope':'finite continuous-state codec and oracle-pair diagnostics; no optimal-rate claim',
            'runs':[]}
    with localcontext() as ctx:
        ctx.prec=110
        for power in (64,80,96):
            P=Protocol(power)
            U=(2*(D(128)/(P.r*P.r)).ln()).sqrt()
            states=[]
            # Original compact-source boundary faces, short anchor and interiors.
            for s in (D(0),P.h,P.L,P.L-P.h/3):
                for v,z in ((D(0),D(0)),(P.L,D(1)),(P.L/3,D('.37'))):
                    states.append((s,v,z))
            for _ in range(45):
                states.append((P.L*D(str(rng.random())),P.L*D(str(rng.random())),D(str(rng.random()))))
            pairs=[]
            for _ in range(18):
                j=rng.randrange(1,P.full-1)
                s0,c,u0,step=P.params(j)
                u=u0+step*D(str(rng.uniform(.1,.9)))
                s=invF(u)
                v=P.L*D(str(rng.uniform(.26,.48)))
                z=D(str(rng.uniform(.26,.48)))
                s1=invF(u+step)
                x=(s,v,z)
                xp=(s1,v+step/(2*c),z+step/2)
                assert P.encode(x)==P.encode(xp), 'complete message must be preserved'
                pairs.append((x,xp,j))
                states.extend((x,xp))
            max_error=D(0)
            queries=[D(0),D('.5'),D(1),D(2).sqrt()-1,D(1).exp()-2,
                     D('0.123456789123456789'),D('0.876543210987654321'),D('.5')+P.sigma/(2*P.h)]
            count=0
            for x in states:
                msg=P.encode(x)
                guard=P.params(msg.anchor)[3]/(24*P.sigma) if not msg.mode else U
                noises=[D(0),D(1),D(-1),U,-U,guard,-guard]
                assert guard>=U
                for t in queries:
                    for noise in noises:
                        answer,msg2=P.run(x,t,noise)
                        assert msg==msg2
                        error=abs(answer-(x[2]-t*F(x[0])))
                        assert error<=P.delta*D('1.0000000001')
                        max_error=max(max_error,error/P.r)
                        count+=1
            diag=[]
            for x,xp,j in pairs[:3]:
                s0,c,u0,step=P.params(j)
                ds=xp[0]-x[0]
                dz=xp[2]-x[2]
                du=F(xp[0])-F(x[0])
                tau=dz/du
                def scaled(q):
                    t=tau+P.sigma*D(str(q))/du
                    mean_gap=(xp[1]-x[1]-t*ds)/P.sigma
                    return q*q*bayes_factor(float(mean_gap))
                constant,err=quad(scaled,.5,1,epsabs=1e-12)
                restricted_risk=D(str(constant))*P.sigma**3/du
                assert constant>2*math.exp(-8)/math.sqrt(2*math.pi)/32
                tstar=D('.5')+P.sigma/(2*P.h)
                star_gap=(dz-tstar*du)
                star_mean=(xp[1]-x[1]-tstar*ds)/P.sigma
                star_risk=star_gap**2*D(str(bayes_factor(float(star_mean))))
                diag.append({'synchronized_query':str(tstar),
                             'oracle_synchronized_risk_over_r2':str(star_risk/P.r**2),
                             'crossing_query':str(tau),'window_length':str(P.sigma/(2*du)),
                             'oracle_window_risk_over_r2':str(restricted_risk/P.r**2),
                             'risk_times_D_over_sigma3':constant,'quad_abs_error':err,
                             'action_zero_mean_gap_over_sigma':str((xp[1]-x[1])/P.sigma)})
            tail_bound=32*(-1/(4608*P.sigma)).exp()
            risk_upper=P.delta**2+tail_bound
            assert risk_upper<P.r**2
            output['runs'].append({'r_power_of_two':-power,'cases':count,'sensor_calls':P.calls,
                'same_message_pairs':len(pairs),'max_error_over_r':str(max_error),
                'analytic_risk_bound_over_r2_numeric':str(risk_upper/P.r**2),'oracle_pair_diagnostics':diag})
    output['total_cases']=sum(x['cases'] for x in output['runs'])
    output['total_pairs']=sum(x['same_message_pairs'] for x in output['runs'])
    print(json.dumps(output,indent=2))


if __name__=='__main__':
    main()
