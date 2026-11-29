#!/usr/bin/env python3
"""Original sensor/target entry points; polynomial quadrature diagnostics and
actual positive-volume source boxes. The proof is continuous, not a finite-source code.
"""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
from itertools import product
import json,random,platform


def F(s,delta): return s+delta*s.exp()
def evaluate(p,y): return p[0]+p[1]*y+p[2]*y*y
def smooth(p,mu,sigma): return evaluate(p,mu)+p[2]*sigma*sigma
def slope(p,mu): return p[1]+2*p[2]*mu

def observe(state,a,sigma,Z):
    s,v,z=state
    return v-a*s+sigma*Z


def gaussian_identity():
    rng=random.Random(2026112901);largest=D(0);cases=0;calls=0
    nodes=[-D(3).sqrt(),D(0),D(3).sqrt()];weights=[D(1)/6,D(2)/3,D(1)/6]
    examples=[]
    for power in (8,24,64):
        sigma=D(2)**-power
        for scale in (D('1e-20'),D(1),D('1e8'),D('1e30')):
            for _ in range(18):
                state=tuple(D(rng.randrange(1,600000))/1000000 for _ in range(3))
                a=D(rng.randrange(1000001))/1000000;t=D(rng.randrange(1000001))/1000000
                delta=D(rng.randrange(1000001))/1000000
                p=tuple(scale*D(rng.randrange(-1000000,1000001))/1000000 for _ in range(3))
                mu=state[1]-a*state[0];target=state[2]-t*F(state[0],delta)
                risk=sum((w*(evaluate(p,observe(state,a,sigma,n))-target)**2 for w,n in zip(weights,nodes)),D(0));calls+=3
                mean=smooth(p,mu,sigma);identity=(mean-target)**2+sigma*sigma*slope(p,mu)**2+2*sigma**4*p[2]**2
                err=abs(risk-identity)/(1+abs(identity));largest=max(largest,err);assert err<D('1e-70');cases+=1
        # Vertex controls: small derivative alone does not remove quadratic noise.
        mu=D('.271');target=D('.37')
        for gamma in (D(0),D('0.25'),D(1),D('1e8')):
            p=(target+gamma*mu*mu-gamma*sigma*sigma,-2*gamma*mu,gamma)
            state=(D('.2'),mu,D('.37'));a=D(0)
            risk=sum((w*(evaluate(p,observe(state,a,sigma,n))-target)**2 for w,n in zip(weights,nodes)),D(0));calls+=3
            exact=2*gamma**2*sigma**4
            assert abs(smooth(p,mu,sigma)-target)<D('1e-80') and slope(p,mu)==0
            assert abs(risk-exact)<D('1e-70')*(1+exact)
            examples.append({'sigma_power':-power,'gamma':str(gamma),'risk_over_sigma_fourth':str(risk/sigma**4),'predicted_ratio':str(2*gamma**2)})
    return {'random_coefficient_cases':cases,'one_read_calls':calls,'max_scaled_identity_error':str(largest),'vertex_controls':examples,
      'scope':'3-node standard-normal quadrature is algebraically exact through degree 5; Decimal evaluations are diagnostics, not interval-certified proofs'}


def positive_boxes():
    out=[];s0=D('.25');v0=D('.3');z0=D('.55');L=D(2).ln()
    actions=[(D(0),D(0)),(D(1),D(1)),(D(0),D(1)),(D('1e-30'),D(0)),(D('.4'),D('.400000000000000000001'))]
    for power,delta,gamma,a in product((8,24), (D(0),D(1)),(D(0),D(1),D('1e16')),actions):
        sigma=D(2)**-power;r=sigma*sigma;E=4*r;g0=gamma;g1=-gamma
        ps=[]
        for t,ac,g,der in [(D(0),a[0],g0,D('.125')),(D(1),a[1],g1,D('-.125'))]:
            mu=v0-ac*s0;beta=der-2*g*mu;target=z0-t*F(s0,delta)
            alpha=target-beta*mu-g*mu*mu-g*sigma*sigma;ps.append((alpha,beta,g))
        eta=r/(100*(1+abs(gamma)));etaz=r/100
        assert 0<s0-eta<s0+eta<L and 0<v0-eta<v0+eta<L and 0<z0-etaz<z0+etaz<1
        # Analytic whole-box guard: every mean moves <=2eta, slopes remain <1/4,
        # and target movement uses F'<=3. This covers interiors, not only corners.
        assert D('.125')+4*abs(gamma)*eta<D('.25')
        assert D('3.5')*eta+etaz<E
        for es,ev,ez in product((D(-1),D(0),D(1)),repeat=3):
            s=s0+es*eta;v=v0+ev*eta;z=z0+ez*etaz
            for t,ac,p in [(D(0),a[0],ps[0]),(D(1),a[1],ps[1])]:
                mu=v-ac*s
                assert abs(smooth(p,mu,sigma)-(z-t*F(s,delta)))<=E
                assert abs(slope(p,mu))<=D('.25')
        mass=((s0+eta).exp()-(s0-eta).exp())*((v0+eta).exp()-(v0-eta).exp())*2*etaz
        assert 0<mass<=2048*L*r*r
        out.append({'sigma_power':-power,'delta':str(delta),'gamma_magnitude':str(gamma),'actions':list(map(str,a)),
          'actual_source_mass':str(mass),'full_box_slope_and_bias_guard':True,
          'scope':'necessary-good-event box; large gamma may violate the separate curvature risk budget'})
    return {'positive_volume_fixtures':len(out),'point_checks':len(out)*27*2,'fixtures':out}


class DirectCoordinates:
    def __init__(self,r,delta):self.r=r;self.delta=delta;self.step=r/2;self.calls=0
    def encode(self,state):
        s,v,z=state
        return tuple(int((x/self.step+D('.5')).to_integral_value(rounding=ROUND_FLOOR)) for x in (z,F(s,self.delta)))
    def action_and_quad(self,msg,t):
        zq,uq=(D(k)*self.step for k in msg)
        return D(0),(zq-t*uq,D(0),D(0))
    def answer(self,msg,t,state,sigma,Z):
        a,p=self.action_and_quad(msg,t);y=observe(state,a,sigma,Z);self.calls+=1
        return evaluate(p,y)


def upper_entrypoint():
    rng=random.Random(2026112902);L=D(2).ln();runs=[]
    queries=[D(0),D('.5'),D(1),D(2).sqrt()-1,D(1).exp()-2,D('.314159265358979323846')]
    states=list(product((D(0),L/2,L), (D(0),L/2,L), (D(0),D('.5'),D(1))))
    states += [(L*D(rng.randrange(10**6))/10**6,L*D(rng.randrange(10**6))/10**6,D(rng.randrange(10**6))/10**6) for _ in range(40)]
    for k,delta in product((8,24,64),(D(0),D('.125'),D(1))):
        r=D(2)**-k;sigma=r.sqrt();codec=DirectCoordinates(r,delta);maxerr=D(0);seen=set()
        bound_z=int((1/codec.step).to_integral_value(rounding=ROUND_CEILING))+2
        bound_u=int((3/codec.step).to_integral_value(rounding=ROUND_CEILING))+2
        N=bound_z*bound_u;bits=(N-1).bit_length()
        for state in states:
            msg=codec.encode(state);seen.add(msg);assert 0<=msg[0]<bound_z and 0<=msg[1]<bound_u
            for t,Z in product(queries,(D('-1e30'),D(-8),D(0),D(8),D('1e30'))):
                answer=codec.answer(msg,t,state,sigma,Z);truth=state[2]-t*F(state[0],delta)
                err=abs(answer-truth)/r;assert err<=D('.5')+D('1e-70');maxerr=max(maxerr,err)
        runs.append({'r_power':-k,'delta':str(delta),'one_read_calls':codec.calls,'tested_messages':len(seen),
          'certified_message_alphabet_upper_bound':str(N),'fixed_length_bits_upper_bound':bits,'log2_inverse_epsilon':2*k,'max_error_over_r':str(maxerr)})
    return {'scope':'full-source direct-coordinate code; all-real-query error is proved, finite entry-point executions are diagnostics','runs':runs}


if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=110
        print(json.dumps({'python':platform.python_version(),'decimal_precision':110,
          'gaussian_identity':gaussian_identity(),'positive_boxes':positive_boxes(),'upper_code':upper_entrypoint()},indent=2))
