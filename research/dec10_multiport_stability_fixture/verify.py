#!/usr/bin/env python3
"""Numerical and exact-rational CPU witness; optional real VNA sanity replay."""
import argparse, csv, hashlib, io, itertools, json, math, zipfile
from fractions import Fraction as F
from pathlib import Path

TWO_PORT="657ab9e81e986ffc7218c430d0fbcb8235f159ff"
BLOCKS="9d6ae45b9396e4fafe21354be1cf8457f76a244a"
DATA_ZIP_MD5="0f639dcd9e125aa1af19e4e3d8b2faac"
Z0 = (F(0), F(0))
Z1 = (F(1), F(0))
J = (F(0), F(1))
NEG1=(F(-1),F(0))
NJ=(F(0),F(-1))
eta_common=F(1,1000)
eta_power=F(1,1000)

def c(a=0,b=0): return F(a),F(b)
def cadd(z,w): return z[0]+w[0],z[1]+w[1]
def cneg(z): return -z[0],-z[1]
def csub(z,w): return cadd(z,cneg(w))
def cstar(z): return z[0],-z[1]
def cmul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def cscale(a,z): return a*z[0],a*z[1]
def pwr(z): return z[0]**2+z[1]**2
def csum(zs):
    out=Z0
    for z in zs: out=cadd(out,z)
    return out
def matvec(A,z): return [csum(cmul(w,v) for w,v in zip(row,z)) for row in A]
def inner(z,w): return csum(cmul(a,cstar(b)) for a,b in zip(z,w))
def pv(A,z,idx=0): return pwr(matvec(A,z)[idx])
def q(a): return dict(exact=str(a),value=round(float(a),12))
def qc(a): return [q(x) for x in a]

def world(s, u):
    # K2,2 blocks, no relabelling. DUD scales the third registered port by d.
    x,y=((F(4,5),F(2,5)),(F(1,5),F(-2,5))) if s==1 else ((F(1,5),F(2,5)),(F(4,5),F(-2,5)))
    install=((Z0,Z0,x,y),(Z0,Z0,y,x),(x,y,Z0,Z0),(y,x,Z0,Z0))
    d=c((1-u*u)/(1+u*u),2*u/(1+u*u))
    diag=(Z1,Z1,d,Z1)
    out=[tuple(cmul(cmul(diag[i],v),diag[j]) for j,v in enumerate(row)) for i,row in enumerate(install)]
    return out,d
def edited(z,k):
    return tuple(cscale(F(1,2),v) if j==k else v for j,v in enumerate(z))
def support_products(A):
    return [[cmul(row[j],cstar(row[k])) for j,k in itertools.combinations(range(4),2)] for row in A]
def audit_sim():
    u=F(1,1000); U,d=world(1,u); V,_=world(-1,u)
    for W in (U,V):
        for j,k in itertools.product(range(4),repeat=2):
            assert W[j][k]==W[k][j] and inner(W[j],W[k])==(Z1 if j==k else Z0)
            assert (W[j][k]!=Z0)==((j<2)!=(k<2))
    assert support_products(U)==support_products(V)
    for z in itertools.product((Z1,J,NEG1,NJ),repeat=4):
        assert list(map(pwr,matvec(U,z)))==list(map(pwr,matvec(V,z)))
    common=(Z1,)*4
    C,W=matvec(U,common),matvec(V,common)
    assert C!=W and len(set(C))>1 and len(set(W))>1
    M=[cscale(F(1,2),cadd(a,b)) for a,b in zip(C,W)]
    common_sep2=max(pwr(csub(a,b)) for a,b in zip(C,W))
    old_half_gap2=max(pwr(csub(a,b)) for a,b in zip(C,M))
    assert old_half_gap2*4==common_sep2 and old_half_gap2<eta_common**2
    assert all(pwr(csub(a,b))<=eta_common**2 for a,b in zip(W,M))
    tau=F(3,8)
    rhos=[[(pv(M0,common)-pv(M0,edited(common,k))) for k in (2,3)] for M0 in (U,V)]
    decisions=[[k for k,value in zip(('W3','W4'),ds) if value>tau] for ds in rhos]
    assert decisions==[['W3'],['W4']]
    fixedmargin=min(abs(a-tau) for ds in rhos for a in ds)
    assert fixedmargin>F(11,50)
    # Both pilot options have exactly unit input power. In the both-on pilot
    # the registered d factor is de-embedded so the frozen off-diagonal
    # cross term is purely imaginary and contributes zero.
    powers={}
    for tag,z in {
        'balanced_same_active_inputs': (Z0,Z0,Z1,Z1),  # scaled by 1/sqrt2 below
        'single_input_W3': (Z0,Z0,Z1,Z0),
        'both_on_4_over_5_vs_3_over_5': (Z0,Z0,cscale(F(4,5),cstar(d)),c(F(3,5))),
        'max_imbalance_if_each_power_at_least_1_over_10': (Z0,Z0,cscale(F(3),cstar(d)),Z1), # scale powers by 1/10
    }.items():
        E=sum(map(pwr,z))
        pp=[pv(X,z)/E for X in (U,V)]
        gap=abs(pp[0]-pp[1])
        powers[tag]=dict(normalized_input_powers=[q(pwr(w)/E) for w in z],
                         P1_means=[q(v) for v in pp],gap=q(gap),max_uniform_error_strictly_less_than=q(gap/2),
                         certified_at_meter_error_1_over_1000=gap>2*eta_power,
                         midpoint_decision_threshold=q(sum(pp)/2))
    assert [v['gap']['exact'] for v in powers.values()]==['0','3/5','21/125','12/25']
    differential=(Z0,Z0,cstar(d),NEG1)
    z_norm=math.sqrt(float(sum(map(pwr,differential))))
    diff=matvec(U,differential)[0],matvec(V,differential)[0]
    gap_field=(diff[0][0]-diff[1][0])
    assert gap_field==F(6,5)
    sweep=[]
    for u0 in (F(0),F(1,10000),F(1,1000),F(1,100),F(1,10)):
        A,_=world(1,u0);B,_=world(-1,u0)
        cA,cB=matvec(A,common),matvec(B,common)
        err2=max(pwr(csub(a,b)) for a,b in zip(cA,cB))/4
        sweep.append(dict(tan_half_angle=str(u0),common_reports_can_coincide=err2<=eta_common**2,
                          exact_old_common_resolves_given_balanced_powers=u0!=0,
                          common_min_robust_error_boundary=round(math.sqrt(float(err2)),12)))
    return dict(
        evidence_class='simulated ideal passive reciprocal lossless network; formulas evaluated exactly over rational complex values',
        source_studies=[TWO_PORT,BLOCKS],physical_phase_offset_rad=round(2*math.atan(float(u)),12),
        support='fixed reciprocal K2,2, nonzero on exactly eight entries in both worlds',
        exact_unitary_symmetric_both=True,phase_sweep_reports_identical=256,
        row_off_diagonal_products_identical=True,original_balanced_power=[q(pv(X,common)) for X in (U,V)],
        coherent_common_A=list(map(qc,C)),coherent_common_B=list(map(qc,W)),coherent_common_common_report=list(map(qc,M)),
        max_common_complex_gap=round(math.sqrt(float(common_sep2)),12),
        coherent_error_radius=q(eta_common),min_coherent_error_admitting_midpoint=round(math.sqrt(float(old_half_gap2)),12),
        coherent_error_test_exact={'gap_squared':q(common_sep2),'radius_squared':q(eta_common**2),'midpoint_error_squared':q(old_half_gap2)},
        common_can_be_observationally_equal=True,two_edit_drops=[[q(v) for v in ds] for ds in rhos],threshold=q(tau),
        decisive_window_by_world=decisions,min_strict_edit_margin=q(fixedmargin),unit_energy_pilots=powers,
        coherent_differential_gap_voltage_units=round(float(gap_field)/z_norm,12),
        sensitivity_sweep=sweep)

def replay_measured(zfile):
    assert hashlib.md5(zfile.read_bytes()).hexdigest()==DATA_ZIP_MD5
    def choose(zf,path):
        raw=zf.read(path)
        rows=list(csv.DictReader(io.StringIO(raw.decode('utf-8-sig'))))
        a=min(rows,key=lambda r: (abs(F(r['frequency_GHz'])-10),F(r['frequency_GHz'])))
        return a,len(rows)
    measured=[]
    with zipfile.ZipFile(zfile) as zf:
        for design in ('D1','D2','D3'):
            a,m=choose(zf,f'measured/{design}_sum_port_drive.csv')
            b,n=choose(zf,f'measured/{design}_difference_port_drive.csv')
            assert a['frequency_GHz']==b['frequency_GHz']
            cols=('S21_dB','S31_dB','S24_dB','S34_dB')
            d=dict(zip(cols,[float(source[k]) for source,k in ((a,cols[0]),(a,cols[1]),(b,cols[2]),(b,cols[3]))]))
            ap=10**(d['S21_dB']/10); bp=10**(d['S24_dB']/10)
            measured.append(dict(design=design,frequency_GHz=float(a['frequency_GHz']),measured_rows_per_trace=[m,n],
                                 recorded_through_transmission_dB=d,
                                 port2_linear_power_from_separate_port1_port4_drives=[round(ap,9),round(bp,9)],
                                 signed_separate_drive_power_difference=round(ap-bp,9),
                                 measured_relative_phase_between_output_2_and_3_deg=[float(a['phase_difference_deg']),float(b['phase_difference_deg'])]))
    return dict(evidence_class='external measured single-port VNA drive receipts, no inferred simultaneous absolute phase or simulated label',
                archive_doi='10.5281/zenodo.23262762',authors=['Luka Podbregar','Aljaž Blatnik'],license='CC BY 4.0',
                archive_md5=DATA_ZIP_MD5,analytic_rule='select measured row nearest 10 GHz before comparing, break ties toward lower frequency; power ratio=10^(S_dB/10)',
                rows=measured,unknown=['sample-to-sample absolute instrument uncertainty','coherent same-output phase relation across sum and difference drives',
                                       'phase-diverse balanced sweep and calibrated common complex vector','matched one-window edit truth'])
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--measured-zip',type=Path);args=p.parse_args()
    print(json.dumps(dict(simulation=audit_sim(),public_measured_receipts=(replay_measured(args.measured_zip) if args.measured_zip else None)),
                     sort_keys=True,ensure_ascii=False,indent=2))
if __name__=='__main__':main()
