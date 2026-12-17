import itertools as it, json
from fractions import Fraction as F
POINTS=((0,1),(1,0),(1,1))
# Truth generator maps each independent true point to its orthogonal source normal.
NORMAL_FROM_TRUTH=((1,0),(0,1),(1,1))
POLICIES=('early','late_no_escrow','late_rewrite','append_cap','append_large')
FINAL=dict(zip(POLICIES,(4,4,4,4,8)))
CUT=dict(zip(POLICIES,(0,0,4,4,4))) # provisional payload only; early eventually sealed bits separate
# Conservative logical volatile registers, not inferred host RSS:
# record normal (2), point index (2), best/chosen point (2),
# dot accumulator (1), coordinate counter (1), hint (2), two control flags (2).
VOLATILE=12
def stream(normals,h,policy):
    check=read=written=peak=cut_accessible=0
    escrow=[]; archive=()
    def point(normal):
        nonlocal check
        for i,(a,b) in enumerate(POINTS):
            check+=1
            if (a*normal[0]+b*normal[1])%2==0:return i
        raise AssertionError
    visible=h if policy=='early' else None
    for i,n in enumerate(normals):
        read+=len(n)
        if i==2:
            cut_accessible=2*(len(escrow)+len(archive))
        if i==2 and policy!='early':
            visible=h
            if policy in ('late_rewrite','append_large') and h<2:
                chosen=escrow[h]
                if policy=='late_rewrite':escrow.clear()
                archive=(visible,chosen)
                written+=4
            elif policy=='late_rewrite':
                escrow.clear()
        if i<2 and policy in ('late_rewrite','append_cap','append_large'):
            escrow.append(point(n));written+=2
        if visible==i and policy!='append_cap':
            archive=(visible,point(n));written+=4
        peak=max(peak,len(escrow)*2+len(archive)*2)
    if not archive and policy=='late_no_escrow':
        archive=(h,0);written+=4
    if policy=='append_cap': archive=tuple(escrow)
    if policy=='append_large': archive=tuple(escrow)+archive
    assert 2*len(archive)==FINAL[policy] and read==8
    # Rewrite uses a 2-bit volatile selected-point handoff, then erases the escrow
    # before output commit; no persistent 8-bit coexistence at that boundary.
    return archive,(read,check,written,max(peak,2*len(archive)),cut_accessible)
def answer(archive,task,policy):
    if policy in ('append_cap','append_large') and task<2:return archive[task]
    if policy=='append_cap':return 0
    h,pt=archive[-2:]
    return pt if task==h else 0
expect={'early':(F(5,6),F(1,2)), 'late_no_escrow':(F(7,12),F(5,12)),
        'late_rewrite':(F(5,6),F(1,2)), 'append_cap':(F(2,3),F(2,3)),
        'append_large':(F(11,12),F(3,4))}
out={}
for policy in POLICIES:
    calib=shuffle=work=write=cut_sum=0
    maxwork=peak=cut_peak=0
    for truth in it.product(range(3),repeat=4):
        raw=tuple(NORMAL_FROM_TRUTH[i] for i in truth)
        for h in range(4):
            packet,(bits,dots,writes,live,cut)=stream(raw,h,policy)
            work+=dots;write+=writes;maxwork=max(maxwork,dots);peak=max(peak,live);cut_sum+=cut;cut_peak=max(cut_peak,cut)
            for j in range(4):
                ok=answer(packet,j,policy)==truth[j]
                calib+=ok*(F(3,4) if j==h else F(1,12))/4
                shuffle+=F(ok,16)
    assert (calib/81,shuffle/81)==expect[policy]
    out[policy]=dict(calibrated=str(calib/81),shuffled=str(shuffle/81),
                     raw_bits_per_run=8,provisional_cut_bits=CUT[policy],
                     final_bits=FINAL[policy],peak_persistent_bits=peak,
                     all_cut_payload_peak_bits=cut_peak,all_cut_payload_average_bits=str(F(cut_sum,324)),
                     scratch_logical_upper_bits=VOLATILE,
                     installed_point_table_bits=6,
                     average_dot_checks=str(F(work,324)),max_dot_checks=maxwork,
                     average_scheduled_payload_write_bits=str(F(write,324)))
print(json.dumps(dict(raw_roots=81,root_hint_task_crosses=1296,protocols=out),indent=2,sort_keys=True))
