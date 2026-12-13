"""Independent exact witness, dual certificates, occupancy and physical score checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
import json

def check(ok):
    if not ok:
        raise ArithmeticError("typed EBQ exact check failed")

def make(g,B):
    """Underlying x only; each physical arm is available for both d values."""
    n=g*g
    supports={}
    index={}
    def add(i,pts):
        s=tuple(sorted(pts))
        check(s==tuple(sorted(set(s))) and s not in index)
        check(0<=s[0]<=s[-1]<2*g**3)
        index[s]=i
        supports[i,s]=None
    for i in range(g):
        if not B:
            for e,u,z in product(range(2),range(g),range(g)):
                add(i,(2*n*((u+i*t)%g)+e*n+t*g+z for t in range(g)))
        else:
            for start in range(2*n):
                add(i,(2*n*i+(start+t)%(2*n) for t in range(g)))
        for row in range(g):
            if B and row==i:
                continue
            for j,c in product(range(n),range(g if B else g-1)):
                add(i,(2*n*row+j,2*n*row+n+(j+i*g+c)%n))
    return list(supports)

def tables(g,B):
    arms=make(g,B)
    count=Counter((i,len(s)) for i,s in arms)
    cells=Counter((i,x) for i,s in arms for x in s)
    for i in range(g):
        check(count[i,2]==g**3*(g-1) and count[i,g]==2*g**2)
        check(all(cells[i,x]==g for x in range(2*g**3)))
    # For each nonempty palette in ONE d layer, compute a primal disjoint
    # physical cover and a fractional dual directly from its incidence lists.
    menus={}
    inspected=0
    for k in range(1,g+1):
        for palette in combinations(range(g),k):
            weights=[2 if not B or x//(2*g*g) in palette else g
                     for x in range(2*g**3)]
            wide=[]
            narrow=[]
            for i,s in arms:
                if i not in palette:continue
                inspected+=1
                check(sum(weights[x] for x in s)<=2*g)
                if not B:
                    if i==palette[0] and len(s)==g:wide.append((i,s))
                elif len(s)==g:
                    # The disjoint aligned starting positions in the cycle.
                    if list(s)==list(range(s[0],s[0]+g)) and s[0]%g==0:
                        wide.append((i,s))
                elif i==palette[0] and s[0]//(2*g*g) not in palette:
                    if (s[1]-s[0])%(g*g)==i*g:narrow.append((i,s))
            flat=[x for _,s in wide+narrow for x in s]
            check(sorted(flat)==list(range(2*g**3)))
            check(sum(weights)==2*g*(len(wide)+len(narrow)))
            check(len(wide)+len(narrow)==(2*g*k+g*g*(g-k) if B else 2*g*g))
            menus[palette]=(wide,narrow)
    # All pairs of nonempty d palettes; different d cost distinct rows and words.
    minM={}
    for a0,a1 in product(menus,repeat=2):
        price=sum(len(t) for a in (a0,a1) for t in menus[a])
        P=len(a0)+len(a1)
        minM[P]=min(minM.get(P,price),price)
    check(all(minM[P]==(2*g*P+g*g*(2*g-P) if B else 4*g*g) for P in minM))
    return dict(arms=len(arms),supports=len(set(s for _,s in arms)),dual_rows=inspected,
                palette_pairs=len(menus)**2,exact_M_by_P=[minM[P] for P in range(2,2*g+1)]),menus

def masks(g):
    return list(product((-1,1),repeat=g))

def physical(g):
    """Sum over hidden V and U, conditional on a positive-support one-bit receipt."""
    signs=masks(g)
    target={(s,v):sum(x*y for x,y in zip(s,v)) for s in signs for v in signs}
    words={}
    rows=latent_paths=0
    for d,i,b in product((0,1),range(-1,g),(-1,1)):
        prior=(1,) if d else (-1,1)
        posterior=[]
        for u,v in product(prior,signs):
            w=2 if i<0 else (3 if u*v[i]==b else 1)
            posterior.append((w,u,v))
        mass=sum(w for w,_,_ in posterior)
        check(mass==2*len(posterior))
        out=[]
        for kind,s in product((0,1),signs):
            rows+=1
            m1=m2=0
            for w,u,v in posterior:
                val=target[s,v]*(1 if kind else u)
                m1+=w*val
                m2+=w*val*val
                latent_paths+=1
            active=i>=0 and (not kind or d)
            check(m2==mass*g)
            check(2*m1==(mass*b*s[i] if active else 0))
            mean=F(m1,mass)
            price=g-F(1,8)
            best_numeric=g-mean*mean
            check((best_numeric<price)==bool(active) and abs(best_numeric-price)==F(1,8))
            if i>=0:
                out.append(int(2*mean) if active else None)
        if i>=0:words[d,i,b]=tuple(out)
    check(len(set(words.values()))==4*g)
    own=[]
    for key,u in words.items():
        d,i,b=key
        v=words[d,i,-b]
        check(all((x is None and y is None) or (x is not None and x==-y) for x,y in zip(u,v)))
        for k,w in words.items():
            if key==k:continue
            dist=sum(x!=y for x,y in zip(u,w))
            check(dist*4>=len(w))
            own.append(dist)
    return dict(posterior_rows=rows,latent_paths=latent_paths,distinct_words=len(set(words.values())),
                closest_fraction=str(F(min(own),len(next(iter(words.values()))))),
                max_single_question_alphabet=max(len(set(col)) for col in zip(*words.values())))


def rotate(p,g,t):
    return tuple(sorted((j+t)%g for j in range(p)))

def partial(g,B,menus):
    """Expand actual cyclic schedules on g=3; larger cases sum inclusion counts."""
    H=4*g**3
    W=4*g*g
    checks=seeds=0
    witness={}
    for P in (range(2,2*g+1) if B else [2]):
        threshold=(2*g*P+g*g*(2*g-P) if B else W)
        capacities=range(1,threshold+2) if g==3 else sorted({1,2,2*g*P-1,2*g*P,
                                             2*g*P+1,W-1,W,W+1,threshold-1,threshold,threshold+1})
        for M in capacities:
            checks+=1
            hits=[0]*H
            size=0
            score=(min(H,g*M,2*M+2*g*(g-2)*P) if B else min(H,g*M))
            for flip,t0,t1 in (product((0,1),range(g),range(g)) if B else [(0,0,0)]):
                k=P//2 if not flip else P-P//2
                picks=(rotate(k,g,t0),rotate(P-k,g,t1))
                wide,narrow=[],[]
                for d,p in enumerate(picks):
                    for block,slots in zip(menus[p],(wide,narrow)):
                        slots.extend((d,i,s) for i,s in block)
                fixed,rolled=([],wide) if M<=len(wide) else (wide,narrow)
                need=min(M-len(fixed),len(rolled))
                # Always use one choice of translation when no slots remain.
                n=max(1,len(rolled))
                size+=n
                seeds+=n
                if g==3:
                    for start in range(n):
                        active=fixed+(rolled+rolled)[start:start+need]
                        check(len(active)<=M and len({(d,i) for d,i,s in active})<=P)
                        union={2*g**3*d+x for d,i,s in active for x in s}
                        check(len(union)==score)
                        for x in union:hits[x]+=1
                else:
                    for slots,mult in ((fixed,n),(rolled,need)):
                        for d,i,s in slots:
                            for x in s:hits[2*g**3*d+x]+=mult
            check(min(hits)==max(hits) and H*hits[0]==size*score)
            if P==2 and M==W:
                witness=dict(M=M,L=2*P,uniform_hit=str(F(hits[0],size)),
                             lower_risk=str((1-F(hits[0],size))/128))
    return dict(envelopes=checks,represented_tables=seeds,explicitly_expanded=(g==3),
                common_cut=witness)

def overlap():
    # A separate one-query example: h=0,1; Bernoulli hidden sign coded as 0/1;
    # independent noise p=1/4; target latent bit + h/2.
    words=[]
    for h in (0,1):
        row=[]
        for b in (0,1):
            wt=lambda x:3 if x==b else 1
            row.append(sum((F(x)+F(h,2))*wt(x) for x in (0,1))/4)
        words.append(row)
    check(words[0]!=words[1] and len(set(sum(words,[])))==3 and words[0][1]==words[1][0])
    return [[str(z) for z in row] for row in words]

def sealed(g,B,menus,P):
    """Compile complete deterministic policies, inspect one shared terminal address across all q."""
    H=4*g**3
    z_of_h={}
    tables=[]
    keys={}
    letters=[]
    ss=masks(g)
    for d in (0,1):
        # A can use the same single channel on both reference layers.
        palette=tuple(range(P//2 if not d else P-P//2))
        for bucket in menus[palette]:
            for i,s in bucket:
                z=len(tables)
                edge=[]
                for b in (-1,1):
                    key=d,i,b
                    if key not in keys:
                        keys[key]=len(letters)
                        letters.append(tuple((b*v[i],b*v[i] if d else None) for v in ss))
                    edge.append(keys[key])
                tables.append((i,s,edge))
                for x in s:
                    h=d*2*g**3+x
                    check(h not in z_of_h)
                    z_of_h[h]=z
    check(len(letters)==2*P and sorted(z_of_h)==list(range(H)))
    check(len(tables)==(2*g*P+g*g*(2*g-P) if B else 4*g*g))
    check(len(set(letters))==len(letters))
    all_rows=cost=charges=refusals=flips=ablated=0
    for h in range(H):
        d,x=divmod(h,2*g**3)
        z=z_of_h[h]
        i,s,edge=tables[z]
        check(x in s)
        passed=counter=True
        for r,b in enumerate((-1,1)):
            # Both reply branches are indexed by the SAME terminal name ell.
            ell=edge[r]
            for k,v in enumerate(ss):
                got=letters[ell][k]
                want=(b*v[i], b*v[i] if d else None)
                passed &= got==want
                for u,w in zip(got,letters[edge[1-r]][k]):
                    if u is None:
                        check(w is None)
                        refusals+=1
                    else:
                        check(u==-w)
                        flips+=1
                # Controlled failure: force d=1 onto all words, keeping channel and sign.
                bad=(got[0],got[0])
                counter &= bad==want
                charges+=sum(y!=y0 for y,y0 in zip(bad,want))
                cost+=2
        all_rows+=passed
        ablated+=counter
    check(ablated*2==H and all_rows==H and flips+refusals==cost and charges==refusals==cost//4)
    return dict(M=len(tables), L=len(letters), jointly_correct_histories=all_rows,
                letters=cost,required_flips=flips,required_abstentions=refusals,
                forced_reference_wrong_letters=charges,forced_reference_clean_histories=ablated)

def main():
    rows=[]
    for g in (3,5,7):
        w=physical(g)
        items={}
        for B in (False,True):
            table,menus=tables(g,B)
            table.update(partial(g,B,menus))
            if g==3:
                table['full_replays']=[sealed(g,B,menus,P) for P in (range(2,2*g+1) if B else [2])]
            items['concentrated' if B else 'spread']=table
        check(items['spread']['arms']==items['concentrated']['arms'])
        check(F(items['concentrated']['common_cut']['lower_risk'])>=F(1,576))
        rows.append(dict(g=g,physical=w,**items))
    print(json.dumps(dict(overlap=overlap(),rows=rows),sort_keys=True,indent=2))

if __name__=='__main__':main()
