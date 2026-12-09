#!/usr/bin/env python3
"""Independent completion oracle and exact objective-audit checks."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product


def choices(xs):
    for k in range(len(xs)+1):
        yield from (frozenset(x) for x in combinations(xs,k))


def components(vertices, edge_and_cost, audited):
    adj = {v:[] for v in vertices}
    for k,(i,j,_) in enumerate(edge_and_cost):
        if k not in audited:
            adj[i].append(j)
            adj[j].append(i)
    unused = set(adj)
    groups = []
    while unused:
        u=unused.pop()
        chunk={u}
        stack=[u]
        while stack:
            v=stack.pop()
            for w in adj[v]:
                if w in unused:
                    unused.remove(w)
                    chunk.add(w)
                    stack.append(w)
        groups.append(chunk)
    return groups


def split(rows, cols, edges, colors, costs):
    assert len(edges)==len(costs)
    graph=[]
    for (i,j),c in zip(edges,costs):
        graph.append(((0,i) if i else (2,colors[j]),(1,j),c))
    terminals={(2,colors[j]) for i,j in edges if i==0}
    vertices={(0,i) for i in range(1,rows)} | {(1,j) for j in range(cols)} | terminals
    return vertices, graph, terminals


def safe(groups, terms):
    return all(len(x & terms)<=1 for x in groups)


def min_cut(vertices, graph, terms):
    """Exact two-color max-flow/min-cut, integer audit costs."""
    assert len(terms)==2
    source,sink=tuple(terms)
    res={v:{} for v in vertices}
    start={v:{} for v in vertices}
    for a,b,w in graph:
        res[a][b]=res[a].get(b,0)+w
        res[b][a]=res[b].get(a,0)+w
        start[a][b]=res[a][b]
        start[b][a]=res[b][a]
    flow=0
    while True:
        visited={source:None}
        queue=deque([source])
        while queue:
            a=queue.popleft()
            for b,w in res[a].items():
                if w>0 and b not in visited:
                    visited[b]=a
                    queue.append(b)
        if sink not in visited:
            break
        cursor=sink
        hops=[]
        while cursor!=source:
            u=visited[cursor]
            hops.append((u,cursor))
            cursor=u
        extra=min(res[u][v] for u,v in hops)
        for u,v in hops:
            res[u][v]-=extra
            res[v][u]+=extra
        flow+=extra
    for u in vertices:
        b=sum(start[u][v]-res[u][v] for v in start[u])
        assert b== (flow if u==source else -flow if u==sink else 0)
        assert all(abs(start[u][v]-res[u][v])<=start[u][v] for v in start[u])
    selected=frozenset(k for k,(i,j,_) in enumerate(graph) if (i in visited)!=(j in visited))
    assert sum(graph[k][2] for k in selected)==flow
    assert safe(components(vertices,graph,selected),terms)
    return flow,selected


def margins(rows, cols, edges, x):
    R=[0]*rows
    C=[0]*cols
    for (i,j),p in zip(edges,x):
        R[i]+=p
        C[j]+=p
    return R,C


def reference_score(edges, x, colors):
    result=[0]*max(max(colors,default=0)+1,1)
    for (i,j),p in zip(edges,x):
        if i==0:
            result[colors[j]]+=p
    return result


def recover_scores(rows, cols, edges, colors, costs, audit_values, truth_margins):
    """No guessed hidden labels: use only marginals and audited counts."""
    vertices,graph,terms=split(rows,cols,edges,colors,costs)
    chunks=components(vertices,graph,audit_values)
    assert safe(chunks,terms)
    R,C=map(list,truth_margins)
    result=[0]*max(max(colors,default=0)+1,1)
    for k,value in audit_values.items():
        i,j=edges[k]
        R[i]-=value
        C[j]-=value
        if i==0:
            result[colors[j]]+=value
    for chunk in chunks:
        net_total=sum(C[j] for typ,j in chunk if typ==1)-sum(R[i] for typ,i in chunk if typ==0)
        tags=chunk&terms
        if not tags:
            assert net_total==0
        else:
            _,color=next(iter(tags))
            assert net_total>=0
            result[color]+=net_total
    return result


def combinatorial_atlas(rows, cols):
    ambient=tuple(product(range(rows),range(cols)))
    support_checks,objective_checks,cuts_checked,reconstruction_checks=(0,)*4
    for support in choices(tuple(range(len(ambient)))):
        support_checks+=1
        edges=[ambient[k] for k in sorted(support)]
        x0=(1,)*len(edges)
        truth=margins(rows,cols,edges,x0)
        xs=[x for x in product(range(3),repeat=len(edges)) if margins(rows,cols,edges,x)==truth]
        pending=[(audit,[x for x in xs if all(x[k]==1 for k in audit)])
                 for audit in choices(tuple(range(len(edges))))]
        costs=[1+(i+2*j)%3 for i,j in edges]
        for colors in product(range(3),repeat=cols):
            vertices,graph,terms=split(rows,cols,edges,colors,costs)
            ref=reference_score(edges,x0,colors)
            cheapest=None
            for audit,remain in pending:
                cuts=safe(components(vertices,graph,audit),terms)
                const=all(reference_score(edges,x,colors)==ref for x in remain)
                assert cuts==const
                objective_checks+=1
                if cuts:
                    paid=sum(costs[k] for k in audit)
                    cheapest=paid if cheapest is None else min(cheapest,paid)
                    reported=recover_scores(rows,cols,edges,colors,costs,
                                            {k:1 for k in audit},truth)
                    assert reported==ref
                    reconstruction_checks+=1
            if len(terms)==2:
                cut,audit=min_cut(vertices,graph,terms)
                assert cut==cheapest
                cuts_checked+=1
    print(f"{rows}x{cols}: {support_checks} supports, {objective_checks} objectives/audits vs direct truth worlds, "
          f"{reconstruction_checks} exact reconstructions, {cuts_checked} weighted two-color flow-cut matches")


def star_capacity_case():
    n=6
    edges=tuple(product(range(2),range(n)))
    w=8*n
    new=tuple(F(2*n+j,w) for j in range(1,n))+(F(3,4),)
    parent=sum(new)/n
    assert parent==F(5,16)+F(7,16*n)<F(1,2)
    x=tuple(int(w*new[j]) for _,j in edges)
    truth=margins(2,n,edges,x)
    assert all(0<c<w for c in x)
    assert all(F(c,n*w)==parent for c in truth[0])
    assert all(F(c,2*w)==new[j] for j,c in enumerate(truth[1]))
    assert len(set(2*(q-parent) for q in new))==n
    colors_accuracy=(0,)*(n-1)+(1,)
    colors_both=tuple(range(n))
    exact_values=[]
    for colors,expected in ((colors_accuracy,1),(colors_both,n-1)):
        costs=(1,)*len(edges)
        vertices,graph,terms=split(2,n,edges,colors,costs)
        candidate=None
        for audit in choices(tuple(range(len(edges)))):
            if safe(components(vertices,graph,audit),terms):
                candidate=audit
                break  # audited sets yielded in ascending unit cost
        assert candidate is not None and len(candidate)==expected
        recovered=recover_scores(2,n,edges,colors,costs,{k:x[k] for k in candidate},truth)
        assert recovered==reference_score(edges,x,colors)
        def correct(p,y):
            return int((p>=F(1,2))==bool(y))
        for kind in (("accuracy",) if colors==colors_accuracy else ("accuracy","brier")):
            g=(lambda q,y: F(correct(q,y)-correct(parent,y))) if kind=="accuracy" else (lambda q,y: (parent-y)**2-(q-y)**2)
            const=sum(w*g(q,0) for q in new)
            slopes={color:g(q,1)-g(q,0) for q,color in zip(new,colors)}
            assert all(slopes[color]==g(q,1)-g(q,0) for q,color in zip(new,colors))
            solved=(const+sum(slopes[c]*recovered[c] for c in slopes))/(n*w)
            direct=sum((w-x[j])*g(q,0)+x[j]*g(q,1) for j,q in enumerate(new))/(n*w)
            assert solved==direct
            exact_values.append((kind,str(solved)))
    assert exact_values[0] == exact_values[1] == ("accuracy","1/12")
    print(f"calibrated K2,{n}: accuracy needs 1 exact audit; accuracy+Brier needs {n-1}; recovered {exact_values[1:]}")
    weighted=0
    for n in range(2,5):
        edges=tuple(product(range(2),range(n)))
        for colors in product(range(3),repeat=n):
            for left,right in ((tuple(range(1,n+1)),(5,)*n),((3,)*n,tuple(range(4,4-n,-1)))):
                pn=[min(l,r) for l,r in zip(left,right)]
                expected=sum(pn)-max(sum(pn[j] for j in range(n) if colors[j]==c) for c in range(3))
                v,g,t=split(2,n,edges,colors,left+right)
                actual=min(sum((left+right)[k] for k in s) for s in choices(tuple(range(2*n)))
                           if safe(components(v,g,s),t))
                assert expected==actual
                weighted+=1
    print(f"{weighted} unequal-cost path-family optima agree with exhaustive audit subsets")


def separation_examples():
    k=16
    edges=tuple(product(range(k),range(k)))+((0,k),(1,k))
    colors=(0,)*k+(1,)
    costs=(1,)*len(edges)
    v,g,t=split(k,k+1,edges,colors,costs)
    assert len(components(v,g,frozenset()))==1
    assert min_cut(v,g,t)[0]==1
    assert len(edges)-(k+k+1)+1==(k-1)**2+1==226
    print("16x16 monochrome core plus one mixed-color detour: one audited cell vs 226 for full table")

    # At a returned saturation value, structural cut necessity can disappear.
    edges=tuple(product(range(2),range(2)))
    x=(2,2,0,0)
    assert [a for a in product(range(3),repeat=4)
            if margins(2,2,edges,a)==margins(2,2,edges,x)]==[x]
    v,g,t=split(2,2,edges,(0,1),(1,)*4)
    assert min_cut(v,g,t)[0]==1
    print("saturated margins: realized exact objective needs zero, conservative interior graph needs one")


if __name__=="__main__":
    combinatorial_atlas(2,3)
    combinatorial_atlas(3,3)
    star_capacity_case()
    separation_examples()

