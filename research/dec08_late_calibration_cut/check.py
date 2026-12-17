"""Brute-force finite model, separate from min-cut/Lean proof."""
import itertools as it
import json

shared=[(0,1),(0,2),(0,3),(1,4),(2,4),(3,4),(4,5),(4,5),(4,5)]
separate=[(0,1),(1,5),(0,2),(2,5),(0,3),(3,5),(1,4),(2,4),(3,4)]
base=[(0,1),(1,5),(0,2),(2,5),(1,3),(3,4)]

def cut(edges,n,s,t):
    return min(sum(((v>>a)^(v>>b))&1 for a,b in edges)
               for v in range(1<<n) if ((v>>s)^(v>>t))&1)

def vc(edges,n,s,t):
    nodes=set(range(n))-{s,t}
    for k in range(len(nodes)+1):
        for dead in it.combinations(sorted(nodes),k):
            live=[(a,b) for a,b in edges if a not in dead and b not in dead]
            if cut(live,n,s,t)==0:
                return k
    return None

def states(edges,n,s,t,alphabet):
    for x in it.product(range(alphabet),repeat=n-1):
        a=(0,*x)
        yield tuple((a[v]-a[u])%alphabet for u,v in edges),(a[t]-a[s])%alphabet

def ambiguous_edge(edges,n,s,t,alphabet,e,z):
    C=list(states(edges,n,s,t,alphabet))
    checked=0
    for word in it.product(range(alphabet+1),repeat=len(edges)):
        if word.count(alphabet)>z:continue
        know=set()
        for c,item in C:
            if sum(a!=b and a!=alphabet for a,b in zip(word,c))<=e:
                know.add(item)
        if len(know)>1:return True,checked+1
        checked+=1
    return False,checked

def ambiguous_relay(edges,n,s,t):
    C=list(states(edges,n,s,t,2))
    mask=[tuple(k for k,(a,b) in enumerate(edges) if i not in (a,b))
          for i in range(n) if i not in (s,t)]
    for word in it.product(range(2),repeat=len(edges)):
        know={item for c,item in C if any(all(word[i]==c[i] for i in ok) for ok in mask)}
        if len(know)>1:return True
    return False

def run():
    cases=checks=0
    for n in (2,3,4):
        ee=list(it.combinations(range(n),2))
        for sel in it.product((0,1),repeat=len(ee)):
            edges=[x for x,k in zip(ee,sel) if k]
            for s,t in it.combinations(range(n),2):
                d=cut(edges,n,s,t)
                for e,z in it.product((0,1),repeat=2):
                    a,v=ambiguous_edge(edges,n,s,t,2,e,z)
                    assert a==(d<=2*e+z)
                    cases+=1;checks+=v
    systems={}
    for name, edges in (("shared_relay",shared),("separate_relays",separate),
                        ("base",base),("targeted",base+[(0,5)]),
                        ("irrelevant",base+[(1,2)])):
        d=cut(edges,6,0,5); v=vc(edges,6,0,5)
        amb,visits=ambiguous_edge(edges,6,0,5,2,1,0)
        rel=ambiguous_relay(edges,6,0,5)
        assert amb==(d<3) and rel==(v is not None and v<3)
        systems[name]=dict(edges=len(edges),edge_cut=d,vertex_cut=v,ambiguous_one_edge=amb,
                           ambiguous_one_relay=rel)
        checks+=visits
    return dict(small_graph_queries_and_budgets=cases,received_words_checked=checks,examples=systems)

if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
