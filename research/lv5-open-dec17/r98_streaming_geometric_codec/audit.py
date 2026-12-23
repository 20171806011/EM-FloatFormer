import itertools as it, json
def pts(d,q):
    return [p for p in it.product(range(q),repeat=d+1) if next((v for v in p if v),0)==1]
def match(h,p,q):return sum(a*b for a,b in zip(h,p))%q==0
def compile_book(d,q,b,k):
    P=pts(d,q); domain=list(it.product(P,repeat=b))
    covered=[]
    U=set(range(len(domain)))
    subsets=[{i for i,h in enumerate(domain) if sum(match(x,y,q) for x,y in zip(h,p))>=k} for p in domain]
    T=len(subsets[0])
    assert len({len(A) for A in subsets})==1
    while U:
        j=max(range(len(domain)),key=lambda n:len(U&subsets[n]))
        assert len(U&subsets[j])*len(domain)>=T*len(U)
        covered.append(domain[j]); U-=subsets[j]
    return covered,len(domain),T
q,d,b,k=2,1,3,2
P=pts(d,q)
book,N,T=compile_book(d,q,b,k)
def encode_stream(records,h):
    rows=iter(records); archive=[h]; peak=0
    for base in range(0,len(records),b):
        buffer=[r if any(r) else P[0] for r in it.islice(rows,b)]
        peak=max(peak,len(buffer))
        if base<=h<base+len(buffer):
            index=next(i for i,p in enumerate(P) if match(buffer[h-base],p,q))
        else:
            index=next(i for i,c in enumerate(book)
                       if sum(match(y,p,q) for y,p in zip(buffer,c))>=k)
        archive.append(index)
    return archive,peak
def decode(archive,j):
    block,pos=divmod(j,b)
    h=archive[0]; idx=archive[1+block]
    return P[idx] if h//b==block else book[idx][pos]
cases=0
for records in it.product([(0,0)]+P,repeat=2*b):
    for h in range(len(records)):
        arc,peak=encode_stream(records,h)
        answers=[match(r,decode(arc,j),q) for j,r in enumerate(records)]
        assert peak==b and answers[h] and sum(answers[(1-h//b)*b:(2-h//b)*b])>=k
        cases+=1
book2,N2,T2=compile_book(1,3,2,2)
print(json.dumps(dict(books=[dict(size=len(book),catalog=N,hit_incidence=T),
                             dict(size=len(book2),catalog=N2,hit_incidence=T2)],
                      streamed_cases=cases,max_block_records=b),indent=2,sort_keys=True))
