import itertools,math,json
rows=[]
for d in (4,6,8,10):
    q=d//2
    depths=[]
    for members in itertools.combinations(range(d),q):
        membership=set(members)
        counts=[0,0]
        for j in range(d):
            counts[j in membership]+=1
            if q in counts:
                depths.append(j+1)
                break
    support=math.factorial(q)**2
    count=math.factorial(d)
    k=0
    while (1<<k)*support<count:k+=1
    assert len(depths)*support==count
    rows.append([d,len(depths),k,max(depths)])
assert rows==[[4,6,3,3],[6,20,5,5],[8,70,7,7],[10,252,8,9]]
print(json.dumps(rows))
