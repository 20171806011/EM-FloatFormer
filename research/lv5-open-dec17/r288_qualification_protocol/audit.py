import itertools,json
arms=("RAW","00","10","01","11","WRONG")
def cold(arm,t):
    if (t["root"]==t["referenceRoot"]) != (arm!="WRONG"):
        raise ValueError("reference lineage")
    route=t["repaired"] if arm in ("10","11","WRONG") else t["registry"]
    reads=[]
    def read(j):
        if reads: raise ValueError("read budget")
        reads.append(j)
        return t["archive"][j]
    return read(route if arm in ("01","11","WRONG") else 0)^t["reference"],reads
wins=dict.fromkeys(arms,0)
for root,(x,u,v,r,bad) in enumerate(itertools.product(range(2),repeat=5)):
    truth=x^r
    wins["RAW"]+=int((x^r)==truth)
    union=set()
    for arm in arms[1:]:
        wrong=arm=="WRONG"
        t=dict(root=root,archive=(u,x,v),registry=0,repaired=1,reference=bad if wrong else r,
               referenceRoot=root+32 if wrong else root)
        try: cold(arm,t|{"referenceRoot":root if wrong else root+32})
        except ValueError as e: assert str(e)=="reference lineage"
        else: raise AssertionError("lineage role not enforced")
        pred,addresses=cold(arm,t)
        wins[arm]+=int(pred==truth)
        union.update(addresses)
    assert union=={0,1}
assert list(wins.values())==[32,16,16,16,32,16]
print(json.dumps(wins,sort_keys=True))
