import json,random,itertools as I
def main():
    r=random.Random(215);d=12;truth={1,8}; wins=[]
    for n in (16,96):
        energies=[sum(r.gauss(0,2**.5 if j in truth else 1)**2 for _ in range(n))/n for j in range(d)]
        rank=sorted(range(d),key=lambda j:-energies[j])
        wins.append([n,rank[:2],rank[:5]])
    assert any(not truth<=set(b) and truth<=set(c) for _,b,c in wins)
    assert truth<=set(wins[-1][1])
    roots=list(I.product(range(2),repeat=3))
    for u in (1,2,3):
        assert len({x[:u] for x in roots})==2**u
    # Independent enumeration of all binary encoders: both target signs cannot
    # be perfectly read out of one binary label, even though either one can.
    success=[]
    for table in I.product(range(2),repeat=len(roots)):
        recover=[all(table[i]!=table[j] or roots[i][k]==roots[j][k]
                   for i in range(8) for j in range(8)) for k in range(3)]
        success.append(sum(recover))
    assert max(success)==1
    return dict(synthetic_variance_lists=wins,exhaustive_one_bit_maps=len(success),
                max_exact_coordinates_one_bit=max(success))
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
