from itertools import product
import json

words = list(product((1,-1), repeat=5))
out = {}
for name in ("dummy","parity"):
    old = [[0,0] for _ in range(8)]
    new = [[0,0] for _ in range(16)]
    for x,y,z,u,t in words:
        s = u if name == "dummy" else x*y*z
        a,b = int(s<0),int(s*t<0)
        for m in range(8):
            f = 1
            for i,q in enumerate((x,y,z)):
                if m & (1<<i):
                    f *= q
            old[m][a] += f
            new[m][b] += f
            new[m+8][b] += f*t
    av = [[(a+b)//2, (a+b)//2] for a,b in old]
    di = [[(a-b)//2, (b-a)//2] for a,b in old]
    assert new == av+di
    assert old[:7] == [[16,16]]+[[0,0]]*6
    assert old[7] == ([0,0] if name=="dummy" else [16,-16])
    assert new[8:15] == [[0,0]]*7 and new[15] == old[7]
    out[name]={"old_top":old[7],"new_top":new[15],
               "correct_out_of_32":16+sum(map(abs,new[15]))//2,
               "all_update_rows_agree":True}
print(json.dumps(out,separators=(",",":")))
