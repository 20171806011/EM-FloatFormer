import json
n=15; d=4
def off(s):return 0 if not s else 1<<(s-1)
def enc(s,u):return (7 if u else 0)^off(s)
states={enc(s,u) for s in range(4) for u in range(2)}
assert len(states)==8
moves=[(enc(s,u)^enc(s^v,u)).bit_count() for s in range(4) for u in range(2) for v in range(1,4)]
for s in range(4):
    for u in range(2):
        z=enc(s,u); center=int(z.bit_count()>=2)
        assert ((z^(7 if center else 0)).bit_length(),center)==(s,u)
print(json.dumps({"physical_cells":n,"redundant_cells":0,"uncoded_cells":n-6,
                  "audited_local_updates":len(moves),"product_worst_writes":2*max(moves),
                  "product_read_cap":3,"two_write_read_lower_bound_any_redundancy":1<<(d-1)},separators=(",",":")))
