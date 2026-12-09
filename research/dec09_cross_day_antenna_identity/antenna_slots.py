"""Audit session-local DICHASUS channel IDs against published physical slots."""
import json
DAY1 = [[6,2,16,18,28,5,10,14],[24,8,22,15,30,26,21,25],[3,7,1,12,0,13,31,29],[20,11,9,27,19,4,23,17]]
CF12 = [[4,1,11,13,20,3,5,9],[None,None,16,10,22,None,15,18],[2,None,0,7,None,8,23,21],[None,6,None,19,14,None,17,12]]
CF13 = [[3,1,10,12,17,2,4,8],[None,None,14,9,19,None,13,16],[None,None,0,6,None,7,20,18],[None,5,None,None,None,None,15,11]]
SESSIONS = {"cf0x": DAY1, "cf12": CF12, "cf13": CF13}
ARRAYS = "ABCD"
def slotmap(rows):
    return {(a,s):i for a,row in zip(ARRAYS,rows) for s,i in enumerate(row,1) if i is not None}
def owners(rows):
    m=slotmap(rows); rev={i:s for s,i in m.items()}
    assert sorted(rev)==list(range(len(m)))
    return rev
def compare(src_rows,dst_rows):
    src,dst=slotmap(src_rows),slotmap(dst_rows)
    src_rev=owners(src_rows); owners(dst_rows)
    slots=[]
    for s in sorted(src.keys() & dst.keys()):
        wrong=src_rev.get(dst[s]); assert wrong is not None
        slots.append({"physical_slot":f'{s[0]}{s[1]}',"src_index":src[s],"dst_index":dst[s],"naive_src_slot":f'{wrong[0]}{wrong[1]}',
                      "same_slot_by_index":wrong==s,"same_array_by_index":wrong[0]==s[0]})
    held={d["src_index"] for d in slots if d["physical_slot"][0]=="D"}
    naive_d=sorted(d["dst_index"] for d in slots if d["physical_slot"][0]!="D" and d["naive_src_slot"][0]=="D")
    return {"naive_ABC_indices_really_in_source_D":naive_d,
            "naive_ABC_indices_in_common_source_D_target":sorted(held.intersection(naive_d)),
            "matched_slot_count_by_array":dict((a,sum(d["physical_slot"][0]==a for d in slots)) for a in ARRAYS),
            "same_slot_by_index":sum(d["same_slot_by_index"] for d in slots),
            "wrong_array_by_index":sum(not d["same_array_by_index"] for d in slots),"pairs":slots}
if __name__=='__main__':
    results={f'{s}->{d}': compare(SESSIONS[s],SESSIONS[d]) for s,d in [("cf0x","cf12"),("cf0x","cf13"),("cf12","cf13")]}
    assert [results[k]["same_slot_by_index"] for k in results]==[0,0,2]
    assert [results[k]["wrong_array_by_index"] for k in results]==[17,16,15]
    assert results["cf0x->cf13"]["naive_ABC_indices_in_common_source_D_target"]==[17]
    assert results["cf12->cf13"]["naive_ABC_indices_in_common_source_D_target"]==[6,12,17]
    print(json.dumps(results,indent=2))
