"""Audit both publisher manifests. No waveforms downloaded. Python standard library."""
import hashlib,json,urllib.request,sys
from concurrent.futures import ThreadPoolExecutor
COMMIT="b7f53fd3d66a7b3a102b7c3dc6c89ca15c9c6a29"
URL=("https://raw.githubusercontent.com/dichasus/dichasus.github.io/"+COMMIT+
     "/content/datasets/data/dichasus-dxxx-{}/metadata.json")
def get(tag):
    b=urllib.request.urlopen(URL.format(tag),timeout=45).read()
    return tag,(json.loads(b),hashlib.sha256(b).hexdigest())
def main():
    with ThreadPoolExecutor(2) as ex: pair=dict(ex.map(get,["complete","reduced"]))
    old,oh=pair["complete"];new,nh=pair["reduced"]
    def table(d): return {t["name"].removesuffix("-complete"):t["datapoints"] for t in d["tfrecords"]}
    o,n=table(old),table(new);assert len(o)==14 and len(n)==26 and set(o)<=set(n)
    assert sum(o.values())==old["datapoints"] and sum(n.values())==new["datapoints"]
    def layout(d):
        return {v:(s['name'],i,j) for s in d['antennas'] for i,r in enumerate(s['assignments']) for j,v in enumerate(r) if v>=0}
    a,b=layout(old),layout(new)
    same={k:next((j for j,w in b.items() if w==x),None) for k,x in a.items()}
    assert len(a)==48 and len(b)==47 and same=={k:(k if k<45 else (None if k==45 else k-1)) for k in range(48)}
    print(json.dumps({"upstream_commit":COMMIT,"metadata_sha256":{"complete":oh,"reduced":nh},
        "complete_total":sum(o.values()),"reduced_total":sum(n.values()),
        "shared_id_counts_complete_reduced":{k:[v,n[k]] for k,v in o.items()},
        "reduced_only_trajectories":sorted(set(n)-set(o)),"complete_only_rows_lower_bound":sum(max(0,v-n[k]) for k,v in o.items()),
        "removed_complete_channel":45,"two_reindexed_retained_channels":{"46":45,"47":46}},indent=2))
if __name__=="__main__":main()
