"""Metadata-only support map for two array views and an obstacle crossover."""
import argparse,hashlib,html.parser,json,pathlib,re
from urllib.request import urlopen

PAGE="https://dichasus.github.io/datasets/data/dichasus-dcxx/"
PAGE_SHA="2e85ce422bdccee2c3ababef53a296253ee33638132c31ed3f5cbf53f49cd9bb"
RELEASE="https://doi.org/10.18419/darus-3831"
ROLES={
    "dc31":{"scene":"nw_blocker","split":"fit","north":"trainable","south":"sealed_unseen_cell"},
    "dc32":{"scene":"nw_blocker","split":"held_crossed","north":"inference_only","south":"scorer_only"},
    "dc41":{"scene":"open","split":"fit","north":"trainable","south":"trainable"},
    "dc42":{"scene":"open","split":"held_open_control","north":"inference_only","south":"scorer_only"}
}

class Text(html.parser.HTMLParser):
    def __init__(self):
        super().__init__()
        self.tokens=[]
    def handle_data(self,x):
        s=" ".join(x.split())
        if s:self.tokens.append(s)

def parse_metadata(body):
    page=body.decode()
    assert RELEASE.lower() in page.lower()
    pre=Text();pre.feed(page[:page.index("## Download")] if "## Download" in page else page[:page.index("dichasus-dc31</pre>")])
    t=" ".join(pre.tokens)
    assert "North wing antenna array" in t and "South wing antenna array" in t
    assert "64, 1024, 2" in t and "pos-tachy" in t and "gt-interp-age-tachy" in t
    assert "50.000 MHz" in t and "3.438000 GHz" in t
    chunks=list(re.finditer(r'<pre[^>]*>dichasus-(dc\d\d)</pre>',page))
    cards={}
    for a,b in zip(chunks,chunks[1:]):
        k=a[1]
        if k not in ROLES:continue
        p=Text();p.feed(page[a.start():b.start()])
        t=p.tokens
        d=t[t.index("Textual Description")+1]
        cfg=t[t.index("Configuration Variant and 3D Model")+1]
        assert '"T-Rex" trajectory' in d and 'central "lobby" area' in d
        assert "66dB RX gain" in cfg
        assert ("With north-west blocker wall" in cfg)==(ROLES[k]["scene"]=="nw_blocker")
        assert ("No blocker walls" in cfg)==(ROLES[k]["scene"]=="open")
        points,duration=t[t.index("Points")-1],t[t.index("Duration")-1]
        cards[k]={**ROLES[k],"reported_points":int(points),"reported_duration":duration,"gain_dB":66,"route_family":"T-Rex"}
    assert set(cards)==set(ROLES)
    assert cards["dc31"]["reported_points"]!=cards["dc32"]["reported_points"]
    assert cards["dc41"]["reported_points"]!=cards["dc42"]["reported_points"]
    return cards

def split_check(c):
    cs={"fit":set(),"inference":set(),"score":set()}
    for name,row in c.items():
        for view in ("north","south"):
            role=row[view]
            cell=(view,row["scene"])
            if role=="trainable":cs["fit"].add(cell)
            elif role=="inference_only":cs["inference"].add(cell)
            elif role=="scorer_only":cs["score"].add(cell)
    assert cs["fit"]=={("north","open"),("south","open"),("north","nw_blocker")}
    assert cs["score"]=={("south","open"),("south","nw_blocker")}
    assert {k for k,r in c.items() if r["split"]=="fit"}.isdisjoint({k for k,r in c.items() if "held" in r["split"]})
    # No actual labels were read in the support audit. Fixed within-session ID
    # yields the same A/B label in both orientations of a counterfactual pair.
    truth=("A","B")
    id_only={g:{"correct_per_two":sum(v==g for v in truth),"both_correct":all(v==g for v in truth)} for g in "AB"}
    assert all(d=={"correct_per_two":1,"both_correct":False} for d in id_only.values())
    return {**{k:sorted(x) for k,x in cs.items()},"synthetic_id_only_pair_sanity":id_only}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--metadata",type=pathlib.Path,default=pathlib.Path(__file__).parent/"official.html")
    p.add_argument("--download",action="store_true",help="Only fetch the HTML dataset documentation, no recordings.")
    a=p.parse_args()
    if a.metadata.exists():body=a.metadata.read_bytes()
    elif a.download:
        with urlopen(PAGE,timeout=30) as r:body=r.read(1000001)
    else:raise FileNotFoundError(a.metadata)
    if hashlib.sha256(body).hexdigest()!=PAGE_SHA:raise ValueError("publisher page differs from the audited snapshot; review before using")
    if not a.metadata.exists():a.metadata.write_bytes(body)
    cards=parse_metadata(body)
    print(json.dumps({"publisher_document":PAGE,"document_sha256":PAGE_SHA,"dataset_doi":RELEASE,
        "metadata_only":True,"whole_file_repeat_is_not_verified_hardware_or_day_independence":True,
        "physical_array_views":["north","south"],"published_record_shape":[64,1024,2],
        "runs":cards,"split_checks":split_check(cards)},indent=2,sort_keys=True))
