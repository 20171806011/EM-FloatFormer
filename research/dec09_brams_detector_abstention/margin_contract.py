"""Validate a prospective pretruth margin export, not a fitted abstention rule."""
import argparse,json,math,re,sys

def validated(x):
    expected={"parent_sha256","episode_id","edited_key","score_version","winner","best_other_label","best_other_tile"}
    if set(x)!=expected:raise ValueError("pretruth schema: missing/extra field")
    if not re.fullmatch(r"[0-9a-f]{64}",x["parent_sha256"]):raise ValueError("parent SHA-256")
    if not isinstance(x["episode_id"],str) or not x["episode_id"]:raise ValueError("episode ID")
    if not isinstance(x["score_version"],str) or not x["score_version"]:raise ValueError("score version")
    k=x["edited_key"]
    if type(k) is not int or k not in (0,1):raise ValueError("edited key")
    def candidate(role):
        y=x[role]
        if set(y)!={"tile","label","score"}:raise ValueError(role+" fields")
        t,l,s=y["tile"],y["label"],y["score"]
        if type(t)is not int or not 32*k<=t<32*(k+1) or l not in ("A","B"):
            raise ValueError(role+" outside scope")
        if type(s) not in (int,float) or not math.isfinite(s) or s<0:raise ValueError(role+" invalid power")
        return t,l,s
    t,l,w=candidate("winner")
    _,ll,sl=candidate("best_other_label")
    tt,_,st=candidate("best_other_tile")
    if ll==l or tt==t or w<max(sl,st):raise ValueError("rival identity/order")
    return {"episode_id":x["episode_id"],"no_positive_power":w==0,
            "label_separation":None if w==0 else 1-sl/w,
            "tile_separation":None if w==0 else 1-st/w}

def selftest():
    x={"parent_sha256":"0"*64,"edited_key":0,"episode_id":"synthetic-not-a-physical-record",
       "score_version":"synthetic","winner":{"tile":5,"label":"A","score":1},
       "best_other_label":{"tile":5,"label":"B","score":0.99},
       "best_other_tile":{"tile":6,"label":"A","score":0.125}}
    a=validated(x)
    assert a["label_separation"]<.02 and a["tile_separation"]>.8
    x["best_other_label"]["score"]=.125
    x["best_other_tile"]["score"]=.99
    b=validated(x)
    assert b["label_separation"]>.8 and b["tile_separation"]<.02
    del x["best_other_tile"]
    try:validated(x)
    except ValueError: pass
    else:raise AssertionError("winner-only margin should not validate")
    print("synthetic contract only: distinguishes label/tile risk at same winner; missing rival rejected")

if __name__=="__main__":
    P=argparse.ArgumentParser()
    P.add_argument("--self-test",action="store_true")
    a=P.parse_args()
    if a.self_test:selftest()
    else:
        for l in sys.stdin:
            if l.strip():print(json.dumps(validated(json.loads(l)),sort_keys=True))
