#!/usr/bin/env python3
"""All packets are constructed in memory. No path for real captures is accepted."""
from dataclasses import replace
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

import numpy as np
from guard import ANCHORS, FIELDS, Key, Packet, Power, run
from frozen_reader import adapter, frozen

session = "constructed-path"
target = Key(session, "example-tag", 62)
prev = replace(target, superframe=61)


def rule(lo, hi, status):
    return {"lower_millidbm":lo*1000,"upper_millidbm":hi*1000,"accepted_statuses":[status]}


fake = {"schema":"rx-guard-v1","session":session,"scope":"synthetic","unit":"dBm",
        "evidence_sha256":"1"*64,
        "receivers":{
            ANCHORS[0]:{"exporter_sha256":"2"*64,"firmware_sha256":"3"*64,"calibration_sha256":"4"*64,
                        "rf_mode":"sandbox-A", "rx_power":rule(-105,-65,"accepted-rx"),
                        "fp_power":rule(-114,-69,"accepted-fp")},
            ANCHORS[1]:{"exporter_sha256":"2"*64,"firmware_sha256":"5"*64,"calibration_sha256":"6"*64,
                        "rf_mode":"sandbox-B","rx_power":rule(-106,-63,"ok"),"fp_power":rule(-112,-70,"ok")},
        }}


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def pin(x):
    # Tests explicitly act as an out-of-band approval authority for constructed packets.
    return frozenset([sha256(x).hexdigest()])


raw = canon(fake)
trust = pin(raw)


def packet(key, a, rx, fp):
    r = fake["receivers"][a]
    return Packet(key, a, "synthetic", *(r[s] for s in
        ("exporter_sha256","firmware_sha256","calibration_sha256","rf_mode")), "dBm",
        Power(str(rx),r["rx_power"]["accepted_statuses"][0]),Power(str(fp),r["fp_power"]["accepted_statuses"][0]))


def guarded(o, world, choose, read, **kw):
    audit = []

    def choose_proxy(v):
        audit.append("choose")
        return choose(v)

    def request(a):
        audit.append("request:"+a)
        sample = world[a]
        if sample == "TIMEOUT":
            raise TimeoutError
        return sample

    def read_proxy(a,v,cur):
        audit.append("readout:"+a)
        return read(a,v,cur)

    settings=dict(current=target, old=o, receipt_bytes=raw, trusted_digests=trust, mode="synthetic")
    settings.update(kw)
    ans=run(**settings,choose=choose_proxy,request_one=request,readout=read_proxy)
    return ans, audit


def bads(x):
    return [("missing_packet",None), ("wrong_receiver_or_shape",replace(x,anchor="fake")),
            ("wrong_frame",replace(x,key=replace(x.key,superframe=x.key.superframe+1))),
            ("wrong_frame",replace(x,key=replace(x.key,tag="wrong-tag"))),
            ("wrong_frame",replace(x,key=replace(x.key,session="wrong-session"))),
            ("scope_or_version",replace(x, exporter_sha256="changed")),
            ("scope_or_version",replace(x, firmware_sha256="changed")),
            ("scope_or_version",replace(x, calibration_sha256="changed")),
            ("scope_or_version",replace(x, rf_mode="changed")),
            ("scope_or_version",replace(x, scope="physical")),
            ("wrong_unit",replace(x,unit="mW")),
            ("rx_power:status_unaccepted",replace(x,rx=replace(x.rx,status="unlisted"))),
            ("fp_power:status_unaccepted",replace(x,fp=replace(x.fp,status="unlisted"))),
            ("rx_power:status_unaccepted",replace(x,rx=replace(x.rx,status=None))),
            ("fp_power:status_unaccepted",replace(x,fp=None)),
            ("rx_power:out_of_domain",replace(x,rx=replace(x.rx,value="-2147483648.000"))),
            ("fp_power:out_of_domain",replace(x,fp=replace(x.fp,value="-2147483648.000"))),
            ("rx_power:out_of_domain",replace(x,rx=replace(x.rx,value="0"))),
            ("fp_power:out_of_domain",replace(x,fp=replace(x.fp,value="-120"))),
            ("rx_power:malformed_value",replace(x,rx=replace(x.rx,value="NaN"))),
            ("rx_power:malformed_value",replace(x,rx=replace(x.rx,value="-inf"))),
            ("rx_power:malformed_value",replace(x,rx=replace(x.rx,value="-90.0001"))),
            ("rx_power:malformed_value",replace(x,rx=replace(x.rx,value=-90.0))),
            ("fp_power:malformed_value",replace(x,fp=replace(x.fp,value="")))]


def main(base):
    legacy, model=frozen(base)
    forecast, reader=adapter(base,"grid_forecast_diagnostic")
    fixed, _=adapter(base,"fixed_A")
    seeds={}
    for v in product((-99,-90,-81,-72),repeat=4):
        seeds.setdefault(forecast(v),v)
    assert set(seeds)==set(ANCHORS), seeds
    clean_cur = {a:packet(target,a,-90,-100) for a in ANCHORS}
    count={k:0 for k in ["unchanged_outputs","old_denials","current_denials","twin_unselected_worlds",
                         "absent_or_untrusted_contract","inclusive_domain_endpoints_without_clipping","valid_versions_and_authority"]}
    for expected, v in sorted(seeds.items()):
        oo=tuple(packet(prev,a,*v[2*i:2*i+2]) for i,a in enumerate(ANCHORS))
        z=legacy.feat(v)
        forecasts=[float((z@np.array(q)).sum()) for q in model["forecast"]]
        assert expected==ANCHORS[int(forecasts[1]>forecasts[0])]
        result, path=guarded(oo,clean_cur,forecast,reader)
        assert result.outcome=="ANSWER" and result.action==expected and result.read_attempts==1
        assert result.xy==tuple(legacy.outputs(ANCHORS.index(expected),v,[-90,-100],model))
        assert path==["choose","request:"+expected,"readout:"+expected]
        count["unchanged_outputs"]+=1
        f,_=guarded(oo,clean_cur,fixed,reader)
        assert f.outcome=="ANSWER" and f.action==ANCHORS[0]
        assert f.xy==tuple(legacy.outputs(0,v,[-90,-100],model))
        count["unchanged_outputs"]+=1
        for i,a in enumerate(ANCHORS):
            for why,x in bads(oo[i]):
                g,steps=guarded(oo[:i]+(x,)+oo[i+1:],clean_cur,forecast,reader)
                assert g.outcome=="ABSTAIN" and g.action is None and g.read_attempts==0 and g.xy is None
                assert g.reason=="old/"+a+"/"+why and steps==[]
                count["old_denials"]+=1
        for why,x in bads(clean_cur[expected])+[("timeout","TIMEOUT")]:
            g,steps=guarded(oo,{**clean_cur,expected:x},forecast,reader)
            assert g.outcome=="ABSTAIN" and g.action==expected and g.read_attempts==1 and g.xy is None
            assert g.reason==("current/timeout" if why=="timeout" else "current/"+expected+"/"+why)
            assert steps==["choose","request:"+expected]
            count["current_denials"]+=1
        other = ANCHORS[1-ANCHORS.index(expected)]
        for why,bad in bads(clean_cur[other])+[("timeout","TIMEOUT")]:
            g,steps=guarded(oo,{**clean_cur,other:bad},forecast,reader)
            assert (g,steps)==(result,path)
            count["twin_unselected_worlds"]+=1
            # Unselected validity also cannot change a rejected selected reading into
            # a retry (even if the other arm really was usable).
            g1,p1=guarded(oo,{**clean_cur,other:bad,expected:None},forecast,reader)
            g2,p2=guarded(oo,{**clean_cur,expected:None},forecast,reader)
            assert (g1,p1)==(g2,p2) and g1.read_attempts==1 and g1.outcome=="ABSTAIN"
            count["twin_unselected_worlds"]+=1
        info = fake["receivers"][expected]
        for side,delta in [("lower",0),("upper",0),("lower",-1),("upper",1)]:
            lim=info["rx_power"][side+"_millidbm"]
            cur=packet(target,expected, f"{(lim+delta)/1000:.3f}",-100)
            res,steps=guarded(oo,{**clean_cur,expected:cur},forecast,reader)
            assert res.outcome==("ANSWER" if delta==0 else "ABSTAIN")
            if delta:assert res.reason.endswith("out_of_domain")
            count["inclusive_domain_endpoints_without_clipping"]+=1
    oo=tuple(packet(prev,a,-91,-100) for a in ANCHORS)
    duplicated=raw[:-1]+b',"unit":"dBm"}'
    reversed_interval=json.loads(raw)
    reversed_interval["receivers"][ANCHORS[0]]["rx_power"]["lower_millidbm"]=0
    bad_receipt=canon(reversed_interval)
    malformed_variants = (
        (None,trust,"synthetic"), (raw,frozenset(),"synthetic"),
        (raw,trust,"physical"),(raw+b" ",trust,"synthetic"),
        (duplicated,pin(duplicated),"synthetic"),
        (bad_receipt,pin(bad_receipt),"synthetic"),
        (b"{broken",pin(b"{broken"),"synthetic"),
    )
    for b,pinset,mode in malformed_variants:
        a,path=guarded(oo,clean_cur,forecast,reader,receipt_bytes=b,trusted_digests=pinset,mode=mode)
        assert (a.outcome,a.action,a.read_attempts,a.reason,a.xy,a.contract_sha256,path)==(
            "ABSTAIN",None,0,"no_trusted_contract",None,None,[])
        count["absent_or_untrusted_contract"]+=1
    # Receipt provenance supplied by publisher/control plane is a precondition,
    # never inferred from matching scopes shown in a current received packet.
    wrong=replace(target,session="another-session")
    x,steps=guarded(oo,clean_cur,forecast,reader,current=wrong)
    assert x.reason=="bad_target_key" and not steps
    count["valid_versions_and_authority"]+=1
    x,steps=guarded(oo,clean_cur,lambda _: "other",reader)
    assert x.reason=="invalid_selector_action" and steps==["choose"]
    count["valid_versions_and_authority"]+=1
    x,steps=guarded(oo,clean_cur,fixed,lambda *v:(math_inf(),0.))
    assert x.reason=="invalid_readout" and steps==["choose","request:"+ANCHORS[0],"readout:"+ANCHORS[0]]
    count["valid_versions_and_authority"]+=1
    # Regression of the historical numeric failure, without a real trajectory.
    huge=(-2147483648.0,-100.,-90.,-100.)
    bare=legacy.outputs(0,huge,[-90.,-100.],model)
    assert np.isfinite(bare).all() and float(np.linalg.norm(bare))>10**8
    old_A_bad=replace(oo[0],rx=replace(oo[0].rx,value="-2147483648.000"))
    g,t=guarded((old_A_bad,oo[1]),clean_cur,fixed,reader)
    assert g.reason=="old/"+ANCHORS[0]+"/rx_power:out_of_domain" and g.xy is None and t==[]
    data={"constructed_checks":count,"no_fit":True,"no_captures_imported":True,"physical_contract_shipped":False,
           "numpy_version":np.__version__,"original_finite_output_norm_m_on_constructed_bad_old_input":round(float(np.linalg.norm(bare)),4),
           "regression_guard":"ABSTAIN before choice/readout; generic out_of_domain (not official sentinel meaning)"}
    print(json.dumps(data,sort_keys=True,separators=(",",":")))


def math_inf():
    return float("inf")


if __name__=="__main__":
    main(Path(sys.argv[1]))
