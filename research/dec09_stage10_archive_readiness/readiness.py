#!/usr/bin/env python3
"""CPU-only controlled preimage of one public Stage 10 accepted-mode dev carrier."""
from argparse import ArgumentParser
import ast
from collections import Counter
from hashlib import sha256
import importlib.util
from itertools import product
import json
import math
from pathlib import Path
import struct
import sys
from urllib.request import urlopen

import numpy as np

COMMIT="ea02fff70b1fe4009ba41ff39dd7fbd5619601ca"
ROOT="research/stage10/"
URL=f"https://raw.githubusercontent.com/20171806011/EM-FloatFormer/{COMMIT}/{ROOT}"
SHA={
  "common/contracts.py":"53170d118675e76313f3cb51d0953567257058221f2f45c82e046b5fcb10465b",
  "qwen/baselines.py":"1489bc96c7ae2ca77728162decaebc33aa215da1a3e619e12f7b7174d4821b8a",
  "qwen/blind_inputs/dev_atomic.jsonl":"e9c454e1eb5c39bc361619d0bd3a5f99199de3a98d57b596d11006354d803e1e",
  "qwen/blind_inputs/PUBLIC_MANIFEST.json":"05577ffc8e1ca6a1b999a33a4bff19b9901066dafa517ea4fc805ad282862f4f",
  "qwen/model_bridge.py":"8671c5574fd33b5b1ff8a70a7e0131b63cebf0f2f5064e9c8cf9cc0c2173f5a1",
  "qwen/run_phase2a_colab.py":"03f61dee6e0a2b830870579009eaccc5241e38610804d5e605700c6f1c49a250",
  "csi/predictor.py":"85a4f5b2f46d3ef753519cf18ed3b6fee552f281c9045e473e6ae89bc8cb8b22",
  "csi/csi_emit_manifest.json":"ab3aaf1461fe13f10fc69e5cc649f29e46148168eb6241039b6169c82d6f6c4a",
  "sdr/sdr_emit_manifest.json":"a4b11ba62be3d2546f3017cd4633ce13780de17bc4cd9591ff180657f075b4b6",
}
PROMPT="On the old window, test whether P=1.00e1 gives normalized amplitude >= 1.00."
EXPECTED_FLAGS={"valid_old":True,"valid_new":True,"cone_pass":True,"residual_pass":True,
                "update_accepted":True,"fallback_used":False,"low_anchor_flag":False,"reserved":False}


def sha(b):
    return sha256(b).hexdigest()


def canonical(o):
    return json.dumps(o,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()


def fetch_inputs(root,download):
    for name,expected in SHA.items():
        p=root/name
        if download and not p.exists():
            p.parent.mkdir(parents=True,exist_ok=True)
            with urlopen(URL+name,timeout=30) as f:
                data=f.read(180000)
            assert sha(data)==expected,name
            p.write_bytes(data)
        assert sha(p.read_bytes())==expected,name


def module_at(name,p):
    s=importlib.util.spec_from_file_location(name,p)
    m=importlib.util.module_from_spec(s)
    sys.modules[name]=m
    s.loader.exec_module(m)
    return m


def actual_csi_gate(p):
    # Compile only the hash-pinned exact U5 kernel, not top-level predictor imports or I/O.
    tree=ast.parse(p.read_text())
    f=next(fn for fn in tree.body if isinstance(fn,ast.FunctionDef) and fn.name=="u5_safe_shrinkage_core")
    env={"np":np,"math":math,"Any":object}
    exec(compile(ast.Module(body=[f],type_ignores=[]),str(p),"exec"),env)
    return env[f.name]


def unpack_ints(b):
    u=list(struct.unpack("32b",b[:32]))
    return np.array(u[:16],dtype=np.int64),np.array(u[16:],dtype=np.int64)


def wave(u):
    return (u[::2]+1j*u[1::2])/32


def reflected(w,s,P,N):
    zz=w.copy()
    for f,j in ((P,1),(N,2)):
        if f: zz[2*j:2*j+2]=2*s[2*j:2*j+2]-w[2*j:2*j+2]
    return zz


def own_label(w):
    re,im=map(int,w[2:4])
    return "S1:HI ANS:YES" if re*re+im*im>=32*32 else "S1:LO ANS:NO"


def eligible(row,maxbox,minmargin):
    b=bytes.fromhex(row["packet_hex"])
    if len(b)!=34 or b[32:]!=b"\x1f\x2c" or row["primitive"]!="P1":
        return False
    w,s=unpack_ints(b)
    if w[:2].tolist()!=[32,0] or s[:2].tolist()!=[32,0] or np.array_equal(w,s):
        return False
    r=reflected(w,s,1,0)
    # Strong selectivity requirement: exactly one old real byte, no old imaginary byte.
    if np.flatnonzero(w!=r).tolist()!=[2]:
        return False
    if np.array_equal(w,reflected(w,s,0,1)) or own_label(w)==own_label(r):
        return False
    rows=[s,*(reflected(w,s,p,n) for p,n in product(range(2),repeat=2))]
    return (all(np.all(np.abs(a)<=127) and max(np.abs(wave(a)))<=maxbox for a in rows) and
            min(abs(abs(wave(a)[1])-1) for a in (w,r))>=minmargin)


def provenance_contract():
    # Explicitly separate requested physical joins from present bytes/decoder.
    return {
      "within_pinned_qwen_dev_rows_verified":True,
      "original_acquisition_contrast_ready":False,
      "controlled_synthetic_preimage_ready":True,
      "bench_carrier":"native 34-byte Stage10, actual A3 and diagonal arithmetic; no substitute text host",
      "minimum_natural_pair_inputs":[
       "two independently selected source-linked old/new tuples, or one pair produced by a logged legal upstream physical intervention",
       "Qwen record IDs -> raw/source hash, capture/session, time/sample windows, declared eight mode coordinates and anchor reference",
       "actual native pre-quant old/safe vector producer and per-case gate inputs/thresholds (or authentic reproducing generator + seed)",
       "independent known truth for the fixed physical query and provenance of unchanged safe and nuisance coordinates",
       "freeze condition and independent artifact receipt before executing a new native host benchmark; existing GATE1_STOP remains",
      ],
      "missing_from_bounded_public_archive":"original Qwen per-record preimage, physical window/reference provenance and replayable shape-update producer join",
      "not_unlocked":["Gate 1 final recheck","Gate 2","native host replay"],
    }


def run(root,out):
    c=module_at("contracts",root/"common/contracts.py")
    a3=module_at("pinned_physics_a3",root/"qwen/baselines.py")
    u=actual_csi_gate(root/"csi/predictor.py")
    m=json.loads((root/"qwen/blind_inputs/PUBLIC_MANIFEST.json").read_text())
    rules=m["pre_registered_filter_rules"]
    path="qwen/blind_inputs/dev_atomic.jsonl"
    row_info=next(x for x in m["files"] if x["path"]==ROOT+path)
    assert row_info["sha256"]==SHA[path] and row_info["role"]=="dev_atomic"
    rows=[json.loads(z) for z in (root/path).read_text().splitlines() if z]
    assert len(rows)==row_info["rows"]==256
    assert len({r["example_id"] for r in rows})==256
    n1=sorted((r for r in rows if eligible(r,rules["max_coord_box"],rules["margin_amp_min"])),
              key=lambda z:z["example_id"])
    assert [r["example_id"] for r in n1]==["dev_atomic_0231"]
    parent=n1[0]
    parent_bytes=bytes.fromhex(parent["packet_hex"])
    w,s=unpack_ints(parent_bytes)
    q_safe=wave(s)
    s_old=wave(w)
    x=np.array([3,4],dtype=np.complex128)
    y=x.copy()
    b_e=float(np.linalg.norm(q_safe-s_old))
    assert b_e>0
    actual_flags=set()
    variants={}; key=[]; public=[]; outputs=[]
    for P,N in product(range(2),repeat=2):
        old=reflected(w,s,P,N)
        W=wave(old)
        fallback=5*q_safe-4*W  # exact dyadic latent inputs; never serialized to int8
        C_actual=W.copy()
        C_actual[4]+=1/64  # controlled hidden target warp, disjoint from either edited coordinate
        shrunk=u(x=x,y=y,W_E=W,b_E=fallback,s_min=1.0,B_A=0.0,B_E=b_e,lambda_reg=0.0,
                 mu_prior=1.0+0j,force_fallback=False)
        C_safe=shrunk["prediction"]
        cert=shrunk["certificate"]
        q_old, old_valid=c.compute_u3_quotient(W)
        q_after, safe_valid=c.compute_u3_quotient(C_safe)
        expected_accepted=bool(cert["cone_pass"] and cert["residual_pass"] and
            cert["B_E_available"] and not cert["fallback_used"] and cert["alpha_safe"]>0 and
            np.linalg.norm(q_old-q_after)>1e-12)
        low_anchor=bool(abs(W[0])<m["packet_contract"]["eps_anchor"] or abs(C_safe[0])<m["packet_contract"]["eps_anchor"])
        fields={"valid_old":old_valid,"valid_new":safe_valid,"cone_pass":cert["cone_pass"],
                "residual_pass":cert["residual_pass"],"update_accepted":expected_accepted,
                "fallback_used":cert["fallback_used"],"low_anchor_flag":low_anchor,"reserved":False}
        assert fields==EXPECTED_FLAGS
        assert cert["s"]==5 and cert["s_min"]==1 and cert["Q"]==0 and cert["B_A"]==0
        assert cert["c0_real"]==cert["c_lambda_real"]==1 and cert["c0_imag"]==cert["c_lambda_imag"]==0
        assert cert["lambda_reg"]==0 and cert["B_E"]==b_e and cert["D"]==b_e
        assert abs(cert["d"]-5*b_e)<5e-14 and abs(cert["alpha_safe"]-.8)<1e-14
        assert np.allclose(q_after,q_safe,atol=1e-13,rtol=0)
        assert abs(W[0])==abs(C_safe[0])==1 and np.linalg.norm(y-x)==0
        target_err=float(np.linalg.norm(C_actual-W))
        assert target_err==1/64<=b_e  # true x/y zero warp and controlled E warp inside frozen bound
        loss_delta=float(np.linalg.norm(C_safe-C_actual)**2-np.linalg.norm(fallback-C_actual)**2)
        assert loss_delta<=cert["certified_upper_bound_loss_diff"]+1e-11
        for v in (W,C_safe,C_actual):
            assert max(np.abs(v))<=rules["max_coord_box"] and np.isfinite(v).all()
        for v in (q_old,q_after):
            quant_round=np.rint(32*np.ravel(np.column_stack((v.real,v.imag))))
            assert min(quant_round)>=-127 and max(quant_round)<=127
        f0=c.encode_flags_0(**fields)
        f1=c.encode_flags_1(alpha_safe=cert["alpha_safe"],mode=c.MODE_SHAPE_UPDATE)
        raw=c.pack_record_packet(q_old,q_after,f0,f1)
        dec=c.unpack_record_packet(raw,strict=True)
        assert dec["flags"]==EXPECTED_FLAGS and dec["alpha_level"]==12 and dec["mode"]==2
        assert raw[16:]==parent_bytes[16:] and len(raw)==34
        expected_ints=w if (P,N)==(0,0) else old
        assert unpack_ints(raw)[0].tolist()==expected_ints.tolist()
        if (P,N)==(0,0): assert raw==parent_bytes
        ix=sha(canonical([PROMPT,raw.hex()]))[:20]
        a_vec=np.array([0,1,0,0,0,0,0,0],dtype=np.complex128)
        kernel=c.apply_diagonal_operator(raw,a_vec)
        amp=float(np.linalg.norm(np.asarray(kernel["u_old"])))
        safe_amp=float(np.linalg.norm(np.asarray(kernel["u_safe"])))
        assert amp==abs(wave(old)[1]) and safe_amp==abs(q_safe[1])
        assert abs(amp-1)>=rules["margin_amp_min"] and abs(abs(W[1])-1)>=rules["margin_amp_min"]
        oracle=own_label(old)
        assert oracle==("S1:HI ANS:YES" if abs(W[1])>=1 else "S1:LO ANS:NO")
        res=a3.run_a3_atomic_single(PROMPT,raw.hex())
        assert res["parse_ok"] and res["parsed_kind"]=="P1" and res["raw_output"]==oracle
        actual_flags.add(raw[32:].hex())
        variants[P,N]=raw
        public.append({"example_id":"shape_"+ix,"record_id":"shape_rec_"+ix,
                       "packet_hex":raw.hex(),"prompt":PROMPT})
        outputs.append({"example_id":"shape_"+ix,"raw_output":oracle})
        key.append({"example_id":"shape_"+ix,"target_axis":P,"nuisance_axis":N,
                    "old_amp":round(amp,12),"safe_amp":round(safe_amp,12),
                    "B_E":round(b_e,12),"D":round(cert["D"],12),"d":round(cert["d"],12),
                    "actual_target_error":target_err,"actual_L2_loss_delta":round(loss_delta,12),
                    "certificate_upper_bound":round(cert["certified_upper_bound_loss_diff"],12),
                    "max_visible_complex_magnitude":round(max(max(np.abs(W)),max(np.abs(C_safe))),12),
                    "largest_latent_fallback_component_abs":round(max(np.abs(fallback)),12),
                    "truth":oracle})
    for i in (0,1):
        a,b=variants[0,i],variants[1,i]
        assert [x for x,(p,q) in enumerate(zip(a,b,strict=True)) if p!=q]==[2]
        a,b=variants[i,0],variants[i,1]
        assert [x for x,(p,q) in enumerate(zip(a,b,strict=True)) if p!=q]==[4,5]
    assert len(actual_flags)==1 and actual_flags=={"1f2c"}
    # The manifest and consumer carry a byte packet; no cross-track source key appears here.
    rf_required={"source_sha256","capture_id","sample_start","sample_end","prequant_channels","gate_preimage"}
    assert all(not rf_required.intersection(r) for r in rows)
    tom=Counter(bytes.fromhex(r["packet_hex"])[32:].hex() for r in rows)
    man_tracks={}
    for name in ("csi/csi_emit_manifest.json","sdr/sdr_emit_manifest.json"):
        mm=json.loads((root/name).read_text())
        man_tracks[mm["track"]]=[v["path"] for v in mm["artifacts"]]
        assert not any("qwen" in text for text in man_tracks[mm["track"]])
    audit={"scope":"archive-anchored synthetic preimage; not a recovered original physical acquisition",
           "commit":COMMIT,"pinned_sha256":SHA,"dev_rows_read":len(rows),"sealed_gate_rows_read":0,
           "archive_P1_candidates_passing_declared_old_real_byte_rule":[r["example_id"] for r in n1],
           "archive_parent_example":parent["example_id"],"archive_parent_packet_hex":parent_bytes.hex(),
           "archive_parent_prompt_reused":False,"exact_reencoded_parent_bytes":True,
           "archival_matching_shape_bundle_dev_rows":tom["1f2c"],"two_public_status_bytes":next(iter(actual_flags)),
           "all_eight_status_flags":EXPECTED_FLAGS,"mode":2,"alpha_level":12,"continuous_alpha":"4/5",
           "w_e_csi_gate":"actual pinned u5_safe_shrinkage_core; controlled inputs not native bakeoff provenance",
           "max_pilot_warp_norm":0,"target_warp_norm":1/64,"cases":key,
           "matched_main_contrasts":[[2],[2]],"nuisance_only_contrasts":[[4,5],[4,5]],
           "safe_side_and_status_same_in_4":True,"manifest_tracks_have_no_qwen_record_join":man_tracks,
           "input_canonical_sha256":sha(canonical(public)),"readiness":provenance_contract()}
    if out is not None:
        out.mkdir(parents=True,exist_ok=True)
        for fname,records in (("model_inputs.jsonl",public),("a3_oracle.jsonl",outputs)):
            (out/fname).write_bytes(b"".join(canonical(r)+b"\n" for r in records))
        (out/"referee_key.json").write_text(json.dumps(key,indent=2,sort_keys=True)+"\n")
    return audit


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--input",type=Path,default=Path(__file__).parent/"inputs")
    p.add_argument("--download",action="store_true")
    p.add_argument("--export",type=Path)
    args=p.parse_args()
    fetch_inputs(args.input,args.download)
    print(json.dumps(run(args.input,args.export),indent=2,sort_keys=True))
