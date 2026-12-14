"""Tests of byte-range accounting and rejection of inflated receipt claims only."""
import copy
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from plan import *
from audit import verify_probe,require_frame


def test(e1,stream,probe):
    lock,g,rows,rank=inventory(e1,stream)
    declared_ranges=sum(len(merged(v)) for v in g.values())
    need(declared_ranges==128 and sum(r.nbytes for r in rows.values())==8411510272,
         "exact authored range plan")
    by_file={k:[] for k in FILES}
    for grp in g.values():
        for name,start,end in merged(grp):
            need(0<end-start<=CHUNK,"range max")
            by_file[name].append([start,end])
    for name,span in by_file.items():
        span.sort()
        need(all(s[1]<=t[0] for s,t in zip(span,span[1:])) and
             span[-1][1]<=lock["files"][name]["bytes"] and span[0][0]>0,"non-overlapping official interval")
    o=unpack(probe.read_bytes())
    reject=[]
    def bad(tag,fn):
        try:fn()
        except (ValueError,KeyError,TypeError):
            reject.append(tag)
        else:raise AssertionError("accepted "+tag)
    for key,v in (("completed_real_tensors",1),("completed_real_decoder_layers",32),
                  ("actual_vocab_projection",True),("exact_4b_text_forward",True)):
        m=dict(o,**{key:v})
        bad(key,lambda:verify_probe(m,rows))
    raw=(e1/"header1.json").read_bytes()
    with TemporaryDirectory() as temp:
        path=Path(temp)/"head1"
        path.write_bytes(raw[:-1]+(b"\n" if raw[-1:]!=b"\n" else b" "))
        bad("header_pin",lambda:pinned(path,HEAD_SHA[0]))
    bad("duplicate_json",lambda:unpack(b'{"k":1,"k":2}'))
    bad("unbounded_shape_claim",lambda:require_frame(dict(shape=[1,4,2560],dtype="float32",finite=True,
                  sha256="0"*64),[1,4,2560]))
    return dict(test_only=True,exact_planned_ranges=128,block_key_counts=[len(g[str(i)]) for i in range(32)],
                reject=reject,real_host=False)

if __name__=="__main__":
    import json
    if len(sys.argv)!=4:
        raise SystemExit("test_plan.py E1_DIR STREAM_DIR BLOCKED_LEAF_RECEIPT")
    print(json.dumps(test(*map(Path,sys.argv[1:])),sort_keys=True,indent=2))
