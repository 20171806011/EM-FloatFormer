"""Pinned public safetensors header bookkeeping; no payload I/O or inference."""
from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path
import re
import sys

PINS = (
    ("header1.json", "f46b4aa8c303583fedfb3780fd2a3b981300ee9cad9bc624999bac343e799fd7"),
    ("header2.json", "270d6faae3bc0e1642498e5ef12d222429a666c781022fb891302e42361b9d66"),
)
BLOCK = re.compile(r"model\.language_model\.layers\.(\d+)\..+")
SECTIONS = {"model.language_model.":"text", "model.visual.":"vision", "mtp.":"MTP"}
ITEM_BYTES = {"F32":4, "BF16":2}
EMBED = "model.language_model.embed_tokens.weight"


def need(ok, text):
    if not ok:
        raise ValueError(text)


def audit(root):
    groups=defaultdict(lambda:dict(keys=0, BF16=0, F32=0,source_payload_bytes=0,
                                  BF16_payload_before_framework_overheads=0))
    layers=defaultdict(lambda:dict(keys=0, source_payload_bytes=0))
    seen=set()
    embed=None
    pins={}
    for filename,expected in PINS:
        raw=(root/filename).read_bytes()
        need(hashlib.sha256(raw).hexdigest()==expected,"fixed original header mismatch")
        data=json.loads(raw)
        data.pop("__metadata__",None)
        pins[filename]=expected
        cursor=0
        for k,r in sorted(data.items(),key=lambda x:x[1]["data_offsets"]):
            need(k not in seen,"duplicate key")
            seen.add(k)
            family=[lane for prefix,lane in SECTIONS.items() if k.startswith(prefix)]
            need(len(family)==1,"unexpected tensor family")
            family=family[0]
            shape=r["shape"]
            a,b=r["data_offsets"]
            dtype=r["dtype"]
            need(type(shape) is list and all(type(v) is int and v>0 for v in shape)
                 and a==cursor and type(a) is type(b) is int and b>a
                 and dtype in ITEM_BYTES and b-a==math.prod(shape)*ITEM_BYTES[dtype],
                 "malformed members")
            cursor=b
            members=groups[family]
            n=b-a
            members["keys"]+=1
            members[dtype]+=1
            members["source_payload_bytes"]+=n
            members["BF16_payload_before_framework_overheads"]+=2*math.prod(shape)
            if k==EMBED:
                embed=dict(parameter=k,shape=shape,dtype=dtype,source_payload_bytes=n)
            layer=BLOCK.fullmatch(k)
            if layer:
                weights=layers[int(layer[1])]
                weights["keys"]+=1
                weights["source_payload_bytes"]+=n
    need(len(seen)==738 and set(layers)==set(range(32)) and embed is not None,
         "incomplete expected key inventory")
    need({k:v["keys"] for k,v in groups.items()}=={"text":426,"vision":297,"MTP":15},
         "unexpected split")
    shape_families=Counter((v["keys"],v["source_payload_bytes"]) for v in layers.values())
    return dict(scope="ORIGINAL_HEADERS_ONLY_NO_PAYLOAD_READ", original_header_sha256=pins,
                segments=dict(groups), ordinary_embedding=embed,
                layers_by_source_bytes=[dict(keys=k,source_payload_bytes=b,layer_count=n)
                                        for (k,b),n in sorted(shape_families.items())],
                full_model_keys=738, text_layer_count_unexecuted=32, runtime_parameters_loaded=0,
                source_payload_read=0, cpu_host_executed=False, gpu_launched=False,
                head_tie_was_not_tested_by_this_entry=True, stage_C="NOT_EVALUATED")


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("inventory_audit.py PINNED_E1_DIR")
    print(json.dumps(audit(Path(sys.argv[1])),sort_keys=True,indent=2))
