"""Blind-token fixture recheck on an already materialized, public, verified config tree."""
from pathlib import Path
import json,os,sys
os.environ.update(HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",CUDA_VISIBLE_DEVICES="",
                  TOKENIZERS_PARALLELISM="false",HF_HUB_DISABLE_TELEMETRY="1")
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from provenance import pinset,material,require
from importlib import metadata
q,_,files,_=pinset()
for k in ["transformers","tokenizers"]:
    require(metadata.version(k)==q["native_versions"][k],"version: "+k)
require(len(sys.argv)==2,"config tree only")
material(sys.argv[1],files)
from transformers import AutoTokenizer
tok=AutoTokenizer.from_pretrained(sys.argv[1],token=False,trust_remote_code=False,local_files_only=True)
doc=json.loads((HERE/"tokens.json").read_text())
ids=[tok(x,add_special_tokens=False)["input_ids"] for x in doc["texts"]]
require(type(tok).__name__==doc["class"] and ids==doc["ids"] and [len(x) for x in ids]==[4,5,10,1,1],
        "token path mismatch")
require(not (set(tok.all_special_ids)&set(sum(ids,[]))),"unexpected special token")
print("PUBLIC_TOKENIZER_ONLY",list(map(len,ids)),type(tok).__name__)

