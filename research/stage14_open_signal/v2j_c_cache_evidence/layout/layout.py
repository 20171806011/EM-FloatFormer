"""Independent stdlib geometry, no tensor allocations or network."""
import json,hashlib
from pathlib import Path

HERE=Path(__file__).resolve().parent
FROZEN="d3026882850a7b97ed20e2a2699308eadb8ae3b8850f00a61fc487269c3959bb"

def expect(ok,msg):
    if not ok:raise ValueError(msg)

def file_sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load():
    spec=json.loads((HERE/"prereg.json").read_text())
    expect(file_sha(HERE/"prereg.json")==FROZEN,"preregistered inputs")
    pins=spec["frozen_inputs"]
    b=(HERE/"official.config.json").read_bytes()
    expect(hashlib.sha256(b).hexdigest()==pins["config_sha256"],"config SHA256")
    expect(hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==pins["config_git"],"config object")
    c=json.loads(b)["text_config"]
    expect(c["dtype"]=="bfloat16" and c["mamba_ssm_dtype"]=="float32","specified storage arithmetic")
    return c,pins

def geometry(c):
    full=[i for i,k in enumerate(c["layer_types"]) if k=="full_attention"]
    lin=[i for i,k in enumerate(c["layer_types"]) if k=="linear_attention"]
    expect(len(full)+len(lin)==c["num_hidden_layers"],"unknown layer type")
    # 2 bytes/BF16, 4 bytes/FP32; separate KV heads vs query heads.
    kv=2*c["num_key_value_heads"]*c["head_dim"]*2
    n=c["linear_num_value_heads"]*c["linear_value_head_dim"]
    nc=2*c["linear_num_key_heads"]*c["linear_key_head_dim"]+n
    cv=nc*c["linear_conv_kernel_dim"]*2
    rec=n*c["linear_key_head_dim"]*4
    return dict(full=full,linear=lin,conv_channels=nc,kv_bytes_per_token_layer=kv,
                conv_bytes_per_layer=cv,recurrent_bytes_per_layer=rec,
                conv_bytes=cv*len(lin),recurrent_bytes=rec*len(lin),K=kv*len(full),F=(cv+rec)*len(lin))

def costs(c,pages,prior_shared_text=0,appended=(0,0)):
    """appended[j] counts positions actually ingested on the j-th resident branch."""
    expect(type(pages) is int and pages>0 and type(prior_shared_text) is int and prior_shared_text>=0,"prefix lengths")
    expect(all(type(i) is int and i>=0 for i in appended),"suffix lengths")
    T=116*pages+prior_shared_text
    expect(T+max(appended,default=0)<=c["max_position_embeddings"],"model position bound")
    g=geometry(c)
    K,F=g["K"],g["F"]
    root=F+K*T
    copies=[root+K*i for i in appended]
    private=root+sum(copies)
    cow=K*T+(len(appended)+1)*F+K*sum(appended)
    return dict(pages=pages,T=T,appended=list(appended),kv_bytes=K*T,conv_bytes=g["conv_bytes"],
                recurrent_bytes=g["recurrent_bytes"],root_bytes=root,branch_exclusive_bytes=copies,
                root_plus_exclusive_branches_bytes=private,
                ideal_shared_immutable_KV_private_linear_bytes=cow,ideal_KV_savings_bytes=private-cow)

if __name__=="__main__":
    cfg,p=load()
    print(json.dumps(dict(geometry=geometry(cfg),pages=[costs(cfg,s) for s in p["pages"]]),indent=2))

