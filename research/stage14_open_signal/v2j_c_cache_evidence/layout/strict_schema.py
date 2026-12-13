"""Additional structural guard for Transformers 5.24.0 DynamicCache. No host or weights."""
import torch
from transformers.cache_utils import DynamicCache, DynamicLayer, LinearAttentionLayer

ROOT={"layers","offloading","layer_class_to_replicate"}
FULL={"keys","values","is_initialized","device"}
LINEAR={"number_of_states","conv_states","recurrent_states","is_conv_states_initialized",
        "is_recurrent_states_initialized","has_previous_state","conv_kernel_size","device","dtype","record_past"}

def need(ok,msg):
    if not ok:raise ValueError(msg)

def members(obj,fields,where):
    got=set(vars(obj))
    need(got==fields,f"schema {where}: extra {sorted(got-fields)}, missing {sorted(fields-got)}")

def single(d,k,expected):
    need(type(d) is dict and len(d)==1 and type(next(iter(d))) is int and 0 in d, "one exact state required: "+k)
    if expected is not None:
        need(type(d[0]) is type(expected) and d[0]==expected,"unexpected flag: "+k)
    return d[0]

def inspect_cache(c,cfg,expected,device):
    """Guard every post-prefill root and post-update branch *before* hashing recognized fields.
    Catch unknown instance attributes rather than treating them as harmless.
    Dynamic-cache layout only; no claim about opaque kernel or external model state.
    """
    need(type(c) is DynamicCache and expected>0, "non-DynamicCache or empty")
    members(c,ROOT,"root")
    need(c.offloading is False and c.layer_class_to_replicate is None and type(c.layers) is list,"offload/dynamic schema")
    need(len(c.layers)==cfg.num_hidden_layers==len(cfg.layer_types)==32,"layer count")
    need(cfg.layer_types==(["linear_attention"]*3+["full_attention"])*8,"official order")
    need(c.get_seq_length()==expected,"global cursor")
    need(len(set(map(id,c.layers)))==32,"repeated layer object")
    out={}
    def tensor(i,k,t,shape,dtype):
        need(type(t) is torch.Tensor and tuple(t.shape)==shape and t.dtype==dtype and
             t.device==device and not t.requires_grad and t.layout==torch.strided,
             f"invalid {i}.{k}")
        out[f"{i}.{k}"]=t
    for i,(ly,kind) in enumerate(zip(c.layers,cfg.layer_types,strict=True)):
        if kind=="full_attention":
            need(type(ly) is DynamicLayer,"KV class")
            members(ly,FULL,str(i))
            need(ly.is_initialized is True and type(ly.device) is torch.device and ly.device==device,
                 "uninitialized KV")
            need(ly.get_seq_length()==expected and c.get_seq_length(i)==expected,"KV cursor "+str(i))
            for k in ("keys","values"):
                tensor(i,k,getattr(ly,k),(1,cfg.num_key_value_heads,expected,cfg.head_dim),torch.bfloat16)
        else:
            need(type(ly) is LinearAttentionLayer,"linear class")
            members(ly,LINEAR,str(i))
            need(type(ly.number_of_states) is int and ly.number_of_states==1 and ly.record_past is False and
                 type(ly.device) is torch.device and ly.device==device and ly.dtype==torch.bfloat16,"linear flags")
            for k in ("is_conv_states_initialized","is_recurrent_states_initialized","has_previous_state"):
                single(getattr(ly,k),k,True)
            single(ly.conv_kernel_size,"width",cfg.linear_conv_kernel_dim)
            nc=2*cfg.linear_num_key_heads*cfg.linear_key_head_dim+cfg.linear_num_value_heads*cfg.linear_value_head_dim
            tensor(i,"conv",single(ly.conv_states,"conv",None),(1,nc,cfg.linear_conv_kernel_dim),torch.bfloat16)
            tensor(i,"recurrent",single(ly.recurrent_states,"recurrent",None),
                   (1,cfg.linear_num_value_heads,cfg.linear_key_head_dim,cfg.linear_value_head_dim),torch.float32)
    need(len(out)==64,"state tensor count")
    return out

