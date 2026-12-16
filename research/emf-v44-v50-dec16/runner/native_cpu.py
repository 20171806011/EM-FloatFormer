"""Portable CPU excerpts of the sealed V45–V48 native host implementation.

No network access, dataset, model, predictions, private configuration or run command
is supplied here. Pass trusted local model and component files explicitly.
"""
from __future__ import annotations
import copy
import os
import re
from dataclasses import dataclass

WIDTH = 896
VOCAB = 151936
HORIZON = 7
EOS = (151643, 151645)
TEXT_STOPS = ('\n', '\r', '.')
ASCII_TRIM = ' \t\r\n\v\f'
CLASSES = {
    'binary': ('YES', 'NO'),
    'binding': ('P', 'Q', 'ABSENT'),
    'short-address': ('U', 'V', 'NONE'),
}

def expect(ok, reason):
    if not ok: raise ValueError(reason)

def configure_cpu(max_cores=4):
    expect(1 <= max_cores <= 4, 'bounded CPU-only runtime')
    os.environ.update(CUDA_VISIBLE_DEVICES='', HF_HUB_OFFLINE='1', TRANSFORMERS_OFFLINE='1',
                      TOKENIZERS_PARALLELISM='false', OMP_NUM_THREADS=str(max_cores),
                      MKL_NUM_THREADS=str(max_cores), OPENBLAS_NUM_THREADS=str(max_cores))
    if hasattr(os, 'sched_getaffinity'):
        visible = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, set(visible[:max_cores]))
        max_cores = len(os.sched_getaffinity(0))
    import torch
    expect(torch.version.cuda is None and torch.version.hip is None, 'use a CPU-only Torch build')
    torch.set_num_threads(max_cores)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    return torch

def canonical(raw, kind):
    v = raw.strip(ASCII_TRIM)
    if v.endswith('.'): v = v[:-1]
    if kind in CLASSES:
        good = v in CLASSES[kind]
    elif kind == 'address':
        good = v == 'NONE' or bool(re.fullmatch(r'R(?:[0-5][0-9]|6[0-3])', v))
    elif kind == 'localization':
        good = v == 'ABSENT NONE' or bool(re.fullmatch(r'PRESENT R(?:[0-5][0-9]|6[0-3])', v))
    else: raise ValueError('unsupported grammar')
    return v if good else 'UNRESOLVED'

def load_qwen_cpu(t, base, weights=None):
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer, Qwen2ForCausalLM, DynamicCache
    from transformers.modeling_utils import no_init_weights
    from safetensors import safe_open
    options = dict(local_files_only=True, trust_remote_code=False)
    tok = AutoTokenizer.from_pretrained(base, **options)
    if weights is None:
        host = AutoModelForCausalLM.from_pretrained(
            base, use_safetensors=True, low_cpu_mem_usage=True, dtype=t.float32,
            attn_implementation='sdpa', **options)
    else:
        cfg = AutoConfig.from_pretrained(base, **options)
        expect(cfg.model_type == 'qwen2', 'expected the Qwen2 model family')
        cfg._attn_implementation = 'sdpa'
        with no_init_weights():
            host = Qwen2ForCausalLM(cfg)
        with safe_open(weights, framework='pt', device='cpu') as x:
            parameters = {k.removeprefix('qwen.'): x.get_tensor(k) for k in x.keys()}
            expect(len(parameters) == len(x.keys()), 'duplicate checkpoint aliases')
        if 'lm_head.weight' not in parameters:
            parameters['lm_head.weight'] = parameters['model.embed_tokens.weight']
        expect(t.equal(parameters['lm_head.weight'], parameters['model.embed_tokens.weight']),
               'inconsistent tied input/output weights')
        host.load_state_dict(parameters, strict=True, assign=True)
        del parameters
        host.tie_weights()
    host.requires_grad_(False).eval()
    expect(host.get_output_embeddings().weight is host.get_input_embeddings().weight, 'untied input/output')
    expect(host.get_input_embeddings().weight.shape == (VOCAB, WIDTH), 'unexpected model dimensions')
    expect(all(p.device.type == 'cpu' and p.dtype == t.float32 and not p.requires_grad
               for p in host.parameters()), 'unexpected model dtype/device')
    return NativeCPU(t, host, tok, DynamicCache)

def load_connector_cpu(t, weights):
    from safetensors import safe_open
    layer = t.nn.Linear(83, WIDTH, device='cpu', dtype=t.float32)
    with safe_open(weights, framework='pt', device='cpu') as x:
        layer.load_state_dict({k.removeprefix('connector.'): x.get_tensor(k) for k in x.keys()},
                              strict=True, assign=True)
    return layer.requires_grad_(False).eval()

def project_one(t, connector, features, weights):
    """The original independent per-observation 83D -> 896D FP32 projector."""
    x = t.as_tensor(features, device='cpu')
    w = t.as_tensor(weights, device='cpu')
    expect(x.ndim == 4 and x.shape[1:] == (3, 12, 83) and x.shape[0] in (1, 2)
           and w.shape == x.shape[:2] and x.dtype == w.dtype == t.float32, 'incorrect physical input')
    prev = t.get_num_threads()
    t.set_num_threads(1)
    try:
        with t.no_grad():
            z = (.13*t.tanh(connector(x))*w[:,:,None,None]).sum(dim=1).reshape(-1,WIDTH)
    finally:
        t.set_num_threads(prev)
    expect(t.isfinite(z).all().item(), 'nonfinite projected input')
    return z

def raw_text(tok, ids):
    if ids and ids[-1] in EOS: ids=ids[:-1]
    return tok.decode(ids, skip_special_tokens=False, clean_up_tokenization_spaces=False)

@dataclass(frozen=True)
class Prefix:
    cache: object
    mask: object

class NativeCPU:
    """Keep a post-evidence cache immutable and fork one unrestricted decoder per question."""
    def __init__(self, t, host, tok, cache_type):
        self.t, self.host, self.tok, self.cache_type = t, host, tok, cache_type
    def ids(self, s):
        return self.tok.encode(s, add_special_tokens=False)
    def embedding(self, ids):
        p = self.t.tensor(ids, dtype=self.t.long, device='cpu')
        return self.host.get_input_embeddings()(p)
    def text(self,s):
        return self.embedding(self.ids(s))
    def join(self, *parts):
        z=self.t.cat(parts, dim=0)
        expect(z.ndim==2 and z.shape[1]==WIDTH and z.dtype==self.t.float32 and z.device.type=='cpu',
               'invalid as-fed embedding dimensions')
        return z
    def step(self, prefix, x, *, head=False, input_ids=False):
        t = self.t
        c, m = prefix.cache, prefix.mask
        n = x.shape[1]
        expect(n>0 and c.get_seq_length()==m.shape[1] and m.shape[1]+n<=512
               and bool((m==1).all()), 'unexpected causal cursor or external mask')
        tail = t.ones((x.shape[0], n), dtype=t.long, device='cpu')
        full = t.cat((m,tail),1)
        pos = (full.cumsum(-1)-1)[:,-n:]
        kwargs={('input_ids' if input_ids else 'inputs_embeds'): x}
        ans=self.host.model(**kwargs,past_key_values=c,attention_mask=full,
                            position_ids=pos,use_cache=True,return_dict=True)
        expect(ans.past_key_values is c and c.get_seq_length()==full.shape[1],
               'logical and live cache cursors disagree')
        logits=self.host.get_output_embeddings()(ans.last_hidden_state[:,-1,:]) if head else None
        if head:
            expect(logits.shape==(x.shape[0],VOCAB) and logits.dtype==t.float32
                   and bool(t.isfinite(logits).all()), 'nonfinite/incomplete full-vocabulary logits')
        return Prefix(c,full),logits
    def seal(self, x):
        with self.t.inference_mode():
            c = self.cache_type(config=self.host.config)
            m = self.t.empty((1,0),dtype=self.t.long,device='cpu')
            return self.step(Prefix(c,m),x.unsqueeze(0))[0]
    def append(self, parent, x):
        with self.t.inference_mode():
            c = Prefix(copy.deepcopy(parent.cache),parent.mask)
            return self.step(c,x.unsqueeze(0))[0]
    def unmasked(self, parent, suffix, kind, fixed_candidates=None, short_symbols=None):
        """Raw exactly as emitted. Optional first-step logits do not constrain decoding."""
        t = self.t
        span = parent.cache.get_seq_length()
        with t.inference_mode():
            state, logits = self.step(Prefix(copy.deepcopy(parent.cache),parent.mask),
                                      suffix.unsqueeze(0),head=True)
            if fixed_candidates is not None:
                first = {str(k): float(logits[0,v]) for k,v in fixed_candidates.items()}
                first['raw_top_id'] = int(logits.argmax(-1)[0])
                first['log_partition'] = float(t.logsumexp(logits[0].to(t.float64),0))
            else: first=None
            ids=[]
            for j in range(HORIZON):
                token=int(logits.argmax(-1)[0]);ids.append(token)
                if token in EOS:
                    stop='native_eos';break
                if any(s in raw_text(self.tok,ids).lstrip(' \t\r\n') for s in TEXT_STOPS):
                    stop='native_text_end';break
                if j+1==HORIZON:
                    stop='horizon';break
                p=t.tensor([[token]],dtype=t.long,device='cpu')
                state,logits=self.step(state,p,head=True,input_ids=True)
        expect(parent.cache.get_seq_length()==span,'fork mutated the shared parent')
        text = raw_text(self.tok,ids)
        answer=canonical(text,kind)
        if short_symbols is not None:
            # V47 accepts precisely one canonical output token, then native EOS.
            if len(ids)!=2 or ids[-1] not in EOS or short_symbols.get(ids[0])!=answer:
                answer='UNRESOLVED'
        return dict(raw=text, token_ids=ids, stop=stop, answer=answer,
                    unmasked_first_logits=first, old_cache_len=span)

