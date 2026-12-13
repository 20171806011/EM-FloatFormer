"""Optional in-process C25 binding; no import of project loader or any checkpoint I/O.
Not selected by run.py. Only use in an already-authorized process with independently
verified previously constructed adapters. Objects, I/Q and packets stay in process.
"""
import hashlib, inspect, json
from pathlib import Path
import torch
from torch import nn
from torch.nn import functional as F
from packet import C25, Packet, ROOT, SEED, WIDTH, filehash, require, sha, structural

HIST=json.loads((ROOT/"qwen.lock.json").read_text())["historical_frontend"]
G2_SHA="0c0a8e9138bf2f9d17412b5a374d28d27ef380e87fb009eccb73c2fef33e608c"
FRONTEND_PARAMETER_DIGEST="8b1cb8135d6eef8a9a2c32ca277d98192559732bfda637e833785b28c8fcf678"

def old_hash(mod):
    h=hashlib.sha256()
    for name,t in mod.named_parameters():
        h.update(str((name,t.dtype,tuple(t.shape))).encode())
        for part in t.detach().flatten().split(2**23):
            require(part.isfinite().all(),"nonfinite bound frontend")
            h.update(memoryview(part.contiguous().view(torch.uint8).cpu().numpy()))
    return h.hexdigest()

def check(adapter,mode):
    require(type(adapter).__name__=="Qwen35HostPrefixAdapter" and adapter.mode==mode,"wrong adapter")
    require(filehash(Path(inspect.getfile(type(adapter))))==G2_SHA,"G2 host code hash")
    require(adapter.stage14b_sha256==HIST["stage14b_full_final.pt"] and
            adapter.source_sha256==HIST["phase2_global_recon_only_s24101_exported.pt"],"asset identity")
    f=adapter.frontend
    require(f.encoder_variant==C25 and f.mode==mode and sha(f.u)==HIST["U"] and
            float(f.beta_r)==HIST["beta_r"] and 0<=float(adapter.orth)<1e-4,"projection identity")
    require(not f.training and all(not p.requires_grad for p in f.parameters()),"unfrozen source")
    if mode=="full":
        require(f.encoder.variant==C25 and old_hash(f)==FRONTEND_PARAMETER_DIGEST,"frontend digest")
    return f

class InProcessC25(Packet):
    def __init__(self,full,power_only,metadata_only):
        nn.Module.__init__(self)
        supplied={"full":full,"power_only":power_only,"metadata_only":metadata_only}
        self.origins=nn.ModuleDict({m:check(a,m) for m,a in supplied.items()})
        self.calls=0
        self.origin="prebound_local_C25__no_external_transfer"
        self.orth=float(full.orth)
        rng=torch.Generator().manual_seed(SEED)
        self.register_buffer("sham",F.normalize(torch.randn(1,116,WIDTH,generator=rng),dim=-1))
        self.W=nn.Linear(17,WIDTH,bias=False)
        with torch.no_grad():
            self.W.weight.copy_(full.W.weight.detach())
        self.eval()

    @torch.no_grad()
    def before_W(self,x,v,mode):
        if mode=="sham":
            return self.sham.expand(len(x),-1,-1).contiguous()
        if mode=="metadata_only":
            x=torch.zeros_like(x)
        if mode=="full":
            self.calls+=1
        f=self.origins[mode]
        seen=[]
        def monitor(*args):
            seen.append(True)
        handle=f.encoder.register_forward_hook(monitor) if f.encoder is not None else None
        try:
            packet=f(x,sample_valid_mask=v,out_dtype=torch.float32)
        finally:
            if handle is not None:
                handle.remove()
        require(len(seen)==int(mode=="full"),"cut or repeated source call")
        return packet

    @torch.no_grad()
    def parity_before_use(self,adapters,fixture):
        # Private gate: retain only pass/fail. No direct model or activation export.
        for k in ("full","power_only","metadata_only"):
            check(adapters[k],k)
            for x in (fixture[:1],fixture[:4],fixture[:8],fixture[:16]):
                require(len(x) in (1,4,8,16) and len(fixture)==16,"16 synthetic pages required")
                ref=adapters[k](x)
                got=self(x,mode=k)
                require(sha(ref)==sha(got),"bound source parity")
        return True

