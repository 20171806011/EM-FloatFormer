"""Question-free synthetic projection around the pinned public C25 sketch. No private weights."""
from pathlib import Path
import hashlib, json
import torch
from torch import nn
from torch.nn import functional as F

ROOT = Path(__file__).resolve().parent
def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha(t):
    return hashlib.sha256(t.detach().contiguous().view(torch.uint8).cpu().numpy().tobytes()).hexdigest()

def filehash(path):
    with open(path,"rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def public_check():
    pins = json.loads((ROOT/"public.lock.json").read_text())
    for path, rec in pins.items():
        p = ROOT/"public"/Path(path).name
        require(filehash(p)==rec["sha256"], "public source hash: "+p.name)
    src=(ROOT/"public/phase2_v2f_encoder.py").read_text().split("class V2F116Frontend(")[0]
    src="".join(line for line in src.splitlines(True) if not line.startswith("from .phase2_v2")
                or "phase2_v2e_encoder import" in line)
    require((ROOT/"public/c25.py").read_text()==src, "C25 source extraction mismatch")

public_check()
from public.c25 import V2FEncoder
from public.iq_frontend import ReversibleIQFrontend

WIDTH=2560
C25="v2f_ext_c_g025"
SAMPLES=8192
SEED=613
MODES=("power_only","metadata_only","sham")
PAGES=(1,4,8,16)

def signal(pages=1, variant=0):
    # Two separated 128-sample bursts. Changing the second sign is NOT a global phase rotation.
    require(pages in PAGES and variant in (0,1,2), "synthetic fixture selection")
    x=torch.zeros(pages,SAMPLES,dtype=torch.complex64)
    n=torch.arange(128,dtype=torch.float64)
    for i in range(pages):
        burst=(torch.exp(2j*torch.pi*(i+3)*n/128)).to(torch.complex64)
        x[i,768:896]=burst
        x[i,6656:6784]=(-1 if variant==1 else 1)*(0.75+i/64)*burst
    if variant==2:
        x=x.roll(384,dims=1)*1.75
    return x

def structural(v):
    # Exact G2 public coordinates on AcquisitionMetadata() only, no query intervals.
    x=torch.zeros(len(v),24,17,dtype=torch.float32,device=v.device)
    x[:,:,3]=((torch.arange(8,device=v.device)+0.5)/8).repeat(3)
    for i in range(3):
        x[:,8*i:8*(i+1),4+i]=1
    x[:,:,7]=v.float().reshape(len(v),8,-1).mean(-1).repeat(1,3)
    x[:,:,14]=v.float().mean(-1,keepdim=True)
    x[:,:,16]=1
    require(x[:,:,10:14].count_nonzero()==0, "question coordinate")
    return x

class Packet(nn.Module):
    """Stage A structural sentinel, not a checkpoint recreation or a trained encoder."""
    def __init__(self):
        super().__init__()
        self.origin="synthetic_ABI__public_C25__seeded_QR_and_U"
        self.legacy=ReversibleIQFrontend(hidden_size=WIDTH,seed=14001,learn_beta=False).eval().requires_grad_(False)
        self.encoder=V2FEncoder(C25).eval().requires_grad_(False)
        self.calls=0
        with torch.no_grad():
            qs=[]
            for label,projection in zip(("raw","spec","meta"),
                    (self.legacy.raw_proj,self.legacy.spec_proj,self.legacy.meta_proj)):
                q=projection.orthogonal_weight()
                qs.append(q)
                self.register_buffer(label,q*projection.beta)
            base=torch.cat(qs,1)
            rng=torch.Generator().manual_seed(SEED)
            g=torch.randn(WIDTH,192,generator=rng)
            u=torch.linalg.qr(torch.cat((base,g),1),mode="reduced").Q[:,-192:].contiguous()
            self.orth=max(float(torch.linalg.matrix_norm(v,2)) for v in (base.T@u,u.T@u-torch.eye(192)))
            require(self.orth<1e-4,"synthetic basis")
            self.register_buffer("u",u)
            self.register_buffer("sham",F.normalize(torch.randn(1,116,WIDTH,generator=rng),dim=-1))
            self.W=nn.Linear(17,WIDTH,bias=False)
            self.W.weight.copy_(torch.randn(WIDTH,17,generator=rng)*0.001)
        self.eval()

    @torch.no_grad()
    def before_W(self,x,v,mode):
        if mode=="sham":
            return self.sham.expand(len(x),-1,-1).contiguous()
        # Raw and phase-bearing lanes never reach the negative-control projection.
        from public.iq_frontend import build_spectral_coherence_features, build_metadata_features, AcquisitionMetadata
        if mode=="metadata_only":
            x=torch.zeros_like(x)  # also remove RMS
        if mode!="full":
            packet=torch.zeros(len(x),116,WIDTH,device=x.device)
            if mode=="power_only":
                lengths=torch.full((len(x),),SAMPLES,dtype=torch.long,device=x.device)
                spec=build_spectral_coherence_features(x,lengths,power_only=True)
                packet[:,64:88]=F.linear(spec,self.spec)
            rms=(x.real.square()+x.imag.square()).mean(-1).sqrt()
            metadata=build_metadata_features([AcquisitionMetadata()]*len(x),rms,device=x.device)
            packet[:,88:92]=F.linear(metadata,self.meta)
            return packet
        raw,spec,meta=self.legacy.encode_features(x)
        base=torch.cat([F.linear(y,w) for y,w in zip((raw,spec,meta),(self.raw,self.spec,self.meta))],1)
        self.calls+=1
        h=self.encoder(x,v).squeeze(1)
        require(h.shape==(len(x),24,192) and h.dtype==torch.float32, "C25 sketch geometry")
        rel=F.linear(h.contiguous(),self.u)*0.6570129990577698
        return torch.cat((base,rel),1)

    def forward(self,iq,acquired=None,*,mode="full"):
        require(mode in ("full",*MODES),"mode")
        if iq is None:
            return None
        require(iq.dtype==torch.complex64 and iq.ndim==2 and iq.shape[1]==SAMPLES
                and 1<=len(iq)<=16,"page contract")
        if acquired is None:
            acquired=torch.ones_like(iq,dtype=torch.bool)
        require(acquired.shape==iq.shape and acquired.dtype==torch.bool and acquired.device==iq.device,"mask")
        active=acquired.any(-1)
        if not active.any():
            return None
        v=acquired[active]
        x=torch.where(v,iq[active],0)
        require(x.isfinite().all(),"visible nonfinite")
        require(v.all(), "partial intra-page masks not in this smoke")
        with torch.autocast(device_type=x.device.type,enabled=False):
            z=self.before_W(x,v,mode)
            require(z.shape==(len(x),116,WIDTH) and z.isfinite().all() and z.dtype==torch.float32,"before W")
            a=z[:,:92]
            rel=z[:,92:]
            if mode=="full":
                rel=rel+self.W(structural(v))
            result=torch.cat((a,rel),1).bfloat16()
            require(torch.equal(a.bfloat16(),result[:,:92]) and result.isfinite().all(),"legacy or finite")
            return result.reshape(1,-1,WIDTH)

