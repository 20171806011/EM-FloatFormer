"""Question-free structural smoke inputs and explicit separation of frontend origins."""
from contextlib import contextmanager
import hashlib
from pathlib import Path
import sys
import torch
from torch import nn
from torch.nn import functional as F
from .admission import need, PAGES
from e2.evidence import sha

WIDTH = 2560
SAMPLES = 8192
MODES = ("power_only", "metadata_only", "sham")


def signal(pages, variant=0, *, device="cpu"):
    """Public deterministic bursts. Twins preserve power (1) or change RMS/time (2)."""
    need(type(pages) is int and pages in PAGES and type(variant) is int and variant in (0,1,2),
         "invalid signal request")
    x = torch.zeros(pages, SAMPLES, dtype=torch.complex64)
    n = torch.arange(128, dtype=torch.float64)
    for i in range(pages):
        burst = torch.exp(2j * torch.pi * (i+3) * n/128).to(torch.complex64)
        x[i, 768:896] = burst
        x[i, 6656:6784] = (-1 if variant == 1 else 1) * (0.75+i/64) * burst
    if variant == 2:
        x = x.roll(384, dims=1) * 1.75
    x = x.reshape(1, -1).to(device)
    return x, torch.ones_like(x, dtype=torch.bool)


def _structural(v):
    z = torch.zeros(len(v),24,17,device=v.device)
    z[:,:,3] = ((torch.arange(8,device=v.device)+0.5)/8).repeat(3)
    for i in range(3):
        z[:,8*i:8*(i+1),4+i] = 1
    z[:,:,7] = v.float().reshape(len(v),8,-1).mean(-1).repeat(1,3)
    z[:,:,14] = v.float().mean(-1,keepdim=True)
    z[:,:,16] = 1
    return z


class TinyPacket(nn.Module):
    """CPU-only test double for 92+24 row ABI, not the real physical encoder."""
    def __init__(self):
        super().__init__()
        need(torch.version.cuda is None, "CPU-only fixture")
        self.origin = "synthetic_rows_not_C25"
        self.calls = 0
        rng = torch.Generator().manual_seed(613)
        self.register_buffer("basis", torch.randn(4,WIDTH,generator=rng)*0.01)
        self.register_buffer("sham", F.normalize(torch.randn(1,116,WIDTH,generator=rng),dim=-1))
        self.W = nn.Linear(17,WIDTH,bias=False)
        with torch.no_grad():
            self.W.weight.copy_(torch.randn(WIDTH,17,generator=rng)*0.001)
        self.eval()

    def forward(self, iq, acquired, *, mode):
        if not acquired.any():
            return None
        need(acquired.all() and iq.isfinite().all(), "invalid fixture")
        if mode == "sham":
            return self.sham.repeat(len(iq),1,1).bfloat16().reshape(1,-1,WIDTH)
        z = torch.zeros(len(iq),116,WIDTH)
        z[:,88:92] = self.basis[0]  # metadata excludes RMS
        if mode != "metadata_only":
            cells = iq.reshape(len(iq),64,128)
            power = cells.abs().square().mean(-1)
            z[:,64:88] = power.reshape(len(iq),8,8).sum(-1).repeat(1,3)[...,None] * self.basis[1]
        if mode == "full":
            self.calls += 1
            z[:,:64] = (cells.real[:,:,0,None] * self.basis[2]
                         + cells.imag[:,:,0,None] * self.basis[3])
            z = torch.cat((z[:,:92], self.W(_structural(acquired))), dim=1)
        return z.bfloat16().reshape(1,-1,WIDTH)


class Flat(nn.Module):
    """Strict flat batch-one ABI into per-page Packet. No raw exports."""
    def __init__(self, packet):
        super().__init__()
        self.packet = packet
        self.eval()

    @property
    def W(self):
        return self.packet.W

    @property
    def calls(self):
        return self.packet.calls

    def forward(self, iq, acquired, *, mode="full"):
        need(mode in ("full", *MODES), "mode")
        if iq is None:
            need(acquired is None, "orphan mask")
            return None
        need(type(iq) is torch.Tensor and iq.ndim == 2 and iq.shape[0] == 1 and
             iq.shape[1] in tuple(n*SAMPLES for n in PAGES) and iq.dtype == torch.complex64 and
             not iq.requires_grad and iq.device == self.W.weight.device, "I/Q ABI")
        need(type(acquired) is torch.Tensor and acquired.dtype == torch.bool and
             acquired.shape == iq.shape and acquired.device == iq.device, "mask ABI")
        if not acquired.any():
            return None
        need(acquired.all() and iq.isfinite().all(), "visible finite dense only")
        start = self.calls
        x, v = (t.reshape(-1,SAMPLES) for t in (iq, acquired))
        result = self.packet(x,v,mode=mode)
        need(self.calls == start + int(mode=="full"), "encoder cut, repetition or bypass")
        need(result.dtype == torch.bfloat16 and result.shape == (1,116*len(x),WIDTH)
             and result.device == iq.device and result.isfinite().all(), "packet ABI")
        return result


# Parent file pins from v2j_c_cpu_cache_fork/host at 256c70c3. Neither
# CLI path nor caller can change which modules or public source bytes run.
PINS = {
    "bound_local.py":"de0b9459d1a5234dd313b1b37475dd5b5bbf883ad98fad838ee258ef1041f179",
    "packet.py":"0c639c2e150bbae8288d0060da2854ce41e7efd2fc8d26c1035e15d232de8b13",
    "public/__init__.py":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "public/c25.py":"24bca08175f02162b105f829771afb22b3e443c0853b1c86902deed6c4e7fa86",
    "public/iq_frontend.py":"5865ed7d33b0d44a95e07a38b0eeb957bf46cce41a83ea433080044743e819f8",
    "public/phase2_v2e_encoder.py":"8f6b2d4aadbc4b10529fec496d878593ecf71cbf8072bce814b4bd6c6c863894",
    "public/phase2_v2f_encoder.py":"3d531c015c0f03782b556a131ec66b127cec3fd2fa5cc19f37d52a54c3967a46",
    "public.lock.json":"5130033b5c9ab20a77a8870c57cde89285663ee0c2a7038d20410b5633c23e46",
    "qwen.lock.json":"4633b6970e981e4a05767ca69fceeb784a907d85e3e75af5cb709a1041bf9945",
}


@contextmanager
def verified_parent(root):
    """Import only pinned source bytes; never add a caller-controlled dir to sys.path."""
    from importlib.machinery import SourceFileLoader
    from importlib.util import module_from_spec, spec_from_loader
    root = Path(root)
    need(root.is_dir() and not root.is_symlink() and not (root/"public").is_symlink(), "parent location")
    raw = {}
    for rel, pin in PINS.items():
        file = root / rel
        need(not file.is_symlink() and file.is_file() and file.stat().st_size < 100_000, "parent file")
        raw[rel] = file.read_bytes()
        need(hashlib.sha256(raw[rel]).hexdigest() == pin, "parent source drift")
    load = (("public","public/__init__.py"), ("public.phase2_v2e_encoder","public/phase2_v2e_encoder.py"),
            ("public.c25","public/c25.py"), ("public.iq_frontend","public/iq_frontend.py"),
            ("packet","packet.py"), ("bound_local","bound_local.py"))
    need(not any(name in sys.modules for name,_ in load), "non-isolated parent modules")

    class Pinned(SourceFileLoader):
        def get_code(self, fullname):
            return self.source_to_code(raw[dict(load)[fullname]], self.path)

    try:
        for name, rel in load:
            loader = Pinned(name, str(root/rel))
            module = module_from_spec(spec_from_loader(name, loader))
            if name == "public":
                module.__path__ = []  # no search for additional unpinned siblings
            sys.modules[name] = module
            loader.exec_module(module)
        yield sys.modules["packet"], sys.modules["bound_local"]
    finally:
        for name, _ in reversed(load):
            sys.modules.pop(name, None)


def bind_original(bound, adapters, device, monitor):
    """Requires externally approved *co-located* objects. Never opens a private file."""
    need(set(adapters) == {"full","power_only","metadata_only"}, "original adapters")
    for mode, adapter in adapters.items():
        bound.check(adapter, mode)
    packet = bound.InProcessC25(**adapters).to(device)
    frontend = Flat(packet)
    for p in PAGES:
        x, mask = signal(p, 2, device=device)
        with torch.no_grad():
            for mode, adapter in adapters.items():
                with monitor.measure(f"parity.{p}.{mode}", "G2"):
                    reference = adapter(x.reshape(p,SAMPLES), mask.reshape(p,SAMPLES))
                with monitor.measure(f"parity.{p}.{mode}", "binding"):
                    got = frontend(x,mask,mode=mode)
                need(reference.dtype == got.dtype and reference.shape == got.shape
                     and reference.device == got.device and sha(reference) == sha(got), "G2 byte mismatch")
    need(frontend.calls == 4, "parity encoder count")
    return frontend
