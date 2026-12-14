"""Explicitly separate CPU-only diagnostic binder. Never a native binder."""
from pathlib import Path
from types import SimpleNamespace
import platform

LABEL = "C-LINUX-G2-CPU-v1"
ORIGIN = "authentic_C25__linux_diagnostic__NOT_NATIVE"
LINUX_U = "3f454bffa0909bb69ce85051eddca124db06007087d7ba40ed700564821cdaac"
HIST_U = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
W_SHA = "30a99a5fb51f03ad36575d5af0bacff1cd5200d2c15619bbe98cd3c4b30e26ab"
MODES = {"full":"full", "power_only":"power_only", "metadata_only":"meta_only"}
C25 = "v2f_ext_c_g025"
BETA = 0.6570129990577698
SRC_REF = "0c0a8e9138bf2f9d17412b5a374d28d27ef380e87fb009eccb73c2fef33e608c"
FRONT_REF = "8b1cb8135d6eef8a9a2c32ca277d98192559732bfda637e833785b28c8fcf678"
ASSET_PAIR = {
    "stage14b_full_final.pt":"ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698",
    "phase2_global_recon_only_s24101_exported.pt":"a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e",
}


class Reject(ValueError):
    pass


def need(flag, reason):
    if not flag:
        raise Reject(reason)


def u_gate(value):
    need(value == LINUX_U, "LINUX_DIAGNOSTIC_U_MISMATCH")


def device_policy(device):
    need(device == "cpu", "LINUX_DIAGNOSTIC_CPU_ONLY")


def make_bound(parent, packet, cls, *, target="cpu"):
    """Accept only caller's pinned original modules and original G2 type.
    Operates in a verified zero-update CPU process. No target-device fallback.
    """
    device_policy(target)
    import torch
    from torch import nn
    from torch.nn import functional as F
    import inspect
    need(torch.version.cuda is None and str(torch.__version__) == "2.14.1+cpu"
         and platform.system() == "Linux" and platform.machine() == "x86_64",
         "LINUX_CPU_VERSION")
    need(parent.G2_SHA == SRC_REF and parent.C25 == C25
         and parent.FRONTEND_PARAMETER_DIGEST == FRONT_REF
         and parent.HIST == (ASSET_PAIR | {"U": HIST_U, "beta_r": BETA}), "PARENT_LOCK")
    need(packet.filehash(Path(parent.__file__)) == "de0b9459d1a5234dd313b1b37475dd5b5bbf883ad98fad838ee258ef1041f179"
         and packet.filehash(Path(packet.__file__)) == "0c639c2e150bbae8288d0060da2854ce41e7efd2fc8d26c1035e15d232de8b13"
         and packet.filehash(Path(inspect.getfile(cls))) == SRC_REF, "PARENT_SOURCE")
    need(cls.__name__ == "Qwen35HostPrefixAdapter" and packet.SEED == 613
         and packet.WIDTH == 2560, "PARENT_ABI")

    def check(adapter, mode):
        need(type(mode) is str and mode in MODES, "UNKNOWN_MODE")
        need(type(adapter) is cls, "ORIGINAL_G2_TYPE")
        f = adapter.frontend
        need(adapter.mode == mode and f.mode == MODES[mode], "MODE_ALIAS")
        need(f.encoder_variant == C25 and f.encoder.variant == C25, "C25_VARIANT")
        need(adapter.source_sha256 == ASSET_PAIR["phase2_global_recon_only_s24101_exported.pt"]
             and adapter.stage14b_sha256 == ASSET_PAIR["stage14b_full_final.pt"], "ASSETS")
        need(all(t.device == torch.device("cpu") for t in
                 tuple(adapter.parameters()) + tuple(adapter.buffers())), "SOURCE_DEVICE")
        need(not any(m.training for m in adapter.modules()) and
             all(not p.requires_grad and p.grad is None and p.dtype == torch.float32
                 for p in adapter.parameters()), "SOURCE_FREEZE")
        need(f.u.shape == (2560,192) and f.u.dtype == torch.float32, "U_LAYOUT")
        u_gate(packet.sha(f.u))
        need(f.beta_r == BETA and 0 <= float(adapter.orth) < 1e-4, "U_ORTH_OR_BETA")
        need(parent.old_hash(f) == FRONT_REF, "ORIGINAL_FRONT_PARAMETER_HASH")
        w = adapter.W
        need(type(w) is nn.Linear and w.bias is None and w.weight.shape == (2560,17)
             and torch.isfinite(w.weight).all() and packet.sha(w.weight) == W_SHA, "ORIGINAL_W")
        return f

    class InProcessC25(parent.InProcessC25):
        def __init__(self, full, power_only, metadata_only):
            src = dict(full=full,power_only=power_only,metadata_only=metadata_only)
            need(len({id(a) for a in src.values()}) == 3
                 and len({id(a.frontend) for a in src.values()}) == 3, "ALIASED_ORIGINAL")
            origins = {name:check(a,name) for name,a in src.items()}
            nn.Module.__init__(self)
            self.origins = nn.ModuleDict(origins)
            self.calls = 0
            self.origin = ORIGIN
            self.orth = float(full.orth)
            gen = torch.Generator(device="cpu").manual_seed(613)
            self.register_buffer("sham",F.normalize(torch.randn(1,116,2560,generator=gen),dim=-1))
            self.W = nn.Linear(17,2560,bias=False,device="meta")
            self.W.weight = nn.Parameter(full.W.weight.detach().clone())
            need(self.W.weight.data_ptr() != full.W.weight.data_ptr()
                 and packet.sha(self.W.weight) == W_SHA, "W_COPY")
            self.eval()
            need([n for n,p in self.named_parameters() if p.requires_grad] == ["W.weight"],
                 "W_ONLY")

        def parity_before_use(self, adapters, fixture):
            # The ordinary E3 entry invokes direct, monitored equality on Flat.
            # Do not offer an unmonitored shortcut with different semantics.
            raise Reject("USE_AUDITED_E3_PARITY_ENTRY")

    return SimpleNamespace(check=check,InProcessC25=InProcessC25,label=LABEL)
