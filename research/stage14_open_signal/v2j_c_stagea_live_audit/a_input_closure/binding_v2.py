"""Versioned, non-default G2 adapter binding for an independently admitted worker.
No launch, I/O to private assets, relaxed U, or update; untested positive native route.
"""
from pathlib import Path
from types import SimpleNamespace
if __package__:
    from .g2_preflight import HISTORICAL_U, MODES, blob, need, projection_v2
else:
    from g2_preflight import HISTORICAL_U, MODES, blob, need, projection_v2

ORIGIN = "prebound_local_C25__metadata_alias_v2"


def versioned_binding(bound, packet, *, expected_device):
    """Accept reviewed original modules from e3.frontend.verified_parent only.
    The returned binder does not stage source objects or authorize anything.
    """
    import torch
    from torch import nn
    from torch.nn import functional as F
    need(expected_device in ("cpu","cuda:0"), "known same-device binding")
    need(blob(Path(bound.__file__)) == "de0b9459d1a5234dd313b1b37475dd5b5bbf883ad98fad838ee258ef1041f179"
         and blob(Path(packet.__file__)) == "0c639c2e150bbae8288d0060da2854ce41e7efd2fc8d26c1035e15d232de8b13"
         and bound.HIST["U"] == HISTORICAL_U, "unverified parent binding")
    def check(adapter,mode):
        projection_v2(bound,adapter,mode,expected_device)
        need(not adapter.training and not any(p.requires_grad or p.grad is not None
             for p in adapter.parameters()), "all original sources including W must be frozen")

    class ExactAliasC25(bound.InProcessC25):
        def __init__(self,full,power_only,metadata_only):
            supplied = dict(full=full,power_only=power_only,metadata_only=metadata_only)
            need(tuple(supplied) == MODES and len({id(a) for a in supplied.values()}) == len(MODES)
                 and len({id(a.frontend) for a in supplied.values()}) == len(MODES), "original distinct adapters")
            for m,a in supplied.items():
                check(a,m)
            # Only reached after all historical locks pass, including exact U.
            nn.Module.__init__(self)
            self.origins = nn.ModuleDict({m:a.frontend for m,a in supplied.items()})
            self.calls = 0
            self.origin = ORIGIN
            self.orth = float(full.orth)
            rng = torch.Generator().manual_seed(packet.SEED)
            sham = F.normalize(torch.randn(1,116,packet.WIDTH,generator=rng),dim=-1)
            self.register_buffer("sham",sham.to(expected_device))
            self.W = nn.Linear(17,packet.WIDTH,bias=False,device="meta")
            self.W.weight = nn.Parameter(full.W.weight.detach().clone(),requires_grad=True)
            need(packet.sha(self.W.weight) == packet.sha(full.W.weight)
                 and self.W.weight is not full.W.weight, "W exact separate copy")
            self.eval()
            need([(k,p) for k,p in self.named_parameters() if p.requires_grad] ==
                 [("W.weight",self.W.weight)], "W only")
            # Upstream forward and before_W are inherited verbatim.

        @torch.no_grad()
        def parity_before_use(self,adapters,fixture):
            need(set(adapters) == set(MODES) and len(fixture) == 16, "exact parity profiles")
            for k in MODES:
                check(adapters[k],k)
                need(self.origins[k] is adapters[k].frontend, "parity source drift")
                for n in (1,4,8,16):
                    x = fixture[:n]
                    ref, got = adapters[k](x), self(x,mode=k)
                    need(ref.dtype == got.dtype and ref.shape == got.shape and
                         ref.device == got.device and packet.sha(ref) == packet.sha(got),
                         "original G2 parity")
            return True

    return SimpleNamespace(check=check,InProcessC25=ExactAliasC25)
