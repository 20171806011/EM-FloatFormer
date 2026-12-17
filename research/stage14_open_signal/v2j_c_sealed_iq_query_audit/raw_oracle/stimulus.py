"""Public controlled civic baseband stimulus; decoder must not import this module."""
from hashlib import sha256

PAGE = 8192
N = 128
STARTS = ((1408,3968,6528),(896,3712,6912),(1536,4480,7040))
GAINS = ((8,16),(-4,2))
STEM = b"EMFF-CIVIL-SEALED-PILOT-v1:"
REFS = ((0,1048576),(0,1048833),(256,1048832))
WINDOWS = ((0,2048),(4096,6144),(6144,8192),(1408,1536),(1408,1535))
ACQUIRED = (True,)*PAGE
# Describes the only acquisition information, not a decoder input or clock fact.
METADATA = dict(profile="default_acquisition",pages=1,acquired_samples=8192)


def chip(k):
    return 1 if sha256(STEM+str(k).encode("ascii")).digest()[0]&1 else -1


def integer_sample_pair(z):
    return type(z) is tuple and len(z)==2 and all(type(x) is int for x in z)


def build(profile, gain, swap, *, matching_perturbation=None):
    """Independent bench generator. Optional perturbation rotates with each burst."""
    if type(profile) is not int or not 0<=profile<len(STARTS) or type(swap) is not bool:
        raise ValueError("unknown profile or orientation")
    if not integer_sample_pair(gain) or gain==(0,0):
        raise ValueError("need common nonzero complex gain")
    if matching_perturbation is None:
        matching_perturbation = ((0,0),)*N
    if len(matching_perturbation)!=N or not all(map(integer_sample_pair,matching_perturbation)):
        raise ValueError("invalid local perturbation table")
    for a,b in matching_perturbation:
        if 64*(a*a+b*b) > gain[0]**2+gain[1]**2:
            raise ValueError("outside robustness envelope")
    out = [(0,0)]*PAGE
    for start,sign in zip(STARTS[profile],(-1,1,1) if swap else (1,1,-1),strict=True):
        for k,(a,b) in enumerate(matching_perturbation):
            s=chip(k)
            out[start+k]=(sign*(s*gain[0]+a),sign*(s*gain[1]+b))
    return tuple(out)


def truth_table_only_for_audit(profile,swap):
    """Declared fixture table, deliberately not used by the raw estimator."""
    l,c,r=STARTS[profile]
    return {"reference":c,"same":r if swap else l,"inverted":l if swap else r,"length":N}
