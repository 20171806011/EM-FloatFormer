# Joint cache and polynomial-reader design

Start: 26ad918a6271e9748bd0c623c00ce19a00f9e77a. Independent branch:
research/phase2-joint-cache-degree.

The unrestricted 7/8-budget endpoint remains OPEN: no construction below
degree exponent 1/4, and no unconditional arbitrary-encoder improvement
over the inherited 1/8 lower, is claimed here.

First milestone, TRADEOFF.md: change the tangent anchor, coarse precision,
period and a COUNTED source block label together. In this explicitly defined
new family, the optimal frontier is gamma=2(1-beta), 7/8<=beta<=1. For
example degree exponent 1/8 is attainable at cache coefficient 15/16,
not at 7/8. A uniform nonempty-message count and block-aware orbit lower
show why precision-varying/sublogarithmic orbit cuts do not improve this
family's 7/8 endpoint. This is not the previous fixed-cache theorem relabelled
as an arbitrary-encoder result.

The deployed reader is an actual real polynomial, all coefficients selected
from the complete finite message and query BEFORE the single observation.
The proof controls the entire Gaussian risk. No output clipping, second
read, hidden source coefficient or free block index is used.

```bash
bash research/joint_cache_degree/check.sh /absolute/path/to/pinned/mathlib4
python3 research/joint_cache_degree/check_joint_reader.py --cert-only
python3 research/joint_cache_degree/check_joint_reader.py --dps 500
python3 research/joint_cache_degree/check_joint_reader.py --dps 700 --case 0
```

VERIFICATION.md separates actually compiled core lemmas, written assembly
and finite full-Gaussian numerical diagnostics. Subsequent results will be
archived separately instead of withholding this reproducible milestone.
