# Replaying the passive rigidity supplement

The [supplement](causal-passive-rigidity/README.md) is archived byte for byte. Its locally named foundation `lv5-passive-q-20261213` corresponds to [the pinned all-labels package](https://github.com/20171806011/EM-FloatFormer/tree/f20103d29d096cc9926c27dcfb58eee588b1f010/research/causal-passive-all-labels). The local path in two internal links was preserved along with the manifest.

From this branch's repository root, with the pinned Lean 4.36.0 available:

```sh
root=$(pwd -P)
cd "$root/research/causal-passive-rigidity"
PASSIVE_Q_DIR="$root/research/causal-passive-all-labels" bash verify.sh --fresh
```

The proof concerns the P4 passive model: eventual update rigidity up to per-time relabeling, not canonical behavior at the first observation, and a joint budget result for four labels. The appendix's higher-label budget formula is written and exact-tested rather than Lean-checked. None of this is an active-sensor or real-host experiment.
