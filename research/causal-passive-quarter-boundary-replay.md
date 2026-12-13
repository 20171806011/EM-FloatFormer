# Replaying the quarter-boundary supplement

The [source bundle](causal-passive-quarter-boundary/README.md) retains its original paths in the internal documentation. Its fixed prerequisites are the [all-labels package](https://github.com/20171806011/EM-FloatFormer/tree/f20103d29d096cc9926c27dcfb58eee588b1f010/research/causal-passive-all-labels) and the [rigidity package](https://github.com/20171806011/EM-FloatFormer/tree/452e4d049c7a6c762ca0cbb59e247267f66fea62/research/causal-passive-rigidity). To reproduce the independently verified fresh pass, with pinned Lean 4.36.0 available, run from the root of this branch:

```sh
root=$(pwd -P)
cd "$root/research/causal-passive-quarter-boundary"
PASSIVE_Q_DIR="$root/research/causal-passive-all-labels" \
PASSIVE_RIGIDITY_DIR="$root/research/causal-passive-rigidity" bash verify.sh --fresh
```

The two named three-symbol words in the bundle witness the jump for the example controller, not for every permitted controller by the third arrival. The general lower bound uses actual reachable histories at a common, sufficiently late time. The change is exactly a doubling at prediction error 1/32; for the rest of the proved error interval the two expressions need not have ratio two.
