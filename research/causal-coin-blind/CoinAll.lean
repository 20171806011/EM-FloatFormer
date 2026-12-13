import CoinFinite
import CoinExcursion
import CoinAligned
import CoinRare
import CoinTerminal
import CoinAlong

noncomputable section
namespace Needle

/-- Main protocol, with the fixed-cut and Markov controls adjacent. -/
theorem blind_result (w T : ℕ) :
    (UniformRoom w truth T (1/16) ↔ width T ≤ w) ∧
    (Snapshot w T ↔ instant T ≤ w) ∧
    (MeanRoom w mix truth T (1/16) ↔ expectedWidth T ≤ w) ∧
    (∀ n, risk short mix truth n ≤ 1/16) ∧
    (0 < T → ((UniformRoom w nextMark T (1/16) ↔ 2 ≤ w) ∧
        (MeanRoom w chain nextMark T (1/16) ↔ 2 ≤ w))) ∧
    (∀ t n, BlockTwo mix (t+1) (n+1) ∧ BlockTwo chain (t+1) (n+1)) :=
  ⟨blind_width w T,static_width w T,mean_width w T,fun n => (mean_forever n).trans (by norm_num),
    chain_width w T,aligned_blocks⟩

end Needle

#print axioms Needle.blind_result
