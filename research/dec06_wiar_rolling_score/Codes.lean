import Std
namespace Codes
def panel (ones twos : Nat) := ones+7*twos

theorem injective_counts (a b c d : Nat) (ha : a≤6) (hc : c≤6)
    (h : panel a b = panel c d) : a=c ∧ b=d := by
  unfold panel at h
  omega

theorem also_zero_count (a b c d : Nat) (ha : a+b≤6) (hc : c+d≤6)
    (h : panel a b = panel c d) : 6-a-b=6-c-d := by
  have h' := injective_counts a b c d (by omega) (by omega) h
  omega

theorem window_step (outgoing rest incoming : Nat) :
    (outgoing+rest)-outgoing+incoming=rest+incoming := by omega

theorem prefix_diff (p window : Nat) : p+window-p=window := by omega

theorem window_u8 (a b : Nat) (h : a+b≤6) : panel a b ≤ 42 := by
  unfold panel; omega

theorem prefix_u8 (a b : Nat) (h : a+b≤34) : panel a b ≤ 238 := by
  unfold panel; omega

#print axioms injective_counts
#print axioms also_zero_count
#print axioms window_step
#print axioms prefix_diff
#print axioms window_u8
#print axioms prefix_u8
end Codes
