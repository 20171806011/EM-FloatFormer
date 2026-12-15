import Std
namespace RankQuery
theorem absentHeavier (b wi wj threshold : Nat)
    (h0 : b < threshold) (h1 : threshold ≤ b + wi) (h2 : wi ≤ wj) :
    b < threshold ∧ threshold ≤ b + wj := by omega
theorem swapHeavier (b wi wj threshold : Nat)
    (h0 : b < threshold) (h1 : threshold ≤ b + wi) (h2 : wi ≤ wj) (h3 : wj ≤ b) :
    b - wj + wi < threshold ∧ threshold ≤ (b - wj + wi) + wj := by omega
theorem noStop (b rem threshold : Nat) (h0 : b < threshold) (h1 : threshold ≤ b+rem) :
    ¬ threshold ≤ b ∧ threshold ≤ b+rem := by omega
def truth (a b c : Nat) : Prop := 2 ≤ a+b+c
theorem promisedPolicy (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hp : b ≤ c) :
    truth a b c ↔ (if a = 0 then b = 1 else c = 1) := by
  unfold truth
  split <;> omega
theorem pairsFail :
    (¬ truth 1 0 0 ∧ truth 1 0 1) ∧
    (¬ truth 0 0 1 ∧ truth 0 1 1) ∧
    (¬ truth 0 0 1 ∧ truth 1 0 1) := by unfold truth; decide
end RankQuery
