import Std

namespace PilotDepth

/-- A legal rank test on the chosen linearly ordered chain has room for
each possible answer in a half-size remaining decision tree. -/
theorem splitFits (m cap : Nat) (hm : m ≤ 2*cap) :
    m/2 ≤ cap ∧ m-m/2 ≤ cap := by omega

theorem splitInternal (m : Nat) (hm : 2 ≤ m) :
    0 < m/2 ∧ m/2 < m := by omega

/-- A deterministic decision plan valid for an ordered finite list of
m compatible worlds. Each test asks on which side of an internal rank
threshold the true word lies. -/
inductive RankTree : Nat → Nat → Prop where
 | leaf {m q : Nat} : m ≤ 1 → RankTree m q
 | split {l r q : Nat} :
   0 < l → 0 < r → RankTree l q → RankTree r q → RankTree (l+r) (q+1)

/-- Any chain with ≤2^q words has a valid rank-test plan within q more shots. -/
theorem rankPlan (q m : Nat) (h : m ≤ 2^q) : RankTree m q := by
  induction q generalizing m with
  | zero =>
    apply RankTree.leaf
    simpa using h
  | succ q ih =>
    by_cases h1 : m ≤ 1
    · exact RankTree.leaf h1
    · have h2 : 2 ≤ m := by omega
      have hm : m ≤ 2*(2^q) := by simpa [Nat.pow_succ, Nat.mul_comm] using h
      obtain ⟨hl,hr⟩ := splitFits m (2^q) hm
      obtain ⟨hp,hlt⟩ := splitInternal m h2
      have H := RankTree.split hp (show 0 < m-m/2 by omega) (ih _ hl) (ih _ hr)
      simpa [Nat.add_sub_of_le (show m/2 ≤ m by omega)] using H

/-- For every integer k≥0, 30 + 15/(k+1) + 3k/2 ≥ 38 after
clearing denominators. The minimum occurs at k=2. -/
theorem exactThirtyMin (k : Int) (hk : 0 ≤ k) :
    0 ≤ (3*k-7)*(k-2) := by
  by_cases h : k ≤ 2
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem strictThreeShotExample : 147 < 4*38 := by decide

/-- In one c-way rank shot, probe the boundaries j*cap,
1 ≤ j < c. The remaining relative rank fits in cap positions. -/
theorem radixBudget (i c cap : Nat) (hp : 0 < cap) (hi : i < c*cap) :
    i/cap < c ∧ i%cap < cap ∧ cap*(i/cap)+i%cap = i ∧
    ∀ j, j*cap ≤ i ↔ j ≤ i/cap := by
  exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr hi, Nat.mod_lt i hp,
      Nat.div_add_mod i cap, fun _ => (Nat.le_div_iff_mul_le hp).symm⟩

/-- All internal threshold answers identify the correct next base-c digit. -/
theorem radixIdent (x y c : Nat) (hx : x < c) (hy : y < c)
    (hs : ∀ j, 0 < j → j < c → (j ≤ x ↔ j ≤ y)) : x = y := by
  by_cases h : x = y
  · exact h
  · by_cases h' : x < y
    · have := (hs y (by omega) hy).mpr (Nat.le_refl y)
      omega
    · have := (hs x (by omega) hx).mp (Nat.le_refl x)
      omega

end PilotDepth

#print axioms PilotDepth.splitFits
#print axioms PilotDepth.splitInternal
#print axioms PilotDepth.rankPlan
#print axioms PilotDepth.exactThirtyMin
#print axioms PilotDepth.strictThreeShotExample
#print axioms PilotDepth.radixBudget
#print axioms PilotDepth.radixIdent
