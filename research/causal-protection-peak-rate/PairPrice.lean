import RateGap
namespace Reveal
variable {O : Type} [Fintype O] {T m i c A : ℕ}

def pairPeak (A T m i : ℕ) :=
  max (pairWidth A (T-(m+1)) (m+1) (i-1))
      (pairWidth A (T-(m+1)) (m+1) i)

def pairPrice (A T m i : ℕ) :=
  max (roundRate (T-2) (m+2)) (roundRate (pairPeak A T m i) (m+1))

theorem pair_price_iff (wide : 2≤A) (pivot : Crosses A (T-(m+1)) (m+1) i) :
    pairPrice A T m i≤c ↔ T-2≤c*(m+2) ∧
      ∀ j, 2*j≤m+1 → pairWidth A (T-(m+1)) (m+1) j≤c*(m+1) := by
  rw [pairPrice,max_le_iff,round_iff (by omega),round_iff (by omega),
    just_two_depths wide pivot]
  rfl

theorem pair_price_lower (wide : 2≤Fintype.card O) (large : 8≤m)
    (band : Band (Fintype.card O) T m)
    (pivot : Crosses (Fintype.card O) (T-(m+1)) (m+1) i) :
    pairPrice (Fintype.card O) T m i≤hardRate wide T := by
  apply (pair_price_iff wide pivot).mpr
  refine ⟨lower_band wide (by omega) band,?_⟩
  intro j cap
  have room := (band_slots wide (show 2≤m by omega)).trans band.1
  exact uniform_obligation wide (hard_attains wide T) (by omega) cap

theorem pair_price_upper (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m) (band : Band (Fintype.card O) T m)
    (pivot : Crosses (Fintype.card O) (T-(m+1)) (m+1) i) :
    softRate F wide T≤pairPrice (Fintype.card O) T m i+1 := by
  have h := (pair_price_iff wide pivot).mp le_rfl
  apply least_soft wide
  apply (peak_soft_exact wide large band).mpr
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
  intro I Y fi de C R z ok x s stop
  have p := h.2 ((m+1)/2) (by omega)
  rw [show T-(m+1)=s by omega] at p
  have g := compare_total wide ok stop x
  rw [Nat.add_mul _ 1,Nat.one_mul]
  exact g.trans (Nat.add_le_add_right p _)

theorem pair_bracket (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (large : 8≤m)
    (band : Band (Fintype.card O) T m)
    (pivot : Crosses (Fintype.card O) (T-(m+1)) (m+1) i) :
    pairPrice (Fintype.card O) T m i≤hardRate wide T ∧
    hardRate wide T≤softRate F wide T ∧
    softRate F wide T≤pairPrice (Fintype.card O) T m i+1 :=
  ⟨pair_price_lower wide large band pivot,rate_order F wide T,
    pair_price_upper F wide large band pivot⟩

theorem binary_middle (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let wide : 2≤Fintype.card Bool := by decide
    208≤hardRate wide 2500 ∧ hardRate wide 2500≤softRate F wide 2500 ∧
    softRate F wide 2500≤209 := by
  have wide : 2≤Fintype.card Bool := by decide
  exact pair_bracket (m:=11) (i:=2) (T:=2500) F wide (by decide)
    (by unfold Band;decide) middle_example.1

#print axioms pair_price_iff
#print axioms pair_price_lower
#print axioms pair_price_upper
#print axioms pair_bracket
#print axioms binary_middle
end Reveal
