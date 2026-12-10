import Std

namespace SmallPilot

def excess (a eta : Int) : Int := max (a-eta) 0

theorem excess_nonneg (a eta : Int) : 0 ≤ excess a eta := by
  exact Int.le_max_right _ _

theorem excess_of_le (a eta : Int) (h : a ≤ eta) : excess a eta = 0 := by
  exact Int.max_eq_right (by omega)

theorem excess_of_ge (a eta : Int) (h : eta ≤ a) : excess a eta = a-eta := by
  exact Int.max_eq_left (by omega)

theorem weak_pair_candidate (eta x y z : Int)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hc : x+y+z ≤ 4*eta) : excess x eta + excess y eta ≤ eta := by
  by_cases h : x ≤ eta
  · rw [excess_of_le _ _ h]
    by_cases h2 : y ≤ eta
    · rw [excess_of_le _ _ h2]; omega
    · rw [excess_of_ge _ _ (by omega)]; omega
  · rw [excess_of_ge _ _ (by omega), excess_of_ge _ _ (by omega)]; omega

theorem four_cheap_prism (eta a b c d : Int)
    (_ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcost : a+b+c+d ≤ 4*eta) :
    a + excess b eta + excess c eta ≤ eta := by
  by_cases hc : c ≤ eta
  · rw [excess_of_le _ _ (by omega), excess_of_le _ _ hc]; omega
  · rw [excess_of_ge c eta (by omega)]
    by_cases hb : b ≤ eta
    · rw [excess_of_le _ _ hb]; omega
    · rw [excess_of_ge b eta (by omega)]; omega

theorem four_moderate_pair (eta a b c d : Int)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcost : a+b+c+d ≤ 6*eta) : excess a eta + excess b eta ≤ eta := by
  by_cases hb : b ≤ eta
  · rw [excess_of_le _ _ (by omega), excess_of_le _ _ hb]; omega
  · rw [excess_of_ge b eta (by omega)]
    by_cases h : a ≤ eta
    · rw [excess_of_le _ _ h]; omega
    · rw [excess_of_ge a eta (by omega)]; omega

theorem prism_square_cheap (eta x y z : Int) (hx : 0 ≤ x) (hxy : x ≤ y)
    (_hz0 : 0 ≤ z) (hx2 : x ≤ 2*eta) (hz2 : z ≤ 2*eta)
    (hcost : x+y+z ≤ 4*eta) : excess x eta + excess z eta ≤ eta := by
  by_cases h : x ≤ eta
  · rw [excess_of_le _ _ h]
    by_cases h' : z ≤ eta
    · rw [excess_of_le _ _ h']; omega
    · rw [excess_of_ge _ _ (by omega)]; omega
  · rw [excess_of_ge _ _ (by omega)]
    by_cases h' : z ≤ eta
    · rw [excess_of_le _ _ h']; omega
    · rw [excess_of_ge _ _ (by omega)]; omega

def ThreeCovered (eta c0 c1 c2 : Int) : Prop :=
  ∃ y : Int, c0-eta ≤ y ∧ y ≤ c0+eta ∧
             c1-eta ≤ y ∧ y ≤ c1+eta ∧
             c2-eta ≤ y ∧ y ≤ c2+eta

theorem three_interval (eta c0 c1 c2 : Int) (_he : 0 ≤ eta)
    (h01 : c0-c1 ≤ 2*eta ∧ c1-c0 ≤ 2*eta)
    (h02 : c0-c2 ≤ 2*eta ∧ c2-c0 ≤ 2*eta)
    (h12 : c1-c2 ≤ 2*eta ∧ c2-c1 ≤ 2*eta) :
    ThreeCovered eta c0 c1 c2 := by
  refine ⟨max c0 (max c1 c2)-eta, ?_⟩
  simp only [Int.max_def]
  split <;> split <;> omega

theorem prism_common_three_biases (eta m x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z+excess x eta+excess y eta ≤ eta)
    (hB : excess x eta+excess y eta ≤ m) :
    ∃ b0 b1 b2 : Int,
      (-m ≤ b0 ∧ b0 ≤ m) ∧ (-m ≤ b1 ∧ b1 ≤ m) ∧ (-m ≤ b2 ∧ b2 ≤ m) ∧
      ThreeCovered eta (x+b0) (-x+b1) (-x+b2) ∧
      ThreeCovered eta (y+b0) (y+b1) (-y+b2) ∧
      (∀ b : Int, b = b0 ∨ b = b1 ∨ b = b2 →
        ∀ s : Bool, -eta ≤ (if s then z else -z)+b ∧ (if s then z else -z)+b ≤ eta) := by
  let u := excess x eta
  let v := excess y eta
  have hu : 0 ≤ u := excess_nonneg x eta
  have hv : 0 ≤ v := excess_nonneg y eta
  have hup : x-eta ≤ u := Int.le_max_left _ _
  have hvp : y-eta ≤ v := Int.le_max_left _ _
  have hu2 : u ≤ x := by
    by_cases ht : eta ≤ x
    · dsimp [u]; rw [excess_of_ge _ _ ht]; omega
    · dsimp [u]; rw [excess_of_le _ _ (by omega)]; omega
  have hv2 : v ≤ y := by
    by_cases ht : eta ≤ y
    · dsimp [v]; rw [excess_of_ge _ _ ht]; omega
    · dsimp [v]; rw [excess_of_le _ _ (by omega)]; omega
  change z+u+v ≤ eta at h
  change u+v ≤ m at hB
  refine ⟨-u-v,u-v,u+v,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
              ⟨by omega,by omega⟩,?_,?_,?_⟩
  · apply three_interval
    all_goals omega
  · apply three_interval
    all_goals omega
  · intro b hb s
    rcases hb with hb|hb|hb <;> subst b <;> cases s <;> simp <;> omega

/- All worlds with total varying amplitude ≤ eta+m can share one report.
   Include 0 as a center to enforce |b|≤eta on every fixed output, and clip
   the bias interval independently to [-m,m]. -/
theorem weak_common_interval (eta m : Int) (centers : List Int)
    (hm : 0 ≤ m) (_hmη : m ≤ eta)
    (ha : ∀ x ∈ centers, -eta-m ≤ x ∧ x ≤ eta+m)
    (hspan : ∀ x ∈ centers, ∀ y ∈ centers, x-y ≤ 2*eta) :
    ∃ b, -m ≤ b ∧ b ≤ m ∧ ∀ x ∈ centers, -eta ≤ x+b ∧ x+b ≤ eta := by
  cases hn : centers.min? with
  | none =>
    simp at hn
    exact ⟨0, by omega, hm, by simp [hn]⟩
  | some lo =>
    have hlo := (List.min?_eq_some_iff (fun a : Int => Int.le_refl a)
      (fun a b => by simp only [Int.min_def]; split <;> simp)
      (fun a b c => Int.le_min) (fun a b _ _ hab hba => Int.le_antisymm hab hba)).mp hn
    have hb := ha lo hlo.1
    refine ⟨max (-m) (-eta-lo), ?_⟩
    simp only [Int.max_def]
    split
    · refine ⟨by omega, by omega, ?_⟩
      intro x hx
      have hxl := hlo.2 x hx
      have hxs := hspan x hx lo hlo.1
      omega
    · refine ⟨Int.le_refl _, by omega, ?_⟩
      intro x hx
      have hxl := hlo.2 x hx
      have hxb := ha x hx
      omega

theorem four_cheap_prism_bounded (eta m a b c d : Int)
    (hm : 0 ≤ m) (hmη : m ≤ eta) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcost : a+b+c+d ≤ 2*(eta+m)) :
    a + excess b eta + excess c eta ≤ eta ∧ excess b eta + excess c eta ≤ m := by
  by_cases hc : c ≤ eta
  · rw [excess_of_le b eta (by omega), excess_of_le c eta hc]; omega
  · rw [excess_of_ge c eta (by omega)]
    by_cases hb : b ≤ eta
    · rw [excess_of_le b eta hb]; omega
    · rw [excess_of_ge b eta (by omega)]; omega

theorem n_three_cheap_pair_bounded (eta m a b c : Int)
    (hm : 0 ≤ m) (hmη : m ≤ eta) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hcost : a+b+c ≤ 2*(eta+m)) :
    excess a eta + excess b eta ≤ m := by
  by_cases hb : b ≤ eta
  · rw [excess_of_le a eta (by omega), excess_of_le b eta hb]; omega
  · rw [excess_of_ge b eta (by omega)]
    by_cases ht : a ≤ eta
    · rw [excess_of_le a eta ht]; omega
    · rw [excess_of_ge a eta (by omega)]; omega

theorem four_moderate_pair_bounded (eta m a b c d : Int)
    (hm : 0 ≤ m) (hmη : m ≤ eta) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcost : a+b+c+d ≤ 3*(eta+m)) :
    excess a eta + excess b eta ≤ m := by
  by_cases hb : b ≤ eta
  · rw [excess_of_le a eta (by omega), excess_of_le b eta hb]; omega
  · rw [excess_of_ge b eta (by omega)]
    by_cases ht : a ≤ eta
    · rw [excess_of_le a eta ht]; omega
    · rw [excess_of_ge a eta (by omega)]; omega

theorem prism_square_cheap_bounded (eta m x y z : Int)
    (hm : 0 ≤ m) (hmη : m ≤ eta) (_hx : 0 ≤ x) (hxy : x ≤ y)
    (_hz0 : 0 ≤ z) (hx2 : x ≤ eta+m) (hz2 : z ≤ eta+m)
    (hcost : x+y+z ≤ 2*(eta+m)) :
    excess x eta + excess z eta ≤ m := by
  by_cases h : x ≤ eta
  · rw [excess_of_le x eta h]
    by_cases h' : z ≤ eta
    · rw [excess_of_le z eta h']; omega
    · rw [excess_of_ge z eta (by omega)]; omega
  · rw [excess_of_ge x eta (by omega)]
    by_cases h' : z ≤ eta
    · rw [excess_of_le z eta h']; omega
    · rw [excess_of_ge z eta (by omega)]; omega

/- A one-coordinate flip aliases through the same report at the closed threshold. -/
theorem singleton_overlap (eta m a : Int) (hm : 0 ≤ m) (hmη : m ≤ eta)
    (ha : 0 ≤ a) (hc : a ≤ eta+m) :
    ∃ b : Int, 0 ≤ b ∧ b ≤ m ∧ -eta ≤ a-b ∧ a-b ≤ eta := by
  refine ⟨excess a eta,excess_nonneg a eta,?_,?_,?_⟩
  all_goals
    by_cases h : a ≤ eta
    · rw [excess_of_le _ _ h]; omega
    · rw [excess_of_ge _ _ (by omega)]; omega

theorem remaining_budget (eta cost lim : Int) (k j : Nat)
    (hc : 2*(j : Int)*eta < cost) (hl : lim ≤ 2*(k : Int)*eta) :
    lim-cost < 2*(k : Int)*eta-2*(j : Int)*eta := by omega

/- The same first uniform report can fit q+1 cutoffs for (q-1)d <= eta.
   Nuisance must be unrestricted or at least q*d for this construction. -/
theorem grouped_rank_common (eta d q j k : Int)
    (hd : 0 ≤ d) (hj : 1 ≤ j ∧ j ≤ q) (hk : 0 ≤ k ∧ k ≤ q)
    (hpack : (q-1)*d ≤ eta) :
    let y := (2*j-q-1)*d
    let bias := (2*k-q)*d
    let center := (if j ≤ k then -(eta+d) else eta+d)+bias
    (-eta ≤ y-center ∧ y-center ≤ eta) := by
  dsimp
  split
  next hk' =>
    have h1 := Int.mul_nonneg (show 0 ≤ k-j by omega) hd
    have h2 := Int.mul_nonneg (show 0 ≤ q-1-k+j by omega) hd
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc] at hpack h1 h2 ⊢
    omega
  next hk' =>
    have h1 := Int.mul_nonneg (show 0 ≤ j-k-1 by omega) hd
    have h2 := Int.mul_nonneg (show 0 ≤ q-j+k by omega) hd
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc] at hpack h1 h2 ⊢
    omega

#print axioms excess_nonneg
#print axioms excess_of_le
#print axioms excess_of_ge
#print axioms weak_pair_candidate
#print axioms four_cheap_prism
#print axioms four_moderate_pair
#print axioms prism_square_cheap
#print axioms three_interval
#print axioms prism_common_three_biases
#print axioms weak_common_interval
#print axioms four_cheap_prism_bounded
#print axioms n_three_cheap_pair_bounded
#print axioms four_moderate_pair_bounded
#print axioms prism_square_cheap_bounded
#print axioms singleton_overlap
#print axioms remaining_budget
#print axioms grouped_rank_common

end SmallPilot
