import TwoFinitePrices

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section CeilDyadic

def ceilDyadic (k : ℕ) (x : ℝ) := (⌈(2:ℝ)^k*x⌉₊:ℝ)*pix k

theorem up_bounds (k : ℕ) {x : ℝ} (hx : 0≤x) :
    x≤ceilDyadic k x ∧ ceilDyadic k x≤x+pix k := by
  have he : (2:ℝ)^k*x*pix k=x := by rw [mul_comm _ x,mul_assoc,pix_mul,mul_one]
  constructor
  · exact he.symm.le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pix_pos _).le)
  exact (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
    (pix_pos _).le).trans_eq (by rw [add_mul,he,one_mul])

theorem up_cap (k m : ℕ) {x : ℝ} (hx : x≤m) : ceilDyadic k x≤m := by
  have he : ⌈(2:ℝ)^k*x⌉₊≤2^k*m := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity))
  have hh : (⌈(2:ℝ)^k*x⌉₊:ℝ)≤(2:ℝ)^k*m := by exact_mod_cast he
  exact (mul_le_mul_of_nonneg_right hh (pix_pos _).le).trans_eq
    (by rw [mul_comm _ (m:ℝ),mul_assoc,pix_mul,mul_one])

def roundedLoad (k : ℕ) (g t : ℝ) := g*ceilDyadic k (t/g)

theorem load_bounds (k : ℕ) {g t : ℝ} (hg : 0≤g) (ht : 0≤t) (hu : t≤5*g) :
    t≤roundedLoad k g t ∧ roundedLoad k g t≤5*g ∧ roundedLoad k g t≤t+g*pix k := by
  obtain ⟨ha,hb,he⟩ := origin_ratio hg ht hu
  obtain ⟨hl,hh⟩ := up_bounds k ha
  have hc := up_cap k 5 (show t/g≤(5:ℕ) by exact_mod_cast hb)
  norm_num at hc
  unfold roundedLoad
  exact ⟨he.symm.le.trans (mul_le_mul_of_nonneg_left hl hg),
    (mul_le_mul_of_nonneg_left hc hg).trans_eq (mul_comm _ _),
    (mul_le_mul_of_nonneg_left hh hg).trans_eq (by rw [mul_add,he])⟩

theorem slack_radius {x y : ℝ} (hx : 0≤x) (he : x≤y) :
    y-y⁻¹*x^2≤2*(y-x) := by
  rcases (hx.trans he).eq_or_lt with h|h
  · rw [←h,show x=0 by linarith only [hx,he,h]]
    norm_num
  rw [←mul_le_mul_iff_right₀ h,mul_sub,←mul_assoc y y⁻¹,mul_inv_cancel₀ h.ne']
  linarith only [sq_nonneg (x-y)]

end CeilDyadic

section RoundedOracle

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {S : Type} [Fintype S]
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J) (w : S → ℝ) (k : ℕ)

def gateCeiling (j : K) :=
  roundedLoad k (gateWeight D u w j) ‖gateVector D u t w j‖

theorem gateCeiling_bounds (hw : distribution w) (j : K) :
    ‖gateVector D u t w j‖≤gateCeiling D u t w k j ∧
    gateCeiling D u t w k j≤5*gateWeight D u w j ∧
    gateCeiling D u t w k j≤‖gateVector D u t w j‖+gateWeight D u w j*pix k :=
  load_bounds k (share_mass_pos _ hw.1 _) (norm_nonneg _) (gate_capacity D u t w hw j)

variable [Fintype K]

def costAt (l : L) := shareMass D.last (gateCeiling D u t w k) l

def coinAt (l : L) := costAt D u t w k l/nameWeight D u w l

theorem costAt_bounds (hw : distribution w) (l : L) :
    0≤costAt D u t w k l ∧ costAt D u t w k l≤5*nameWeight D u w l :=
  ⟨share_mass_pos _ (fun j => (norm_nonneg _).trans (gateCeiling_bounds D u t w k hw j).1) _,
    share_mass_cap _ (fun j => (gateCeiling_bounds D u t w k hw j).2.1) _⟩

theorem coinAt_bound (hw : distribution w) (l : L) :
    0≤coinAt D u t w k l ∧ coinAt D u t w k l≤5 := by
  obtain ⟨ha,hb⟩ := costAt_bounds D u t w k hw l
  have hh := origin_ratio (name_bounds D u t w hw l).1 ha hb
  exact ⟨hh.1,hh.2.1⟩

def roundYard : Yard J K L :=
  ((fun j => capAvg D (coinAt D u t w k) j •
      ((gateCeiling D u t w k j)⁻¹ • gateVector D u t w j)),coinAt D u t w k)

theorem round_pocket (hw : distribution w) :
    roundYard D u t w k∈pocket J D := by
  have hc := coinAt_bound D u t w k hw
  refine ⟨⟨fun j => ?_,fun l => (hc l).1⟩,fun l => (hc l).2⟩
  have he : 0≤capAvg D (coinAt D u t w k) j := le_fair fun y => (hc _).1
  simp only [roundYard]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_of_le_one_right he (norm_unit_scale (gateCeiling_bounds D u t w k hw j).1).1

variable [Fintype L]

def lowEstimate := 25-∑ l,costAt D u t w k l^2/nameWeight D u w l

theorem rounded_floor (hw : distribution w) :
    lowEstimate D u t w k≤dualValue D u t w := by
  unfold dualValue lowEstimate
  apply sub_le_sub_left
  refine Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_right ?_ (name_bounds D u t w hw l).1
  rw [sq_le_sq₀ (name_bounds D u t w hw l).2.1 (costAt_bounds D u t w k hw l).1]
  unfold nameSignal costAt shareMass
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (gateCeiling_bounds D u t w k hw j).1 (share_nonneg _ _)

end RoundedOracle

section RoundedBill

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {S : Type} [Fintype S]
variable (D : Wiring M K L) (u : S → M) (t : S → Facing J) (w : S → ℝ) (k : ℕ)

variable [Fintype K] [Fintype L]

omit [Fintype L] in
theorem paid_identity (hw : distribution w) (l : L) :
    nameWeight D u w l*coinAt D u t w k l^2=
      costAt D u t w k l*coinAt D u t w k l ∧
    costAt D u t w k l^2/nameWeight D u w l=
      costAt D u t w k l*coinAt D u t w k l := by
  obtain ⟨ha,hb⟩ := costAt_bounds D u t w k hw l
  have he : nameWeight D u w l*coinAt D u t w k l=costAt D u t w k l :=
    (origin_ratio (name_bounds D u t w hw l).1 ha hb).2.2
  constructor
  · rw [sq,←mul_assoc,he]
  rw [sq,mul_div_assoc]
  rfl

def paymentGap (j : K) :=
  capAvg D (coinAt D u t w k) j*gateCeiling D u t w k j-
    ⟪gateVector D u t w j,(roundYard D u t w k).1 j⟫_ℝ

theorem paid_transfer :
    (∑ l,costAt D u t w k l*coinAt D u t w k l)=
    ∑ j,capAvg D (coinAt D u t w k) j*gateCeiling D u t w k j := by
  unfold costAt
  rw [share_transfer]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem paid_bill (hw : distribution w) :
    weightedRisk D u t w (roundYard D u t w k)=
      lowEstimate D u t w k+2*∑ j,paymentGap D u t w k j := by
  have h₁ (l : L) :
      nameWeight D u w l*((roundYard D u t w k).2 l)^2=
        costAt D u t w k l*coinAt D u t w k l :=
    (paid_identity D u t w k hw l).1
  have h₂ (l : L) :
      costAt D u t w k l^2/nameWeight D u w l=costAt D u t w k l*coinAt D u t w k l :=
    (paid_identity D u t w k hw l).2
  rw [weighted_price D u t w hw,lowEstimate]
  simp only [h₁,h₂,paid_transfer,paymentGap,Finset.sum_sub_distrib]
  ring

omit [Fintype L] in
theorem paid_gap (hw : distribution w) (j : K) :
    paymentGap D u t w k j≤10*gateWeight D u w j*pix k := by
  have hc := coinAt_bound D u t w k hw
  have hlo : 0≤capAvg D (coinAt D u t w k) j := le_fair fun _ => (hc _).1
  have hhi : capAvg D (coinAt D u t w k) j≤5 := fair_le fun _ => (hc _).2
  obtain ⟨he,_,he'⟩ := gateCeiling_bounds D u t w k hw j
  have hs := slack_radius (norm_nonneg _) he
  have hp : 0≤gateWeight D u w j := share_mass_pos _ hw.1 _
  have hq := pix_pos k
  rw [paymentGap]
  simp only [roundYard,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left hs hlo,
    mul_le_mul_of_nonneg_left he' hlo,
    mul_le_mul_of_nonneg_right hhi (mul_nonneg hp hq.le)]

theorem rounded_best (hw : distribution w) :
    weightedRisk D u t w (roundYard D u t w k)≤lowEstimate D u t w k+20*pix k := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => paid_gap D u t w k hw j)
  rw [←Finset.sum_mul,←Finset.mul_sum,gateWeight,share_total,hw.2] at he
  rw [paid_bill D u t w k hw]
  linarith only [he]

end RoundedBill

section PriceSystem

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem uniform_ceiling (F : Fog J H) {D : Wiring M K L} {X : Yard J K L}
    (h : X∈pocket J D) (m : M) : fogCone D X F m≤100 := by
  have hv : ‖flatLift (fogMean F)‖≤5 := by
    rw [←sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤5),lift_energy]
    exact (base_range F).2.trans (by norm_num)
  have hh (j : K) : ‖X.1 j‖≤5 := (h.1.1 j).trans (fair_le fun _ => h.2 _)
  have hl (j : K) : capAvg D (fun l => X.2 l^2) j≤25 := by
    refine fair_le fun y => ?_
    exact ((sq_le_sq₀ (h.1.2 _) (by norm_num : (0:ℝ)≤5)).mpr (h.2 _)).trans (by norm_num)
  have hb (j : K) : |⟪flatLift (fogMean F),X.1 j⟫_ℝ|≤25 :=
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hv (hh j) (norm_nonneg _) (by norm_num))).trans (by norm_num)
  rw [fog_cone_formula]
  change baseW F+fair (fun r => capAvg D (fun l => X.2 l^2) (D.pick m r)-
    2*⟪flatLift (fogMean F),X.1 (D.pick m r)⟫_ℝ)≤100
  exact (add_le_add (base_range _).2 (fair_le (c:=75) (fun r => by
    linarith only [hl (D.pick m r),(abs_le.mp (hb (D.pick m r))).1]))).trans (by norm_num)

structure PriceSystem (S X : Type) [Fintype S] [AddCommGroup X] [Module ℝ X] where
  legal : Set X
  cost : S → X → ℝ
  response : ℕ → (S → ℝ) → X
  quote : ℕ → (S → ℝ) → ℝ
  safe : Convex ℝ legal
  convex : ∀ i,ConvexOn ℝ legal (cost i)
  bounds : ∀ x∈legal,∀ i,0≤cost i x ∧ cost i x≤100
  usable : ∀ k w,distribution w → response k w∈legal
  lower : ∀ k w,distribution w → ∀ x∈legal,quote k w≤∑ i,w i*cost i x
  upper : ∀ k w,distribution w →
    (∑ i,w i*cost i (response k w))≤quote k w+20*pix k

variable {S : Type} [Fintype S] [Fintype K] [Fintype L]
variable (D : Wiring M K L) (u : S → M) (F : S → Fog J H)

def fogGuess (k : ℕ) (w : S → ℝ) :=
  roundYard D (fun q : S × H => u q.1) (actualPole F) (disintegrate F w) k

def fogCredit (k : ℕ) (w : S → ℝ) :=
  lowEstimate D (fun q : S × H => u q.1) (actualPole F) (disintegrate F w) k-
    hiddenAllowance F w

theorem fog_credit_le (k : ℕ) {w : S → ℝ} (hw : distribution w) :
    fogCredit D u F k w≤fogValue D u F w :=
  sub_le_sub (rounded_floor _ _ _ _ _ (joint_weights F w hw)) le_rfl

theorem fog_guess_good (k : ℕ) {w : S → ℝ} (hw : distribution w) :
    (∑ i,w i*fogCone D (fogGuess D u F k w) (F i) (u i))≤fogCredit D u F k w+20*pix k := by
  rw [joint_display,fogCredit,fogGuess]
  linarith only [rounded_best D (fun q : S × H => u q.1) (actualPole F)
    (disintegrate F w) k (joint_weights F w hw)]

def fogGame : PriceSystem S (Yard J K L) where
  legal := pocket J D
  cost i X := fogCone D X (F i) (u i)
  response := fogGuess D u F
  quote := fogCredit D u F
  safe := pocket_convex _ _
  convex _ :=  ⟨pocket_convex _ _,fun _ _ _ _ _ _ ha hb he =>
    fog_cone_jensen _ _ _ _ _ ha hb he⟩
  bounds _ h _ := ⟨public_nonnegative h.1 _ _,uniform_ceiling _ h _⟩
  usable _ _ hw := round_pocket _ _ _ _ _ (joint_weights F _ hw)
  lower k _ hw _ hx := (fog_credit_le _ _ _ k hw).trans (fog_value_floor _ _ _ _ hw hx.1)
  upper _ _ hw := fog_guess_good _ _ _ _ hw

end PriceSystem

section HalfGame

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] [Fintype K]
variable (j : M → K) (u : S → M) (F : S → Fog J H)

def halfCredit (k : ℕ) (w : S → ℝ) :=
  (25-hiddenAllowance F w+fogCredit (oneWire j) u F k w)/2

theorem half_credit_le (k : ℕ) {w : S → ℝ} (hw : distribution w) :
    halfCredit j u F k w≤halfValue j u F w :=
  div_le_div_of_nonneg_right
    (add_le_add le_rfl (fog_credit_le (oneWire j) u F _ hw)) (by norm_num)

theorem half_guess_good (k : ℕ) {w : S → ℝ} (hw : distribution w) :
    (∑ i,w i*halfFee (F i) ((fogGuess (oneWire j) u F k w).2 ())
        ((fogGuess (oneWire j) u F k w).1 (j (u i))))≤halfCredit j u F k w+20*pix k := by
  rw [half_average j u F w hw,halfCredit]
  linarith only [fog_guess_good (oneWire j) u F k hw,pix_pos k]

def halfGame : PriceSystem S (Yard J K Unit) where
  legal := pocket J (oneWire j)
  cost i X := halfFee (F i) (X.2 ()) (X.1 (j (u i)))
  response := fogGuess (oneWire j) u F
  quote := halfCredit j u F
  safe := pocket_convex _ _
  convex i := ⟨pocket_convex _ _,fun _ _ _ _ _ _ ha hb he =>
    half_jensen (F i) j (u i) _ _ ha hb he⟩
  bounds X h i := by
    refine ⟨short_nonnegative h.1 _ _,?_⟩
    rw [one_cost _ j X]
    linarith only [(base_range (F i)).2,uniform_ceiling (F i) h (u i)]
  usable _ _ hw := round_pocket _ _ _ _ _ (joint_weights F _ hw)
  lower k w hw _ hx :=
    (half_credit_le j u F k hw).trans (half_floor j u F w hw hx.1)
  upper k _ hw := half_guess_good j u F k hw

end HalfGame

end Feedback

#print axioms Feedback.up_bounds
#print axioms Feedback.up_cap
#print axioms Feedback.load_bounds
#print axioms Feedback.slack_radius
#print axioms Feedback.gateCeiling_bounds
#print axioms Feedback.costAt_bounds
#print axioms Feedback.coinAt_bound
#print axioms Feedback.round_pocket
#print axioms Feedback.rounded_floor
#print axioms Feedback.paid_identity
#print axioms Feedback.paid_transfer
#print axioms Feedback.paid_bill
#print axioms Feedback.paid_gap
#print axioms Feedback.rounded_best
#print axioms Feedback.uniform_ceiling
#print axioms Feedback.fog_credit_le
#print axioms Feedback.fog_guess_good
#print axioms Feedback.half_credit_le
#print axioms Feedback.half_guess_good
