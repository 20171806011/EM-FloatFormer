import Repair

/-! New target-fiber kernels for ALL measurable appended labels.
The probability/measure assembly is explicit in the accompanying proof. -/
namespace RepairCost
open A2Curvature MeasureTheory
open scoped ENNReal NNReal

/-- Same signed floor residues imply a nearby integer period difference. -/
theorem residue_gap (x y Δ H : ℝ) (K : ℤ) (hΔ : 0 < Δ)
    (hH : H=Δ*(K:ℝ))
    (he : (⌊y/Δ⌋:ℤ)%K=(⌊x/Δ⌋:ℤ)%K) :
    ∃ n : ℤ, |(y-x)-H*n| ≤ Δ := by
  let n : ℤ := ⌊y/Δ⌋/K-⌊x/Δ⌋/K
  have hi : (⌊y/Δ⌋:ℤ)-⌊x/Δ⌋=K*n := by
    dsimp [n]
    linarith [Int.emod_add_mul_ediv (⌊y/Δ⌋:ℤ) K,
      Int.emod_add_mul_ediv (⌊x/Δ⌋:ℤ) K]
  have hir : (⌊y/Δ⌋:ℝ)-(⌊x/Δ⌋:ℝ)=(K:ℝ)*(n:ℝ) := by exact_mod_cast hi
  have hxlo := (le_div_iff₀ hΔ).mp (Int.floor_le (x/Δ))
  have hylo := (le_div_iff₀ hΔ).mp (Int.floor_le (y/Δ))
  have hxhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (x/Δ))
  have hyhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (y/Δ))
  refine ⟨n,?_⟩
  have hm := congrArg (fun t : ℝ => Δ*t) hir
  rw [hH]
  rw [abs_le]
  constructor <;> nlinarith

/-- A fixed fourth-target line cannot cross distinct feasible aliases. -/
theorem fixed_target_alias (p m : ℤ) (d H h Δ ea eb : ℝ)
    (hH : 0 < H) (hΔ : 0 ≤ Δ) (hsmall : Δ < H)
    (hstep : 4*Δ ≤ h) (hsep : 8*h*Δ < H^2)
    (hd0 : 0 ≤ d) (hdh : d ≤ 3*h)
    (hea : |ea| ≤ Δ) (heb : |eb| ≤ Δ)
    (ha : (Real.sqrt 2-1)*d=2*H*p+2*ea)
    (hb : (Real.sqrt 2-2)*d=2*H*m+2*eb) : d ≤ 4*Δ := by
  let u : ℝ := Real.sqrt 2-1
  have hu0 : 0 < u := QueryArithmetic.explicit_irrational_query.2.1
  have hu1 : u < 1 := QueryArithmetic.explicit_irrational_query.2.2
  have hea' := abs_le.mp hea
  have heb' := abs_le.mp heb
  have hp : 0 ≤ p := by
    by_contra hh
    have hpz : p ≤ -1 := by omega
    have hpr : (p:ℝ) ≤ -1 := by exact_mod_cast hpz
    have hz : 0 ≤ u*d := mul_nonneg hu0.le hd0
    dsimp [u] at hz
    nlinarith
  have hm : m ≤ 0 := by
    by_contra hh
    have hmz : 1 ≤ m := by omega
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hmz
    have hz : (u-1)*d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd0
    dsimp [u] at hz
    nlinarith
  let q : ℤ := p-m
  have hq0 : 0 ≤ q := by dsimp [q]; omega
  have hpq : p ≤ q := by dsimp [q]; omega
  have hid : d=2*H*(q:ℝ)+2*(ea-eb) := by
    dsimp [q]
    push_cast
    nlinarith
  by_cases hq : 0 < q
  · have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have hqn : H*(q:ℝ) ≤ 2*h := by nlinarith
    have hlin : H*((p:ℝ)-u*q) = -((1-u)*ea+u*eb) := by
      have he := congrArg (fun t : ℝ => u*t) hid
      dsimp [u] at *
      nlinarith
    have hw : |(1-u)*ea+u*eb| ≤ Δ := by
      have h₁ := mul_le_mul_of_nonneg_left hea (show 0 ≤ 1-u by linarith)
      have h₂ := mul_le_mul_of_nonneg_left heb hu0.le
      calc
        _ ≤ |(1-u)*ea|+|u*eb| := abs_add_le _ _
        _ = (1-u)*|ea|+u*|eb| := by
          rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-u by linarith),abs_mul,abs_of_pos hu0]
        _ ≤ Δ := by nlinarith
    have hprod : H*|(p:ℝ)-u*q| ≤ Δ := by
      rw [← abs_of_pos hH,← abs_mul,hlin,abs_neg]
      exact hw
    have hquad := AliasPair.quadratic_gap p q hq hp hpq
    change 1/(4*(q:ℝ)) ≤ |(p:ℝ)-u*q| at hquad
    have hquad' := (div_le_iff₀ (by positivity : (0:ℝ)<4*(q:ℝ))).mp hquad
    have h₁ := mul_le_mul_of_nonneg_left hquad' hH.le
    have h₂ := mul_le_mul_of_nonneg_left hprod (by positivity : (0:ℝ)≤4*(q:ℝ))
    have hHq : H ≤ 4*(q:ℝ)*Δ := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_left hHq hH.le
    have h₄ := mul_le_mul_of_nonneg_right hqn (show 0 ≤ 4*Δ by positivity)
    nlinarith
  · have hz : q=0 := by omega
    have hzr : (q:ℝ)=0 := by exact_mod_cast hz
    rw [hzr] at hid
    nlinarith

/-- This is the actual continuous target and actual signed cache residues. -/
theorem ordered_target_fiber {s s' z z' h Δ H : ℝ} {K : ℤ}
    (hs : s ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hs' : s' ∈ Set.Icc (0:ℝ) (Real.log 2)) (hss : s ≤ s')
    (hanchor : s'-s ≤ h) (hΔ : 0 < Δ) (hH : 0 < H)
    (hperiod : H=Δ*(K:ℝ)) (hsmall : Δ < H)
    (hstep : 4*Δ ≤ h) (hsep : 8*h*Δ < H^2)
    (htarget : target 1 (Real.sqrt 2-1) s' z'=target 1 (Real.sqrt 2-1) s z)
    (hA : (⌊(z'/2)/Δ⌋:ℤ)%K=(⌊(z/2)/Δ⌋:ℤ)%K)
    (hB : (⌊((z'-F 1 s')/2)/Δ⌋:ℤ)%K=(⌊((z-F 1 s)/2)/Δ⌋:ℤ)%K) :
    s'-s ≤ 4*Δ := by
  obtain ⟨p,hp⟩ := residue_gap (z/2) (z'/2) Δ H K hΔ hperiod hA
  obtain ⟨m,hm⟩ := residue_gap ((z-F 1 s)/2) ((z'-F 1 s')/2) Δ H K hΔ hperiod hB
  let d := F 1 s'-F 1 s
  let ea := (z'/2-z/2)-H*p
  let eb := ((z'-F 1 s')/2-(z-F 1 s)/2)-H*m
  have hd0 : 0 ≤ d := by
    dsimp [d,F]
    nlinarith [Real.exp_le_exp.mpr hss]
  have hdh : d ≤ 3*h := by
    have hh := CacheRepair.F_lipschitz hs' hs
    rw [abs_of_nonneg hd0,abs_of_nonneg (sub_nonneg.mpr hss)] at hh
    linarith
  have ha : (Real.sqrt 2-1)*d=2*H*p+2*ea := by
    dsimp [d,ea]
    unfold target at htarget
    nlinarith
  have hb : (Real.sqrt 2-2)*d=2*H*m+2*eb := by
    dsimp [d,eb]
    unfold target at htarget
    nlinarith
  have hd := fixed_target_alias p m d H h Δ ea eb hH hΔ.le hsmall hstep hsep hd0 hdh hp hm ha hb
  have hexp : s'-s ≤ d := by
    dsimp [d,F]
    nlinarith [Real.exp_le_exp.mpr hss]
  linarith

/-- A sigma-wide W quantizer permits at most sigma/2 of nuisance v. -/
theorem W_slice {z c v v' σ : ℝ} (hc : 2 ≤ c) (hσ : 0 ≤ σ)
    (hW : |(z-c*v')-(z-c*v)| ≤ σ) : |v'-v| ≤ σ/2 := by
  have hid : (z-c*v')-(z-c*v) = -c*(v'-v) := by ring
  rw [hid,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ c)] at hW
  nlinarith [abs_nonneg (v'-v)]

/-- Same actual W-bin index, including any common offset, implies the slice cap. -/
theorem quantized_W_slice (z offset c v v' σ : ℝ) (hc : 2 ≤ c) (hσ : 0 < σ)
    (hbin : (⌊(z-c*v'+offset)/σ⌋:ℤ)=⌊(z-c*v+offset)/σ⌋) :
    |v'-v| ≤ σ/2 := by
  obtain ⟨n,hn⟩ := residue_gap (z-c*v+offset) (z-c*v'+offset) σ 0 0 hσ
    (by simp) (by simpa using hbin)
  simp only [zero_mul,sub_zero] at hn
  have hid : (z-c*v'+offset)-(z-c*v+offset)=(z-c*v')-(z-c*v) := by ring
  rw [hid] at hn
  exact W_slice hc hσ.le hn

/-- Actual Lebesgue target-band integral, assuming the proved fiber cap. -/
theorem target_band_integral (f : ℝ → ℝ≥0∞) (g r σ : ℝ)
    (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hf : ∀ t, f t ≤ ENNReal.ofReal (r*σ)) :
    (∫⁻ t in Set.Icc (g-4*r) (g+4*r), f t) ≤ ENNReal.ofReal (8*r^2*σ) := by
  calc
    _ ≤ ∫⁻ _ in Set.Icc (g-4*r) (g+4*r), ENNReal.ofReal (r*σ) :=
      lintegral_mono (fun t => hf t)
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r*σ)]
      congr 1
      ring

theorem fiber_cap_algebra {Δ σ r : ℝ} (hσ : 0 ≤ σ) (hΔ : Δ ≤ r/8) :
    4*(4*Δ)*(σ/2) ≤ r*σ := by nlinarith

theorem observation_budget {mass r σ J : ℝ} (hσ : 0 < σ)
    (hJ : J ≤ 10) (hm : mass ≤ (1/σ)*J*(8*r^2*σ)) : mass ≤ 80*r^2 := by
  have hid : (1/σ)*J*(8*r^2*σ)=8*J*r^2 := by field_simp
  rw [hid] at hm
  nlinarith [sq_nonneg r]

theorem good_event_budget {p q : ℝ} (hp : p ≤ 1/16) (hq : q ≤ 1/16) :
    (7/8:ℝ) ≤ 1-p-q := by linarith

theorem message_count {success N B r : ℝ} (hgood : (7/8:ℝ) ≤ success)
    (hcover : success ≤ N*B*(80*r^2)) : (7:ℝ)/640 ≤ N*B*r^2 := by nlinarith

/-- Uniform finite-alphabet bound, with no structure imposed on the labels. -/
theorem finite_sum_cap {ι : Type*} [Fintype ι] (mass : ι → ℝ) (r : ℝ)
    (h : ∀ i, mass i ≤ 80*r^2) :
    (∑ i, mass i) ≤ (Fintype.card ι:ℝ)*(80*r^2) := by
  calc
    _ ≤ ∑ _i : ι, (80*r^2) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem repair_count_algebra (lr lσ lH C : ℝ) :
    -2*lr-(-(3/2:ℝ)*lσ+2*lH-2*lr+C) = (3/2:ℝ)*lσ-2*lH-C := by ring

theorem critical_coefficient (lr loglog C : ℝ) :
    (3/2:ℝ)*(lr/2)-2*(lr/2+loglog/2)-C =
      (1/8:ℝ)*(-2*lr)-loglog-C := by ring
end RepairCost

#print axioms RepairCost.residue_gap
#print axioms RepairCost.fixed_target_alias
#print axioms RepairCost.ordered_target_fiber
#print axioms RepairCost.W_slice
#print axioms RepairCost.target_band_integral
#print axioms RepairCost.fiber_cap_algebra
#print axioms RepairCost.observation_budget
#print axioms RepairCost.good_event_budget
#print axioms RepairCost.message_count
#print axioms RepairCost.finite_sum_cap
#print axioms RepairCost.repair_count_algebra
#print axioms RepairCost.critical_coefficient

#print axioms RepairCost.quantized_W_slice
