import Calibration

namespace ThreeInterfaces
noncomputable section

def slice (R s u : ℝ) (θ : V) : Prop :=
  n2 θ ≤ R^2 ∧ s≤θ.1 ∧ θ.1≤u

def meanGain (θ p : V) : ℝ := 2*dot θ p-n2 p

def groupResidual (θ : V) (h : Bool) : ℝ := θ.1+sign h*θ.2

def groupGain (θ p : V) (h : Bool) : ℝ :=
  (groupResidual θ h)^2-(groupResidual θ h-groupResidual p h)^2

def aperture (R s : ℝ) : ℝ := Real.sqrt (R^2-s^2)

theorem axis_feedback_slice (R η m : ℝ) (θ : V) :
    n2 θ≤R^2 ∧ report unitX θ η m ↔ slice R (m-η) (m+η) θ := by
  unfold report slice dot unitX
  dsimp
  rw [one_mul,zero_mul,add_zero,abs_le]
  constructor
  · rintro ⟨hn,ha,hb⟩
    exact ⟨hn,by linarith,by linarith⟩
  · rintro ⟨hn,ha,hb⟩
    exact ⟨hn,by linarith,by linarith⟩

theorem exact_signed_axis_mean_write (R s u : ℝ) (hs : 0≤s) (hR : s≤R) (hu : s≤u) :
    (∀ θ, slice R s u θ → s^2≤meanGain θ (s,0)) ∧
    (∀ p : V, ∃ θ, slice R s u θ ∧ meanGain θ p≤s^2) := by
  constructor
  · intro θ h
    have H := mul_nonneg hs (sub_nonneg.mpr h.2.1)
    unfold meanGain dot n2
    dsimp
    nlinarith
  · intro p
    have hr : s^2≤R^2 := sq_le_sq' (by linarith) hR
    refine ⟨(s,0),⟨by simpa [n2] using hr,le_rfl,hu⟩,?_⟩
    unfold meanGain dot n2
    dsimp
    nlinarith [sq_nonneg (p.1-s),sq_nonneg p.2]

theorem signed_axis_perpendicular_still_forks (R s u : ℝ) (hs : 0≤s) (hR : s<R)
    (hu : s≤u) :
    ∃ θ θ', slice R s u θ ∧ slice R s u θ' ∧ θ.1=θ'.1 ∧ θ'.2<0 ∧ 0<θ.2 := by
  have hd' : 0<R^2-s^2 := by
    have J := mul_pos (sub_pos.mpr hR) (show 0<R+s from by linarith)
    nlinarith
  let d := aperture R s
  have hd : 0<d := Real.sqrt_pos.2 hd'
  have dsq : d^2=R^2-s^2 := Real.sq_sqrt hd'.le
  refine ⟨(s,d),(s,-d),⟨?_ ,le_rfl,hu⟩,⟨?_ ,le_rfl,hu⟩,rfl,by dsimp; linarith,hd⟩ <;>
    simp [n2,dsq]

theorem if_axis_bound_small_no_nonzero_pointwise_write (R s u : ℝ)
    (hu : s≤u) (hsmall : 2*s^2≤R^2) (p : V)
    (hSafe : ∀ θ, slice R s u θ → ∀ h : Bool, 0≤groupGain θ p h) :
    p=(0,0) := by
  have W₁ : slice R s u (s,-s) := ⟨by simp [n2]; linarith,le_rfl,hu⟩
  have W₂ : slice R s u (s,s) := ⟨by simp [n2]; linarith,le_rfl,hu⟩
  have g₁ := hSafe (s,-s) W₁ true
  have g₂ := hSafe (s,s) W₂ false
  simp [groupGain,groupResidual,sign] at g₁ g₂
  have t₁ : p.1+p.2=0 := by linarith
  have t₂ : p.1-p.2=0 := by linarith
  apply Prod.ext
  · dsimp
    linarith
  · dsimp
    linarith

theorem aperture_bound_of_slice (R s u : ℝ) (θ : V)
    (hs : 0≤s) (hR : s≤R) (h : slice R s u θ) :
    |θ.2|≤aperture R s := by
  have s₁ : s^2≤θ.1^2 := sq_le_sq' (by linarith [h.2.1]) h.2.1
  have s₂ : s^2≤R^2 := sq_le_sq' (by linarith) hR
  have dsq : (aperture R s)^2=R^2-s^2 := Real.sq_sqrt (sub_nonneg.mpr s₂)
  have hn := h.1
  unfold n2 at hn
  exact abs_le_of_sq_le_sq (by rw [dsq]; linarith) (Real.sqrt_nonneg _)

theorem axis_max_pointwise_release_gain (R s u : ℝ) (hs : 0≤s) (hR : s≤R) (hu : s≤u)
    (hbig : R^2<2*s^2) :
    let g := s-aperture R s
    0<g ∧ (∀ θ, slice R s u θ → ∀ h : Bool, g^2≤groupGain θ (g,0) h) ∧
      (∀ p : V, ∃ θ k, slice R s u θ ∧ groupGain θ p k≤g^2) := by
  dsimp only
  let d := aperture R s
  let g := s-d
  have s₂ : s^2≤R^2 := sq_le_sq' (by linarith) hR
  have dsq : d^2=R^2-s^2 := Real.sq_sqrt (sub_nonneg.mpr s₂)
  have hd : 0≤d := Real.sqrt_nonneg _
  have gd : 0<g := by
    have dd : d^2<s^2 := by linarith
    dsimp [g]
    exact sub_pos.mpr ((sq_lt_sq₀ hd hs).1 dd)
  refine ⟨gd,?_ ,?_⟩
  · intro θ h k
    have hb : |θ.2|≤d := aperture_bound_of_slice R s u θ hs hR h
    have hl : g≤groupResidual θ k := by
      obtain ⟨h1,h2⟩ := abs_le.mp hb
      cases k <;> simp [groupResidual,sign] <;> dsimp [g] <;> linarith [h.2.1]
    have H := mul_nonneg gd.le (sub_nonneg.mpr hl)
    have r0 : groupResidual (g,0) k=g := by simp [groupResidual]
    rw [show s-aperture R s=g from rfl]
    unfold groupGain
    rw [r0]
    nlinarith
  · intro p
    have h : groupResidual (s,-d) true=g := by simp [groupResidual,sign,g,sub_eq_add_neg]
    refine ⟨(s,-d),true,⟨?_ ,le_rfl,hu⟩,?_⟩
    · simp [n2,dsq]
    · rw [show s-aperture R s=g from rfl]
      unfold groupGain
      rw [h]
      nlinarith

theorem axis_interval_includes_zero_no_mean_improvement (R s u : ℝ)
    (hs : s≤0) (hu : 0≤u) (p : V) :
    ∃ θ, slice R s u θ ∧ meanGain θ p≤0 := by
  refine ⟨(0,0),⟨by simpa [n2] using sq_nonneg R,hs,hu⟩,?_⟩
  unfold meanGain dot n2
  dsimp
  nlinarith [sq_nonneg p.1,sq_nonneg p.2]

#print axioms axis_feedback_slice
#print axioms exact_signed_axis_mean_write
#print axioms signed_axis_perpendicular_still_forks
#print axioms if_axis_bound_small_no_nonzero_pointwise_write
#print axioms aperture_bound_of_slice
#print axioms axis_max_pointwise_release_gain
#print axioms axis_interval_includes_zero_no_mean_improvement
end
end ThreeInterfaces
