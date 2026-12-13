import Atom

noncomputable section
namespace Buy

/-- The order is erasure, valid agreement, valid disagreement. -/
def mass (q e p j : ℝ) : Fin 3 → ℝ :=
  ![1-e, e*(1-p-q+2*j), e*(p+q-2*j)]
def bad (q e j : ℝ) : Fin 3 → ℝ :=
  ![(1-e)*q, e*j, e*(q-j)]
def trial (r q e p j : ℝ) : ℝ :=
  ∑ i, gain r (mass q e p j i) (bad q e j i)
def forced (q e p j : ℝ) : ℝ :=
  ∑ i, max 0 (2*bad q e j i - mass q e p j i)
def selective (r q e p j : ℝ) := e*((1-r)*q-r*p-(1-2*r)*j)

structure Clean (r q e p j : ℝ) : Prop where
  rn : 0 ≤ j
  old : j ≤ p
  live : p ≤ q
  saving : q ≤ r
  abstain : r ≤ 1/2
  ep : 0 ≤ e
  eu : e ≤ 1

theorem agree_low {r q e p j : ℝ} (z : Clean r q e p j) :
    0 ≤ e*(1-p-q+2*j) ∧ e*j ≤ r*(e*(1-p-q+2*j)) := by
  obtain ⟨n,o,a,b,c,d,_⟩ := z
  have t : 0 ≤ 1-p-q+2*j := by linarith
  have h : j ≤ q*(1-p-q+2*j) := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*q by linarith) (show 0 ≤ q-j by linarith),
      mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ q-p by linarith)]
  refine ⟨mul_nonneg d t,?_⟩
  rw [mul_left_comm r e]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right b t)) d

theorem trial_formula {r q e p j : ℝ} (z : Clean r q e p j) :
    trial r q e p j = max (selective r q e p j) (e*(q-p)) := by
  have t := agree_low z
  have he := sub_nonneg.mpr z.eu
  have h := mul_le_mul_of_nonneg_left z.saving he
  have b : (1-e)*q ≤ r*(1-e) := by linarith
  have d : 0 ≤ e*(q-p) := mul_nonneg z.ep (sub_nonneg.mpr z.live)
  simp [trial,Fin.sum_univ_three,mass,bad,gain_low z.abstain he b,
    gain_low z.abstain t.1 t.2]
  unfold gain
  rw [show e*(q-j)-r*(e*(p+q-2*j)) = selective r q e p j by unfold selective; ring,
      show 2*(e*(q-j))-e*(p+q-2*j) = e*(q-p) by ring,
      max_eq_right (d.trans (le_max_right _ _))]

theorem binary_only {r q e p j : ℝ} (z : Clean r q e p j) :
    forced q e p j = e*(q-p) := by
  have t := agree_low z
  have hq := z.saving.trans z.abstain
  have m := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr z.eu)
  have a := mul_le_mul_of_nonneg_right z.abstain t.1
  have d : 0 ≤ e*(q-p) := mul_nonneg z.ep (sub_nonneg.mpr z.live)
  simp [forced,Fin.sum_univ_three,mass,bad]
  rw [max_eq_left (by linarith : 2*((1-e)*q)-(1-e) ≤ 0),
    max_eq_left (by linarith [t.2] : 2*(e*j)-e*(1-p-q+2*j) ≤ 0),
    show 2*(e*(q-j))-e*(p+q-2*j) = e*(q-p) by ring,max_eq_right d]
  ring

theorem overlap_order {r q e p j k : ℝ} (a : Clean r q e p j)
    (b : Clean r q e p k) (h : j ≤ k) : trial r q e p k ≤ trial r q e p j := by
  rw [trial_formula a,trial_formula b]
  apply max_le_max _ le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left h (by linarith [a.abstain]))) a.ep

theorem forced_order {q e f p s : ℝ} (fe : f ≤ e) (ef : 0 ≤ f)
    (ps : p ≤ s) (sq : s ≤ q) : f*(q-s) ≤ e*(q-p) :=
  mul_le_mul fe (sub_le_sub le_rfl ps) (sub_nonneg.mpr sq) (ef.trans fe)

/-- All scales of a paid binary decision, with declining the read worth zero.
    The comparison is of gross gains a,b and attempt prices u,v. -/
theorem price_test {a b u v : ℝ} (hp : 0 < b) (hq : 0 ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ s : ℝ, 0 ≤ s → max 0 (s*b-v) ≤ max 0 (s*a-u)) ↔ b ≤ a ∧ u*b ≤ v*a := by
  constructor
  · intro h
    constructor
    · by_contra! bad
      have h1 := h ((v+1)/(b-a)) (by positivity)
      have h2 := div_mul_cancel₀ (v+1) (show b-a ≠ 0 by linarith)
      have h3 := mul_nonneg (show 0 ≤ (v+1)/(b-a) by positivity) hq
      rcases le_total 0 ((v+1)/(b-a)*a-u) with z|z
      · rw [max_eq_right z] at h1
        linarith [le_max_right (0:ℝ) ((v+1)/(b-a)*b-v)]
      · rw [max_eq_left z] at h1
        linarith [le_max_right (0:ℝ) ((v+1)/(b-a)*b-v)]
    · rcases eq_or_lt_of_le hq with ha|ha
      · have h1 := h ((v+1)/b) (by positivity)
        rw [← ha,mul_zero,max_eq_left (by linarith : 0-u ≤ 0),
          div_mul_cancel₀ _ hp.ne'] at h1
        linarith [le_max_right (0:ℝ) (v+1-v)]
      · have h1 := h (u/a) (by positivity)
        rw [div_mul_cancel₀ _ ha.ne',sub_self,max_self] at h1
        have h2 : u/a*b ≤ v := by linarith [le_max_right (0:ℝ) (u/a*b-v)]
        rw [div_mul_eq_mul_div] at h2
        exact (div_le_iff₀ ha).mp h2
  · rintro ⟨ab,uv⟩ s _
    rcases le_total (s*b) v with z|z
    · rw [max_eq_left (by linarith : s*b-v ≤ 0)]
      exact le_max_left _ _
    have diff := mul_le_mul_of_nonneg_right (sub_nonneg.mpr ab) (sub_nonneg.mpr z)
    have h : s*b-v ≤ s*a-u := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith
    exact max_le_max le_rfl h

end Buy
end
#print axioms Buy.agree_low
#print axioms Buy.trial_formula
#print axioms Buy.binary_only
#print axioms Buy.overlap_order
#print axioms Buy.forced_order
#print axioms Buy.price_test
