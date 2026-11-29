import BinCertificates
import Mathlib.Tactic

namespace SensorBins
/-- Approximation changes a PAIR of means by action error times s difference;
the absolute anchor location cancels. -/
theorem action_net_pair {v v' s s' a b σ h V : ℝ}
    (hσ : 0≤σ) (hV : 0<V) (hh : 0≤h)
    (hab : |a-b|≤1/V) (hs : |s'-s|≤h) (hscale : h/V≤σ)
    (hmean : |(v'-b*s')-(v-b*s)|≤σ) :
    |(v'-a*s')-(v-a*s)|≤2*σ := by
  have hp := mul_le_mul hab hs (abs_nonneg _) (by positivity : 0≤1/V)
  have hid : (v'-a*s')-(v-a*s)=
      ((v'-b*s')-(v-b*s))+(b-a)*(s'-s) := by ring
  rw [hid]
  calc
    _ ≤ |(v'-b*s')-(v-b*s)|+|(b-a)*(s'-s)| := abs_add_le _ _
    _ ≤ 2*σ := by
      rw [abs_mul,abs_sub_comm b a]
      have hp' : |a-b| * |s'-s| ≤ h/V := by
        simpa [div_eq_mul_inv,mul_comm] using hp
      linarith

/-- Local s/z/W boxes have at most 4V sensor bins when V>=max(1,h/sigma). -/
theorem sensor_bin_count {V x K : ℝ} (hV : 1≤V) (hx : x≤V)
    (hK : K≤2+(3*x+1)/2) : K≤4*V := by linarith

/-- The near-pair concentration threshold loses at most one quarter of mass. -/
theorem far_pair_mass {P E K V : ℝ} (hP : 0≤P) (hV : 0<V)
    (hK : K≤4*V) (hE : P-K*(P/(16*V))≤E) : 3*P/4≤E := by
  have hk := mul_le_mul_of_nonneg_right hK (show 0≤P/(16*V) by positivity)
  have hid : (4*V)*(P/(16*V))=P/4 := by field_simp; ring
  rw [hid] at hk
  linarith

/-- Two times in a target window are close if the target's u-difference is large. -/
theorem bad_time_diameter {z u t t' d ρ : ℝ}
    (hρ : 0<ρ) (hd : 0≤d) (hu : ρ/2≤|u|)
    (ht : |z-t*u|≤2*d) (ht' : |z-t'*u|≤2*d) :
    |t'-t|≤8*d/ρ := by
  have hh := abs_sub_le (z-t*u) 0 (z-t'*u)
  have hid : (z-t*u)-(z-t'*u)=(t'-t)*u := by ring
  rw [sub_zero,zero_sub,abs_neg,hid,abs_mul] at hh
  have hp := mul_le_mul_of_nonneg_left hu (abs_nonneg (t'-t))
  apply (le_div_iff₀ hρ).mpr
  nlinarith

/-- Small u-difference and far z-difference cannot enter the target window. -/
theorem no_bad_time {z u t d ρ : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) (hd : 4*d<ρ)
    (hz : ρ≤|z|) (hu : |u|≤ρ/2) : 2*d < |z-t*u| := by
  have h1 := abs_add_le (z-t*u) (t*u)
  have hid : z-t*u+t*u=z := by ring
  rw [hid,abs_mul,abs_of_nonneg ht.1] at h1
  have hm := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u)
  nlinarith

/-- All action nets are controlled on the same set of queries, via a union bound. -/
theorem action_union_budget {A V d ρ : ℝ}
    (hV : 0<V) (hρ : 0<ρ) (hA : 0≤A) (hAV : A≤2*V)
    (hd : d=ρ/(128*V)) : A*(32*d/ρ)≤1/2 := by
  subst d
  have hid : A*(32*(ρ/(128*V))/ρ)=A/(4*V) := by field_simp; ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0<4*V)).mpr
  nlinarith

/-- On the common good query set every action retains at least P/2 good mass. -/
theorem all_actions_good {P E B : ℝ}
    (hE : 3*P/4≤E) (hB : B≤P/4) : P/2≤E-B := by linarith

/-- Conservative integrated-risk constant, retaining both pair marginals
and the half-measure query set. -/
theorem average_query_constant {I P κ ρ V : ℝ} (hV : 0<V)
    (hI : (κ*(ρ/(128*V))^2/4)*(P/2)/2≤I) :
    κ*P*ρ^2/(262144*V^2)≤I := by
  have hid : (κ*(ρ/(128*V))^2/4)*(P/2)/2 =
      κ*P*ρ^2/(262144*V^2) := by ring
  rwa [hid] at hI

/-- Structural mass consequence, not an all-source message-count theorem. -/
theorem average_mass_budget {P κ ρ V r I : ℝ}
    (hκ : 0<κ) (hρ : 0<ρ) (hV : 0<V)
    (hlo : κ*P*ρ^2/(262144*V^2)≤I) (hhi : I≤r^2) :
    P≤262144*V^2*r^2/(κ*ρ^2) := by
  apply (le_div_iff₀ (by positivity : 0<κ*ρ^2)).mpr
  have hh := (div_le_iff₀ (by positivity : 0<262144*V^2)).mp (hlo.trans hhi)
  nlinarith
end SensorBins

#print axioms SensorBins.action_net_pair
#print axioms SensorBins.sensor_bin_count
#print axioms SensorBins.far_pair_mass
#print axioms SensorBins.bad_time_diameter
#print axioms SensorBins.no_bad_time
#print axioms SensorBins.action_union_budget
#print axioms SensorBins.all_actions_good
#print axioms SensorBins.average_query_constant
#print axioms SensorBins.average_mass_budget
