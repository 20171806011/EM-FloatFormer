import Capacity
import Audit
noncomputable section
namespace Transcript
variable {Ω U : Type} [Fintype U] {n m : ℕ} (w : Ω → ℝ) (s : Finset Ω)
  (μ : U → ℝ) (P : U → Plan Ω n)

def avg (μ : U → ℝ) (v : U → ℝ) := ∑ i, μ i * v i

theorem avg_mono (p : ∀ i, 0 ≤ μ i) {f g : U → ℝ} (e : ∀ i, f i ≤ g i) :
    avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (p i)

theorem avg_const (p : ∑ i, μ i = 1) (x : ℝ) : avg μ (fun _ => x)=x := by
  rw [avg,← Finset.sum_mul,p,one_mul]

theorem avg_add (f g : U → ℝ) :
    avg μ (fun i => f i+g i)=avg μ f+avg μ g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (f g : U → ℝ) :
    avg μ (fun i => f i-g i)=avg μ f-avg μ g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : U → ℝ) : avg μ (fun i => c*f i)=c*avg μ f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_four (f : U → World → ℝ) :
    avg μ (fun i => four (f i))=four (fun h => avg μ (fun i => f i h)) := by
  simp only [four,avg_add]

def safeAudit (d : ℕ → Door) (D : ℝ) : Prop :=
  ∀ h, avg μ (fun i => risk w (adverse h) d s (P i)) ≤ 2*D*mass w s

def safeTotal (D : ℝ) : Prop :=
  ∀ h (A : U → Ask n), -2*D*mass w s ≤ avg μ (fun i => edge w h s (P i) (A i))

theorem launch_bound (p : ∀ i, 0 ≤ μ i) (d : ℕ → Door) {D : ℝ}
    (safe : safeAudit w s μ P d D) :
    avg μ (fun i => risk w wide d s (P i)) ≤ 4*D*mass w s := by
  have t := avg_mono μ p (fun i => risk_low w s d (P i))
  rw [avg_mul,avg_four] at t
  have e := four_mono safe
  unfold four at e t
  linarith only [t,e]

theorem launch_reverse (p : ∀ i, 0 ≤ μ i) (d : ℕ → Door) {D : ℝ}
    (b : avg μ (fun i => risk w wide d s (P i)) ≤ 2*D*mass w s) :
    safeAudit w s μ P d D :=
  fun h => (avg_mono μ p fun i => risk_high w s d (P i) h).trans b

theorem launch_cap (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    (c : s.card ≤ m+1) :
    best n m * mass w s ≤ avg μ (fun i => charge w s (P i)) := by
  have e := avg_mono μ p (fun i => cap_floor w s nw (P i) m c)
  rwa [avg_const μ one] at e

theorem launch_audit (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    (c : s.card ≤ m+1) (pos : 0 < mass w s) {D : ℝ}
    (safe : safeAudit w s μ P flexible D) : best n m ≤ 4*D := by
  apply le_of_mul_le_mul_right _ pos
  exact (launch_cap w s μ P nw p one c).trans
    ((avg_mono μ p fun i => risk_charge w s (P i)).trans (launch_bound w s μ P p _ safe))

theorem avg_edge_hi {D : ℝ} (safe : safeTotal w s μ P D)
    (h : World) (A : U → Ask n) :
    avg μ (fun i => edge w h s (P i) (A i)) ≤ 2*D*mass w s := by
  have g := safe (fun q => !(h q)) A
  simp only [antipode,avg,mul_neg,Finset.sum_neg_distrib] at g
  unfold avg
  linarith only [g]

theorem avg_probe (A : U → Ask n) :
    avg μ (fun i => probe w s (P i) (A i)) =
    (avg μ (fun i => edge w (fun _ => true) s (P i) (A i))+
      avg μ (fun i => edge w (fun q => !q) s (P i) (A i)))/2 := by
  simp only [probe,avg,div_eq_mul_inv,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem launch_total (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    (c : s.card ≤ m+1) (pos : 0 < mass w s) {D : ℝ}
    (safe : safeTotal w s μ P D) : best n m ≤ 4*D := by
  choose A B g using fun i => stop_gap w s (P i)
  have t := launch_cap w s μ P nw p one c
  simp_rw [← g] at t
  rw [avg_sub,avg_probe,avg_probe] at t
  apply le_of_mul_le_mul_right _ pos
  linarith only [t,avg_edge_hi w s μ P safe (fun _ => true) A,
    avg_edge_hi w s μ P safe (fun q => !q) A,safe (fun _ => true) B,safe (fun q => !q) B]

end Transcript
end

#print axioms Transcript.avg_mono
#print axioms Transcript.avg_const
#print axioms Transcript.avg_add
#print axioms Transcript.avg_sub
#print axioms Transcript.avg_mul
#print axioms Transcript.avg_four
#print axioms Transcript.launch_bound
#print axioms Transcript.launch_reverse
#print axioms Transcript.launch_cap
#print axioms Transcript.launch_audit
#print axioms Transcript.avg_edge_hi
#print axioms Transcript.avg_probe
#print axioms Transcript.launch_total
