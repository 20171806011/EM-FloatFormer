import Window
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] [DecidableEq M]
abbrev Kernel (M : Type) [Fintype M] := M → Dist M
variable {K : Kernel M} {A : Finset M} {h : M → ℝ} {f : Pay} {U : ℕ}

structure Barrier (K : Kernel M) (A : Finset M) (h : M → ℝ) : Prop where
  nn : ∀ i, 0 ≤ h i
  above : ∀ i ∈ A, avg (K i) h ≤ h i

def first (K : Kernel M) (A : Finset M) (h : M → ℝ) : ℕ → M → ℝ
  | 0, i => if i ∈ A then 0 else h i
  | n+1, i => if i ∈ A then avg (K i) (first K A h n) else 0

def exitMass (K : Kernel M) (A : Finset M) (h : M → ℝ) (U : ℕ) (i : M) :=
  mass U (fun n => first K A h n i)

def score (K : Kernel M) (A : Finset M) (h : M → ℝ) (U : ℕ) (f : Pay) (t : ℕ) (i : M) :=
  mean U (fun n => first K A h n i) (fun n => f (t+n))

theorem mean_swap (U : ℕ) (b f : Pay) (W : ℕ) (c : Pay) (t : ℕ) :
    mean U b (fun k => mean W c (fun n => f (t+k+n))) =
    mean W c (fun n => mean U b (fun k => f (t+k+n))) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq M] in
theorem mean_avg (U : ℕ) (μ : Dist M) (k : ℕ → M → ℝ) (f : Pay) :
    mean U (fun n => avg μ (k n)) f =
    avg μ (fun i => mean U (fun n => k n i) f) := by
  simp only [mean,avg,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq M] in
theorem mass_avg (U : ℕ) (μ : Dist M) (k : ℕ → M → ℝ) :
    mass U (fun n => avg μ (k n)) =
    avg μ (fun i => mass U (fun n => k n i)) := by
  simp only [mass,avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem first_nn (K : Kernel M) (A : Finset M) (v : ∀ i, 0 ≤ h i) (n : ℕ) (i : M) :
    0 ≤ first K A h n i := by
  induction n generalizing i with
  | zero => rw [first]; split <;> first | exact le_rfl | exact v i
  | succ n ih =>
    rw [first]; split
    · exact avg_lower _ ih
    exact le_rfl

theorem exit_nn (K : Kernel M) (A : Finset M) (v : ∀ i, 0 ≤ h i) (U : ℕ) (i : M) :
    0 ≤ exitMass K A h U i := by
  unfold exitMass mass
  exact Finset.sum_nonneg (fun n _ => first_nn K A v n i)

theorem exit_out (K : Kernel M) (h : M → ℝ) (U : ℕ) {i : M} (hi : i ∉ A) :
    exitMass K A h U i = h i := by
  rw [exitMass,mass,Finset.sum_range_succ']
  simp [first,hi]

theorem score_out (K : Kernel M) (h : M → ℝ) (U : ℕ) (f : Pay) (t : ℕ)
    {i : M} (hi : i ∉ A) : score K A h U f t i = h i*f t := by
  rw [score,mean,Finset.sum_range_succ']
  simp [first,hi]

theorem exit_in (K : Kernel M) (h : M → ℝ) (U : ℕ) {i : M} (hi : i ∈ A) :
    exitMass K A h (U+1) i = avg (K i) (exitMass K A h U) := by
  rw [exitMass,mass,Finset.sum_range_succ']
  simp only [first,hi,ite_true,add_zero]
  exact mass_avg U _ _

theorem score_in (K : Kernel M) (h : M → ℝ) (u : Cut U f) (t : ℕ)
    {i : M} (hi : i ∈ A) : score K A h U f t i = avg (K i) (score K A h U f (t+1)) := by
  change mean U (fun n => first K A h n i) (fun n => f (t+n)) =
    avg (K i) (fun j => mean U (fun n => first K A h n j) (fun n => f (t+1+n)))
  rw [← mean_avg,mean,mean,Finset.sum_range_succ',Finset.sum_range_succ _ U]
  simp only [first,hi,ite_true,zero_mul,add_zero,u (t+1+U) (by omega),mul_zero]
  exact Finset.sum_congr rfl fun n _ => by rw [show t+(n+1) = t+1+n by omega]

theorem score_cut (K : Kernel M) (A : Finset M) (h : M → ℝ) (u : Cut U f)
    (i : M) : Cut U (fun t => score K A h U f t i) := by
  intro t ht
  exact mean_zero _ _ (f:=fun n => f (t+n)) (fun n => u (t+n) (by omega))

theorem exit_le (b : Barrier K A h) (U : ℕ) (i : M) :
    exitMass K A h U i ≤ h i := by
  induction U generalizing i with
  | zero =>
    simp only [exitMass,mass,Nat.zero_add,Finset.sum_range_one,first]
    split
    · exact b.nn i
    exact le_rfl
  | succ U ih =>
    by_cases q : i ∈ A
    · rw [exit_in _ _ U q]
      exact (avg_mono _ ih).trans (b.above i q)
    rw [exit_out _ _ _ q]

theorem score_le (b : Barrier K A h) (s : Safe f) (U t : ℕ) (i : M) :
    score K A h U f t i ≤ h i := by
  have a := mean_le (U:=U) (b:=fun n => first K A h n i) (fun n => first_nn _ _ b.nn n i)
    (f:=fun n => f (t+n)) (fun n => (s _).2)
  rw [mul_one] at a
  exact a.trans (exit_le b _ _)

end Marginal.Horizon
#print axioms Marginal.Horizon.mean_swap
#print axioms Marginal.Horizon.mean_avg
#print axioms Marginal.Horizon.mass_avg
#print axioms Marginal.Horizon.first_nn
#print axioms Marginal.Horizon.exit_nn
#print axioms Marginal.Horizon.exit_out
#print axioms Marginal.Horizon.score_out
#print axioms Marginal.Horizon.exit_in
#print axioms Marginal.Horizon.score_in
#print axioms Marginal.Horizon.score_cut
#print axioms Marginal.Horizon.exit_le
#print axioms Marginal.Horizon.score_le
