import Fixed
noncomputable section
namespace Transcript

variable {Ω U : Type} [Fintype U] {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)
  (μ : U → ℝ) (P : U → Plan Ω n)

def safeFixed (D : ℝ) : Prop :=
  ∀ j < n, safeAudit w s μ P (exactAt j) D

theorem avg_sum (g : U → ℕ → ℝ) (t : ℕ) :
    avg μ (fun i => ∑ j ∈ Finset.range t, g i j)=
      ∑ j ∈ Finset.range t, avg μ (fun i => g i j) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_neg (g : U → ℝ) : avg μ (fun i => -g i)= -avg μ g := by
  simp only [avg,mul_neg,Finset.sum_neg_distrib]

theorem avg_panel (p : ∀ i, 0 ≤ μ i) (A : U → Ask n) (g : ℝ → ℝ → ℝ)
    {B : ℝ} (b : ∀ j < n, avg μ (fun i => risk w g (exactAt j) s (P i)) ≤ B) :
    avg μ (fun i => panel w g s (P i) (A i)) ≤ n*B := by
  have t := avg_mono μ p (fun i => panel_budget w s (P i) g (A i))
  rw [avg_sum] at t
  apply t.trans
  have a := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => b j (Finset.mem_range.mp hj))
  simpa using a

theorem cap_panel (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    (A : U → Ask n) {r : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2) :
    (n-r)*mass w s ≤ avg μ (fun i => panel w wide s (P i) (A i)) := by
  have e := avg_mono μ p (fun i => panel_entropy w s (P i) nw (A i) b)
  rwa [avg_const μ one] at e

theorem fixed_lower (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    (pos : 0 < mass w s) {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) : n-r ≤ 4*n*D := by
  let A : U → Ask n := fun _ => fixed n
  have e := cap_panel w s μ P nw p one A b
  have t := avg_panel w s μ P p A wide (fun j hj => launch_bound w s μ P p _ (safe j hj))
  apply le_of_mul_le_mul_right _ pos
  linarith only [e,t]

theorem panel_tight (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) (tight : n-r=4*n*D) (A : U → Ask n) :
    avg μ (fun i => panel w wide s (P i) (A i))=(n-r)*mass w s := by
  have t := avg_panel w s μ P p A wide (fun j hj => launch_bound w s μ P p _ (safe j hj))
  exact le_antisymm (by linarith only [t,congrArg (fun x : ℝ => x*mass w s) tight])
    (cap_panel w s μ P nw p one A b)

theorem panel_point (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 < μ i) (one : ∑ i, μ i=1)
    {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) (tight : n-r=4*n*D) (i : U) (A : Ask n) :
    panel w wide s (P i) A=(n-r)*mass w s := by
  have e := panel_tight w s μ P nw (fun u => (p u).le) one b safe tight (fun _ => A)
  have g := avg_const μ one ((n-r)*mass w s)
  have z := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (panel_entropy w s (P u) nw A b) (p u).le)).mp
    (g.trans e.symm) i (Finset.mem_univ i)
  exact mul_left_cancel₀ (p i).ne' z.symm

theorem fixed_to_total (p : ∀ i, 0 ≤ μ i) {D : ℝ} (safe : safeFixed w s μ P D) :
    safeTotal w s μ P (n*D) := by
  intro h A
  have t := avg_panel w s μ P p A (adverse h) (fun j hj => safe j hj h)
  have v := avg_mono μ p (fun i => panel_edge w s (P i) h (A i))
  rw [avg_neg] at v
  linarith only [t,v]

theorem fixed_world_exact (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) (tight : n-r=4*n*D) (h : World) (A : U → Ask n) :
    avg μ (fun i => panel w (adverse h) s (P i) (A i))=n*(2*D*mass w s) := by
  apply full_equal (g:=fun H => avg μ (fun i => panel w (adverse H) s (P i) (A i)))
    (fun H => avg_panel w s μ P p A _ (fun j hj => safe j hj H)) _ h
  rw [← avg_four]
  simp_rw [panel_four]
  rw [avg_mul,panel_tight w s μ P nw p one b safe tight,tight]
  ring

theorem fixed_total_exact (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) (tight : n-r=4*n*D) (h : World) :
    avg μ (fun i => edge w h s (P i) (greedy w h s (P i)))= -(n-r)/2*mass w s := by
  have t := fixed_world_exact w s μ P nw p one b safe tight h (fun i => greedy w h s (P i))
  simp_rw [← greedy_eq] at t
  rw [avg_neg] at t
  rw [tight]
  linarith only [t]

end Transcript
end

#print axioms Transcript.avg_sum
#print axioms Transcript.avg_neg
#print axioms Transcript.avg_panel
#print axioms Transcript.cap_panel
#print axioms Transcript.fixed_lower
#print axioms Transcript.panel_tight
#print axioms Transcript.panel_point
#print axioms Transcript.fixed_to_total
#print axioms Transcript.fixed_world_exact
#print axioms Transcript.fixed_total_exact
