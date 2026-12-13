import Sensitive
noncomputable section
namespace Transcript

variable {Ω U : Type} [Fintype U] {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)
  (μ : U → ℝ) (P : U → Plan Ω n)

theorem every_fixed (nw : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ μ i) (one : ∑ i, μ i=1)
    {r D : ℝ} (b : sourceInfo w s ≤ r*mass w s*Real.log 2)
    (safe : safeFixed w s μ P D) (tight : n-r=4*n*D) (j : ℕ) (t : j<n) :
    avg μ (fun i => risk w wide (exactAt j) s (P i))=4*D*mass w s := by
  have e := avg_mono μ p (fun i => panel_budget w s (P i) wide (fixed n))
  rw [avg_sum,panel_tight w s μ P nw p one b safe tight,tight] at e
  have z := Finset.sum_eq_sum_iff_of_le (s:=Finset.range n)
    (fun a h => launch_bound w s μ P p _ (safe a (Finset.mem_range.mp h)))
  apply z.mp _ j (Finset.mem_range.mpr t)
  apply le_antisymm (Finset.sum_le_sum
    (fun a h => launch_bound w s μ P p _ (safe a (Finset.mem_range.mp h))))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  linarith only [e]

theorem stress_top {d : ℝ} (a : safeAudit w s μ P flexible d) :
    avg μ (fun i => stress w s (P i)) ≤ 8*d*mass w s := by
  unfold stress
  rw [avg_four]
  have z := four_mono a
  unfold four at *
  linarith only [z]

-- No fixed-cut optimum can beat the larger of the two endpoint inequalities.
theorem fixed_stop_lower (Q : U → Plan Ω (n+1))
    (nw : ∀ i, 0 < w i) (p : ∀ i, 0 < μ i) (one : ∑ i, μ i=1) (pos : 0 < mass w s)
    {r : ℕ} (c : s.card ≤ 2^r) (u : 0<r) (t : r<n+1)
    {D d : ℝ} (safe : safeFixed w s μ Q D) (tight : ((n+1:ℕ):ℝ)-r=4*(n+1:ℕ)*D)
    (a : safeAudit w s μ Q flexible d) :
    2+max (4*D) (1-4*D) ≤ 8*d := by
  have e (i : U) := launch_cell w s μ Q nw p one pos c safe tight i
  have q (i : U) := (p i).le
  have m := (source_cap w s r nw pos c).1
  have upper := stress_top w s μ Q a
  have lo := avg_mono μ q (fun i => stop_first w s (fun j => (nw j).le) (Q i) (e i) u t)
  rw [avg_add,avg_const μ one,every_fixed w s μ Q (fun i => (nw i).le)
    q one m safe tight n (by omega)] at lo
  have hi := avg_mono μ q (fun i => (stop_two w s (fun j => (nw j).le) (Q i) (e i) t).2)
  rw [avg_const μ one,avg_add,every_fixed w s μ Q (fun i => (nw i).le)
    q one m safe tight 0 (by omega)] at hi
  apply le_of_mul_le_mul_right _ pos
  rcases le_total (4*D) (1-4*D) with x|x
  · rw [max_eq_right x]
    linarith only [upper,hi]
  rw [max_eq_left x]
  linarith only [upper,lo]

end Transcript
end

#print axioms Transcript.every_fixed
#print axioms Transcript.stress_top
#print axioms Transcript.fixed_stop_lower
