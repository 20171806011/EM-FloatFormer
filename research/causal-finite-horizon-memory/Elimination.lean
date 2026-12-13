import Taboo
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] [DecidableEq M]
variable {K : Kernel M} {A : Finset M} {h : M → ℝ} {f : Pay} {U : ℕ} {i : M}

theorem full_mean (R : Return U) (b : Pay) (a : Cut U f) (t : ℕ) :
    mean U b (fun n => full R f (t+n)) =
    endWt R*mean U b (fun n => f (t+n)) +
    mean U R.b (fun k => mean U b (fun n => full R f (t+1+k+n))) := by
  rw [show (fun n => full R f (t+n)) = (fun n => endWt R*f (t+n) +
      mean U R.b (fun k => full R f (t+1+k+n))) by
    funext n
    rw [full_eq R a (t+n)]
    congr 1
    exact congrArg (mean U R.b) (funext (fun k => by
      rw [show t+n+1+k = t+1+k+n by omega]))]
  rw [mean_plus,mean_scal,← mean_swap U R.b (full R f) U b (t+1)]

theorem full_avg (R : Return U) (K : Kernel M) (A : Finset M) (h : M → ℝ)
    (μ : Dist M) (a : Cut U f) (t : ℕ) :
    avg μ (score K A h U (full R f) t) =
    endWt R*avg μ (score K A h U f t) +
    mean U R.b (fun k => avg μ (score K A h U (full R f) (t+1+k))) := by
  have r (g : Pay) (v : ℕ) : avg μ (score K A h U g v) =
      mean U (fun n => avg μ (first K A h n)) (fun n => g (v+n)) :=
    (mean_avg U μ (first K A h) _).symm
  simp_rw [r]
  exact full_mean R _ a t

theorem eliminate (K : Kernel M) (h : M → ℝ) (a : Cut U f) (e : i ∈ A) :
    ∀ t, endWt (row K A U i)*score K A h U f t i =
      avg (K i) (score K (A.erase i) (residue K A h U i) U (full (row K A U i) f) (t+1)) := by
  let R := row K A U i
  let g := residue K A h U i
  have d : Cut U (full R f) := solve_cut _ _ _
  refine back (U:=U) ?_ ?_
  · intro t z
    have v : score K A h U f t i = 0 := score_cut K A h a i t z
    rw [v,mul_zero]
    have m : score K (A.erase i) g U (full R f) (t+1) = fun _ => 0 :=
      funext (fun j => score_cut _ _ _ d j (t+1) (by omega))
    change 0 = avg (K i) (score K (A.erase i) g U (full R f) (t+1))
    rw [m,avg_const]
  intro t _ ih
  change endWt R*score K A h U f t i = avg (K i) (score K (A.erase i) g U (full R f) (t+1))
  rw [full_avg R _ _ _ _ a (t+1),return_score K h a e t,mul_add,← mean_scal]
  congr 1
  apply congrArg (mean U R.b)
  funext k
  rw [show t+1+1+k = t+1+k+1 by omega]
  exact ih (t+1+k) (by omega)

theorem closed_row (b : Barrier K A h) (s : Safe f) (u : Cut U f) (e : i ∈ A)
    (zero : endWt (row K A U i)=0) : ∀ t, score K A h U f t i ≤ 0 := by
  refine back (U:=U) ?_ ?_
  · intro t z
    exact (show score K A h U f t i = 0 from score_cut K A h u i t z).le
  intro t _ ih
  rw [return_score K h u e t]
  have a := avg_mono (K i) (score_le (lower_residue b U i) s U (t+1))
  have j := residue_avg b U e
  rw [zero,zero_mul] at j
  have d := mean_le (U:=U) (row K A U i).nn (f:=fun k => score K A h U f (t+1+k) i)
    (fun k => ih (t+1+k) (by omega))
  linarith

end Marginal.Horizon
#print axioms Marginal.Horizon.full_mean
#print axioms Marginal.Horizon.full_avg
#print axioms Marginal.Horizon.eliminate
#print axioms Marginal.Horizon.closed_row
