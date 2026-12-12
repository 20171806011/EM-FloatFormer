import Recur
noncomputable section
namespace Marginal.Horizon

structure Return (U : ℕ) where
  b : Pay
  nn : ∀ k, 0 ≤ b k
  cap : mass U b ≤ 1

structure Rate where
  e : ℝ
  pos : 0 ≤ e
  top : e < 1

variable {U W : ℕ} (R : Return U) (E : Rate) {f s r : Pay}

def endWt := 1 - mass U R.b
def keep (W : ℕ) (s : Pay) (t k : ℕ) := if k+1 ≤ W then s (t+1+k) else 0
def brief (W : ℕ) : Pay := fun k => if k+1 ≤ W then R.b k else 0
def norm := 1-E.e*mass U R.b
def tilted : Pay := fun k => (1-E.e)/norm R E * R.b k

def full (f : Pay) := solve U R.b (fun t => endWt R*f t)
def short (W : ℕ) (s : Pay) := solve U (brief R W) (fun t => endWt R*s t)
def thin (r : Pay) := solve U (tilted R E) (fun t => endWt R/norm R E*r t)

theorem wt_pos : 0 ≤ endWt R := sub_nonneg.mpr R.cap
theorem norm_pos : 0 < norm R E := by
  unfold norm
  linarith [mul_le_mul_of_nonneg_left R.cap E.pos,E.top]

theorem full_safe (h : Safe f) : Safe (full R f) :=
  solve_safe R.nn (wt_pos R) (by unfold endWt; linarith) h

theorem short_safe (W : ℕ) (h : Safe s) : Safe (short R W s) := by
  apply solve_safe _ (wt_pos R) _ h
  · intro k; unfold brief; split <;> first | exact R.nn _ | exact le_rfl
  have z : mass U (brief R W) ≤ mass U R.b := by
    apply Finset.sum_le_sum; intro k _
    unfold brief; split <;> first | exact R.nn _ | exact le_rfl
  unfold endWt; linarith

theorem thin_safe (h : Safe r) : Safe (thin R E r) := by
  have d := norm_pos R E
  have t := sub_nonneg.mpr E.top.le
  apply solve_safe _ (div_nonneg (wt_pos R) d.le) _ h
  · intro k
    exact mul_nonneg (div_nonneg t d.le) (R.nn k)
  have c : mass U (tilted R E) = (1-E.e)/norm R E * mass U R.b := by
    rw [mass,mass,Finset.mul_sum]; rfl
  rw [c,div_mul_eq_mul_div,← add_div,div_le_iff₀ d]
  unfold endWt norm
  linarith

theorem full_eq (h : Cut U f) (t : ℕ) :
    full R f t = endWt R*f t + mean U R.b (fun k => full R f (t+1+k)) :=
  solve_step R.b (fun _ v => by rw [h _ v,mul_zero]) t

theorem short_eq (W : ℕ) (h : Cut U s) (t : ℕ) :
    short R W s t = endWt R*s t + mean U R.b (keep W (short R W s) t) := by
  have c : Cut U (fun t => endWt R*s t) := fun _ z => by dsimp; rw [h _ z,mul_zero]
  unfold short
  rw [solve_step _ c]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold brief keep
  split <;> simp

theorem thin_eq (h : Cut U r) (t : ℕ) :
    norm R E*thin R E r t = endWt R*r t +
      (1-E.e)*mean U R.b (fun k => thin R E r (t+1+k)) := by
  have c : Cut U (fun t => endWt R/norm R E*r t) :=
    fun _ z => by dsimp; rw [h _ z,mul_zero]
  unfold thin
  rw [solve_step _ c,mul_add]
  have d := norm_pos R E
  congr 1
  · field_simp
  rw [mean,mean,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold tilted
  field_simp

theorem thin_mask (h : Cut U r) (t : ℕ) :
    thin R E r t = endWt R*r t +
      mean U R.b (fun k => E.e*thin R E r t + (1-E.e)*thin R E r (t+1+k)) := by
  rw [mean_plus,mean_const,mean_scal]
  have a := thin_eq R E h t
  unfold norm at a
  linarith

theorem full_far (u : Cut U f) (h : Safe f) (d : Far W f) : Far W (full R f) := by
  unfold Far
  refine back (U:=U) ?_ ?_
  · intro t z v _
    rw [show full R f t = 0 from solve_cut _ _ _ t z, zero_add]
    exact (full_safe R h v).2
  intro t _ ih v hv
  have a := mean_le (U:=U) R.nn (f:=fun k => full R f (t+1+k) + full R f (v+1+k))
    (fun k => ih (t+1+k) (by omega) (v+1+k) (by omega))
  rw [mean_plus] at a
  rw [full_eq R u t,full_eq R u v]
  have q := mul_le_mul_of_nonneg_left (d t v hv) (wt_pos R)
  unfold endWt at *
  linarith

theorem remove_long (u : Cut U f) (v : Cut U s) (d : Far W f)
    (h : Safe f) (j : Safe s) (m : ∀ t, 2*f t ≤ 1+s t) :
    ∀ t, 2*full R f t ≤ 1+short R W s t := by
  refine back (U:=U) ?_ ?_
  · intro t z
    rw [show full R f t = 0 from solve_cut _ _ _ t z]
    linarith [(short_safe R W j t).1]
  intro t _ ih
  by_cases e : 2*full R f t ≤ 1
  · linarith [(short_safe R W j t).1]
  have b : ∀ k, 2*full R f (t+1+k) ≤ 1+keep W (short R W s) t k := by
    intro k; unfold keep
    split
    · exact ih _ (by omega)
    linarith [full_far R u h d t (t+1+k) (by omega)]
  have a := mean_mono (U:=U) R.nn b
  rw [mean_scal,mean_plus,mean_const] at a
  rw [full_eq R u t,short_eq R W v t]
  have z := mul_le_mul_of_nonneg_left (m t) (wt_pos R)
  unfold endWt at *
  linarith

end Marginal.Horizon
#print axioms Marginal.Horizon.wt_pos
#print axioms Marginal.Horizon.norm_pos
#print axioms Marginal.Horizon.full_safe
#print axioms Marginal.Horizon.short_safe
#print axioms Marginal.Horizon.thin_safe
#print axioms Marginal.Horizon.full_eq
#print axioms Marginal.Horizon.short_eq
#print axioms Marginal.Horizon.thin_eq
#print axioms Marginal.Horizon.thin_mask
#print axioms Marginal.Horizon.full_far
#print axioms Marginal.Horizon.remove_long
