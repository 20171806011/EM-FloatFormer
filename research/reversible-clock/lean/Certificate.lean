import Clock

/-! Potential certificates for all finite timed walks in a directed graph.
Each legal ordered pair has a duration-dependent edge cost. -/
namespace ReversibleClock

universe u
variable {V : Type u} {ok : V → V → Prop}

inductive TimedWalk (ok : V → V → Prop) : V → V → Type u where
  | nil (v : V) : TimedWalk ok v v
  | cons {u v z : V} (legal : ok u v) (t : ℝ) (positive : 0 < t)
      (rest : TimedWalk ok v z) : TimedWalk ok u z

noncomputable def TimedWalk.total (w : V → V → ℝ → ℝ) {u z : V}
    (P : TimedWalk ok u z) : ℝ := match P with
  | .nil _ => 0
  | .cons (u := u) (v := v) _ t _ rest => w u v t + rest.total w

theorem TimedWalk.total_add (w b : V → V → ℝ → ℝ) {u z : V} (P : TimedWalk ok u z) :
    P.total (fun i j t => w i j t + b i j t) = P.total w + P.total b := by
  induction P with
  | nil => simp [total]
  | cons _ _ _ _ ih => simp only [total, ih]; ring

theorem TimedWalk.total_scale (w : V → V → ℝ → ℝ) (x : ℝ) {u z : V} (P : TimedWalk ok u z) :
    P.total (fun i j t => x * w i j t) = x * P.total w := by
  induction P with
  | nil => simp [total]
  | cons _ _ _ _ ih => simp only [total, ih]; ring

theorem TimedWalk.potential_bound (w : V → V → ℝ → ℝ) (h : V → ℝ) {u z : V}
    (P : TimedWalk ok u z)
    (localBound : ∀ i j, ok i j → ∀ t > 0, h i ≤ w i j t + h j) :
    h u ≤ P.total w + h z := by
  induction P with
  | nil => simp [total]
  | cons valid t ht rest ih =>
    simp only [total]
    linarith [localBound _ _ valid t ht]

/-- A verified local Bellman inequality at a single nonnegative price gives a
lower bound on every feasible walk, including arbitrary detours. -/
theorem TimedWalk.deadline_bound (e : V → V → ℝ → ℝ) (h : V → ℝ) {x D : ℝ}
    {u z : V} (P : TimedWalk ok u z) (hx : 0 ≤ x)
    (localBound : ∀ i j, ok i j → ∀ t > 0, h i ≤ (e i j t + x * t) + h j)
    (feasible : P.total (fun _ _ t => t) ≤ D) :
    h u - h z - x * D ≤ P.total e := by
  have tel := P.potential_bound (fun i j t => e i j t + x * t) h localBound
  rw [P.total_add e (fun _ _ t => x * t), P.total_scale (fun _ _ t => t) x] at tel
  linarith [mul_le_mul_of_nonneg_left feasible hx]

/-- Reduce the per-clock inequality to the radical edge inequality that a
shortest-path potential or integer-rounded lower edge weights can certify. -/
theorem edge_price_lift {a b x t H K : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ b + x)
    (ht : 0 < t) (hedge : H ≤ 2 * Real.sqrt (a * (b + x)) + K) :
    H ≤ (a / t + b * t + x * t) + K := by
  linarith [scalar_price_bound ha hc ht]

#print axioms TimedWalk.total_add
#print axioms TimedWalk.total_scale
#print axioms TimedWalk.potential_bound
#print axioms TimedWalk.deadline_bound
#print axioms edge_price_lift
end ReversibleClock
