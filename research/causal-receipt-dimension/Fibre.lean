import Economics

noncomputable section
namespace Rare
variable {H O : Type} [Fintype O]
variable (R : Read H O) {S : Finset H} {ε : ℝ}

theorem by_column [DecidableEq H] (p : S.Nonempty)
    (b : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → feasible R {i,j} ε) (z : 0 ≤ ε) :
    feasible R S (Fintype.card O * ε) := by
  classical
  let f : Finset H → O → ℝ := fun V =>
    if t : feasible R V ε then Classical.choose t else fun _ => 0
  refine ⟨common R f p, ?_⟩
  intro i a
  have claim (o : O) : R.q i o * (common R f p o-R.μ i o)^2 ≤ ε := by
    obtain ⟨j,m,e⟩ := Finset.exists_mem_eq_sup' p (fun j => gap R f i j o)
    have y := in_interval R f p a o
    rw [rad,e,gap] at y
    by_cases u : i=j
    · rw [ite_eq_left u] at y
      rw [abs_nonpos_iff.mp y]; simpa using z
    rw [ite_eq_right u] at y
    have g := b i a j m u
    have r : radius R i (f {i,j}) ≤ ε := by
      dsimp only [f]
      rw [dite_eq_left g]
      exact Classical.choose_spec g i (by simp)
    apply le_trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr y) (R.prob i o))
    apply le_trans _ r
    exact Finset.single_le_sum (f:= fun x => R.q i x*(f {i,j} x-R.μ i x)^2)
      (fun x _ => mul_nonneg (R.prob _ _) (sq_nonneg _)) (Finset.mem_univ o)
  simpa [radius] using Finset.sum_le_sum (s:=Finset.univ) (fun o _ => claim o)

theorem price_dimension [DecidableEq H] (p : S.Nonempty)
    (b : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → random R {i,j} ε) (z : 0 ≤ ε) :
    pure R S (min (Fintype.card O * ε) ((S.card-1:ℕ) * ε)) := by
  have h (i) (a : i ∈ S) (j) (v : j ∈ S) (u : i ≠ j) := (random_iff R).mp (b i a j v u)
  rw [pure_iff]
  rcases le_total (Fintype.card O*ε) (((S.card-1:ℕ):ℝ)* ε) with e|e
  · rw [min_eq_left e]; exact by_column R p h z
  rw [min_eq_right e]; exact glued R p h

theorem weaken {x y : ℝ} (p : feasible R S x) (h : x ≤ y) : feasible R S y := by
  obtain ⟨f,b⟩ := p
  exact ⟨f,fun i a => (b i a).trans h⟩

theorem restrictCell {T : Finset H} (u : T ⊆ S) (p : feasible R S ε) : feasible R T ε := by
  obtain ⟨f,b⟩ := p
  exact ⟨f,fun i a => b i (u a)⟩

end Rare
end

#print axioms Rare.by_column
#print axioms Rare.price_dimension
#print axioms Rare.weaken
#print axioms Rare.restrictCell
