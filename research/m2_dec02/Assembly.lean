import Signature
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Global assembly on the actual three-dimensional source space. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Dec02.Assembly

abbrev State := Fin 3 → ℝ

/-- An a.e. density bound suffices on arbitrary source cells. -/
theorem dominated_of_density (f : State → ℝ≥0∞) (M : ℝ≥0∞)
    (bound : f ≤ᵐ[volume] fun _ => M) :
    volume.withDensity f ≤ M • volume := by
  simpa only [withDensity_const] using withDensity_mono bound

/-- Each coordinate lies within a common radius of one representative.
The ambient Lebesgue measure is the product measure on three real axes. -/
theorem mass_of_coordinate_diameter (μ : Measure State) [IsFiniteMeasure μ]
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (dom : μ ≤ ENNReal.ofReal M • volume)
    (s : Set State) (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |y i - x i| ≤ R) :
    μ.real s ≤ M * (2 * R)^3 := by
  rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, measureReal_empty]
    positivity
  let lo : State := fun i => x i - R
  let hi : State := fun i => x i + R
  have sub : s ⊆ Icc lo hi := by
    intro y hy
    exact ⟨fun i => by have := (abs_le.mp (hd x hx y hy i)).1; dsimp [lo]; linarith,
      fun i => by have := (abs_le.mp (hd x hx y hy i)).2; dsimp [hi]; linarith⟩
  have width (i : Fin 3) : hi i - lo i = 2 * R := by dsimp [lo, hi]; ring
  have vol : volume (Icc lo hi) = (ENNReal.ofReal (2 * R))^3 := by
    simp [Real.volume_Icc_pi, width]
  have est : μ s ≤ ENNReal.ofReal M * (ENNReal.ofReal (2 * R))^3 := by
    calc
      μ s ≤ μ (Icc lo hi) := measure_mono sub
      _ ≤ _ := dom (Icc lo hi)
      _ = _ := by rw [smul_apply, vol]; rfl
  have out := ENNReal.toReal_mono (by finiteness) est
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * R by linarith)] using out

/-- Markov screening of one master query, including the finite integer cutoff. -/
theorem screen (μ : Measure State) [IsFiniteMeasure μ] (E : Set State)
    (n : State → ℕ) (B : ℕ) (hint : Integrable (fun x => (n x : ℝ)) μ) :
    μ.real E ≤ μ.real {x ∈ E | n x ≤ B} + (∫ x, (n x : ℝ) ∂μ) / (B + 1) := by
  let tail := {x : State | (B : ℝ) + 1 ≤ (n x : ℝ)}
  have hcov : E ⊆ {x ∈ E | n x ≤ B} ∪ tail := by
    intro x hx
    by_cases h : n x ≤ B
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (by change (B : ℝ) + 1 ≤ (n x : ℝ); exact_mod_cast Nat.lt_of_not_ge h)
  have hmark : ((B : ℝ) + 1) * μ.real tail ≤ ∫ x, (n x : ℝ) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
      hint _
  have hpos : 0 < (B : ℝ) + 1 := by positivity
  have tailBound : μ.real tail ≤ (∫ x, (n x : ℝ) ∂μ) / (B+1) :=
    (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hmark)
  exact (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
    (add_le_add_right tailBound _))

abbrev Slot (J : ℕ) := Option (Fin J × Fin 3)

/-- The B slots encode both the level and its modulo-three colour. -/
def key {J : ℕ} (B : ℕ) (lev : List (Fin J)) (bin : ℕ → ℕ) : Fin B → Slot J :=
  fun i => (lev.map (fun (j : Fin J) =>
    (j, (⟨bin j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))))[i.val]?

private theorem key_recovers {J B : ℕ} {a b : List (Fin J)} {p q : ℕ → ℕ}
    (ha : a.length ≤ B) (hb : b.length ≤ B) (hk : key B a p = key B b q) :
    (a.map Fin.val).map (fun j => (j, p j % 3)) =
    (b.map Fin.val).map (fun j => (j, q j % 3)) := by
  let packed (l : List (Fin J)) (f : ℕ → ℕ) :=
    l.map (fun (j : Fin J) => (j, (⟨f j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)))
  have same : packed a p = packed b q := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · exact congrFun hk ⟨i, hi⟩
    · have ea : (packed a p).length ≤ i := by simp [packed]; omega
      have eb : (packed b q).length ≤ i := by simp [packed]; omega
      simp [List.getElem?_eq_none ea, List.getElem?_eq_none eb]
  have out := congrArg (List.map (fun v : Fin J × Fin 3 => (v.1.val, v.2.val))) same
  simpa [packed, List.map_map, Function.comp_def] using out

/-- Local inputs after fixing a source segment and a random seed. A collision
selects an exceptional scale, and close first coordinates bound the others. -/
structure LocalGeometry (P N I J : ℕ) (E : Fin P → Set State)
    (bad : Fin P → State → List (Fin J)) (R : ℝ) where
  label : Fin P → State → Fin N × Fin I
  h : ℕ → ℝ
  positive : 0 < h 0
  doubling : ∀ j, h (j+1) = 2*h j
  nonneg : ∀ t, ∀ x ∈ E t, 0 ≤ x 0
  span : ∀ t, ∀ x ∈ E t, ∀ y ∈ E t, y 0 - x 0 ≤ h J
  collision : ∀ t, ∀ x ∈ E t, ∀ y ∈ E t, label t x = label t y →
    ∀ j : Fin J, h j < y 0 - x 0 → y 0 - x 0 ≤ 2 * h j →
    j ∈ bad t x ∨ j ∈ bad t y
  companion : ∀ t, ∀ x ∈ E t, ∀ y ∈ E t, label t x = label t y →
    |y 0 - x 0| ≤ h 0 → ∀ i, |y i - x i| ≤ R

theorem positive_width {h : ℕ → ℝ} (h0 : 0 < h 0)
    (step : ∀ j, h (j+1) = 2*h j) (j : ℕ) : 0 < h j := by
  induction j with
  | zero => exact h0
  | succ j ih => rw [step]; positivity

noncomputable def realBin (x : State) (h : ℕ → ℝ) (j : ℕ) : ℕ := ⌊x 0 / h j⌋₊

theorem realBin_spec {x : State} {h : ℕ → ℝ} {j : ℕ} (hx : 0 ≤ x 0)
    (hh : 0 < h j) : (realBin x h j : ℝ) * h j ≤ x 0 ∧
      x 0 < ((realBin x h j : ℝ) + 1) * h j :=
  ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩

/-- Bound the mass of a query's surviving states with B padded slots. -/
theorem retained_mass {P N I J : ℕ} {E : Fin P → Set State}
    {bad : Fin P → State → List (Fin J)} {M R : ℝ}
    (G : LocalGeometry P N I J E bad R) (μ : Measure State) [IsFiniteMeasure μ]
    (dom : μ ≤ ENNReal.ofReal M • volume) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (t : Fin P) (B : ℕ) :
    μ.real {x ∈ E t | (bad t x).length ≤ B} ≤
      (N : ℝ) * I * (1 + 3 * (J : ℝ))^B * (M * (2 * R)^3) := by
  classical
  let D := {x ∈ E t | (bad t x).length ≤ B}
  let K := (Fin N × Fin I) × (Fin B → Slot J)
  let code (x : State) : K := (G.label t x, key B (bad t x) (realBin x G.h))
  let cell (k : K) := {x ∈ D | code x = k}
  have cover : D ⊆ ⋃ k, cell k := by
    intro x hx
    exact mem_iUnion.mpr ⟨code x, hx, rfl⟩
  have bound (k : K) : μ.real (cell k) ≤ M * (2 * R)^3 := by
    apply mass_of_coordinate_diameter μ hM hR dom
    intro x hx y hy
    have same : code x = code y := hx.2.trans hy.2.symm
    have lab : G.label t x = G.label t y := congrArg Prod.fst same
    have sig := key_recovers hx.1.2 hy.1.2 (congrArg Prod.snd same)
    let lev (z : E t) := (bad t z.val).map Fin.val
    let b (z : E t) := realBin z.val G.h
    have pair := M2Signature.packing_ordered (R := ℝ)
      (fun z : E t => z.val 0) (fun z => G.label t z.val) lev b J G.h
      G.positive G.doubling (fun z j => realBin_spec (G.nonneg t z.val z.property)
        (positive_width G.positive G.doubling j))
      (fun z w => G.span t z.val z.property w.val w.property)
      (fun z w hl j hj h1 h2 => by
        rcases G.collision t z.val z.property w.val w.property hl ⟨j, hj⟩ h1 h2 with hz | hw
        · exact Or.inl (List.mem_map.mpr ⟨_, hz, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨_, hw, rfl⟩))
      ⟨x, hx.1.1⟩ ⟨y, hy.1.1⟩ lab sig
    exact G.companion t x hx.1.1 y hy.1.1 lab (abs_le.mpr pair)
  have union := (measureReal_mono (μ := μ) cover).trans (measureReal_iUnion_fintype_le cell)
  have ub := union.trans (Finset.sum_le_sum fun k _ => bound k)
  simpa [D, K, Slot, Fintype.card_fun, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    add_comm, mul_comm, mul_left_comm, mul_assoc] using ub

/-- Average the Markov inequality and a finite signature mass bound. -/
theorem message_bound_from_retained {P N I J B : ℕ} (hP : 0 < P)
    (μ : Measure State) [IsFiniteMeasure μ] (E : Fin P → Set State)
    (bad : Fin P → State → List (Fin J)) {r M W C c K : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hW : 0 < W) (hC : 0 < C)
    {T : ℝ} (hT : 0 < T)
    (retain : ∀ t, μ.real {x ∈ E t | (bad t x).length ≤ B} ≤
      (N : ℝ) * I * T * (M * (2 * (W*r))^3))
    (hbins : (I : ℝ) * r ≤ C)
    (hE : P * c ≤ ∑ t, μ.real (E t))
    (hint : ∀ t, Integrable (fun x => ((bad t x).length : ℝ)) μ)
    (hcost : (∑ t, ∫ x, ((bad t x).length : ℝ) ∂μ) ≤ P * K) :
    (c - K / (B + 1)) / (C * M * (2*W)^3 * T * r^2) ≤ N := by
  classical
  let U : ℝ := (N : ℝ) * I * T * (M * (2 * (W*r))^3)
  have each (t : Fin P) : μ.real (E t) ≤ U + (∫ x, ((bad t x).length : ℝ) ∂μ) / (B+1) :=
    (screen μ (E t) (fun x => (bad t x).length) B (hint t)).trans
      (add_le_add_left (retain t) _)
  have summed := hE.trans (Finset.sum_le_sum fun t _ => each t)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at summed
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at summed
  have moment := div_le_div_of_nonneg_right hcost
    (show 0 ≤ (B : ℝ) + 1 by positivity)
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have total : (P : ℝ) * c ≤ P * (U + K / (B + 1)) := by
    calc
      _ ≤ P * U + (P * K) / (B + 1) := summed.trans (add_le_add_right moment _)
      _ = _ := by ring
  have lower := (mul_le_mul_iff_right₀ hp).mp total
  apply (div_le_iff₀ (by positivity)).2
  have nb : U ≤ (N : ℝ) * (C * M * (2*W)^3 * T * r^2) := by
    calc
      U = ((I : ℝ) * r) * ((N : ℝ) * M * (2*W)^3 * T * r^2) := by dsimp [U]; ring
      _ ≤ C * ((N : ℝ) * M * (2*W)^3 * T * r^2) :=
        mul_le_mul_of_nonneg_right hbins (by positivity)
      _ = _ := by ring
  linarith

/-- Finite query averages and a continuous source yield the message bound. -/
theorem global_message_bound {P N I J B : ℕ} (hP : 0 < P)
    (μ : Measure State) [IsFiniteMeasure μ] (E : Fin P → Set State)
    (bad : Fin P → State → List (Fin J)) {r M W C c K : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hW : 0 < W) (hC : 0 < C)
    (dom : μ ≤ ENNReal.ofReal M • volume)
    (G : LocalGeometry P N I J E bad (W*r))
    (hbins : (I : ℝ) * r ≤ C)
    (hE : P * c ≤ ∑ t, μ.real (E t))
    (hint : ∀ t, Integrable (fun x => ((bad t x).length : ℝ)) μ)
    (hcost : (∑ t, ∫ x, ((bad t x).length : ℝ) ∂μ) ≤ P * K) :
    (c - K / (B + 1)) / (C * M * (2*W)^3 * (1+3*(J : ℝ))^B * r^2) ≤ N :=
  message_bound_from_retained hP μ E bad hr hM hW hC (by positivity)
    (fun t => retained_mass G μ dom hM.le (mul_pos hW hr).le t B) hbins hE hint hcost

/-- Quantification over all feasible message counts gives the same bound for
the smallest feasible count, allowing segment choice and density to vary by code. -/
theorem global_minimum_bound {P J B : ℕ} (hP : 0 < P)
    (codes : Set ℕ) (hne : codes.Nonempty) {r M W C c K : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hW : 0 < W) (hC : 0 < C)
    (witness : ∀ N ∈ codes, ∃ (μ : Measure State) (_ : IsFiniteMeasure μ)
      (I : ℕ) (E : Fin P → Set State) (bad : Fin P → State → List (Fin J)),
      μ ≤ ENNReal.ofReal M • volume ∧
      Nonempty (LocalGeometry P N I J E bad (W*r)) ∧
      (I : ℝ) * r ≤ C ∧ P * c ≤ ∑ t, μ.real (E t) ∧
      (∀ t, Integrable (fun x => ((bad t x).length : ℝ)) μ) ∧
      (∑ t, ∫ x, ((bad t x).length : ℝ) ∂μ) ≤ P * K) :
    (c - K / (B + 1)) / (C * M * (2*W)^3 * (1+3*(J : ℝ))^B * r^2) ≤
      (sInf codes : ℕ) := by
  obtain ⟨μ, hμ, I, E, bad, dom, ⟨G⟩, bins, support, hint, cost⟩ :=
    witness (sInf codes) (Nat.sInf_mem hne)
  let _ := hμ
  exact global_message_bound hP μ E bad hr hM hW hC dom G bins support hint cost

#print axioms global_minimum_bound
#print axioms message_bound_from_retained
#print axioms positive_width
#print axioms realBin_spec
#print axioms retained_mass
#print axioms global_message_bound
#print axioms dominated_of_density
#print axioms mass_of_coordinate_diameter
#print axioms screen
end Dec02.Assembly
