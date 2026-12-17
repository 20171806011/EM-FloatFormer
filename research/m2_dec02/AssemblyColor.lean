import Assembly
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.Floor

/-! Remove the level-list cost when both ends mark every far collision. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Dec02.Assembly

abbrev Coloring (J : ℕ) := Fin J → Fin 3

def compatible {J : ℕ} (levels : List (Fin J)) (a : Coloring J) : Finset (Coloring J) :=
  Fintype.piFinset fun j => if j ∈ levels then {a j} else Finset.univ

theorem compatible_iff {J : ℕ} {l : List (Fin J)} {a g : Coloring J} :
    g ∈ compatible l a ↔ ∀ j ∈ l, g j = a j := by
  rw [compatible, Fintype.mem_piFinset]
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : j ∈ l
    · simpa [hj] using h j hj
    · simp [hj]

/-- Entries of the same level need only one compatible choice, even if repeated. -/
theorem compatible_count {J : ℕ} (l : List (Fin J)) (a : Coloring J) :
    (compatible l a).card = 3 ^ (J - l.toFinset.card) := by
  classical
  rw [compatible, Fintype.card_piFinset]
  have one (j : Fin J) :
      (if j ∈ l then ({a j} : Finset (Fin 3)) else Finset.univ).card =
      if j ∈ l.toFinset then 1 else 3 := by
    by_cases hj : j ∈ l <;> simp [hj]
  simp_rw [one]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl,
    Fintype.card_fin]

/-- If every point belongs to enough colors, integrate the finite cover's
pointwise multiplicity. Both the surviving set and colour events are measurable. -/
theorem mass_of_color_cover {J B : ℕ} (μ : Measure State) [IsFiniteMeasure μ]
    (D : Set State) (hD : MeasurableSet D) (l : State → List (Fin J))
    (a : State → Coloring J) (length : ∀ x ∈ D, (l x).length ≤ B)
    (S : Coloring J → Set State)
    (hs : ∀ g, S g = {x ∈ D | g ∈ compatible (l x) (a x)})
    (hm : ∀ g, MeasurableSet (S g)) {U : ℝ} (bound : ∀ g, μ.real (S g) ≤ U) :
    μ.real D ≤ (3 : ℝ)^B * U := by
  classical
  let L : ℝ := 3 ^ J
  let T : ℝ := 3 ^ B
  let ind (s : Set State) := s.indicator (fun _ => (1 : ℝ))
  have pointwise (x : State) : L * ind D x ≤ T * ∑ g, ind (S g) x := by
    by_cases hx : x ∈ D
    · have he (g : Coloring J) : ind (S g) x =
          if g ∈ compatible (l x) (a x) then 1 else 0 := by
        simp [ind, hs, Set.indicator, hx]
      rw [show ind D x = 1 from Set.indicator_of_mem hx _, mul_one]
      simp_rw [he]
      rw [Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, compatible_count, Nat.cast_pow,
        Nat.cast_ofNat]
      have hsize := (l x).toFinset_card_le.trans (length x hx)
      have e : J ≤ B + (J - (l x).toFinset.card) := by omega
      dsimp [L, T]
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) e
    · have he (g : Coloring J) : ind (S g) x = 0 := by simp [ind, hs, hx]
      simp [ind, hx, he]
  have hInd (s : Set State) (hm' : MeasurableSet s) : Integrable (ind s) μ :=
    (integrable_const 1).indicator hm'
  have hSum : Integrable (fun x => ∑ g, ind (S g) x) μ :=
    integrable_finsetSum _ (fun g _ => hInd _ (hm g))
  have integrated := integral_mono ((hInd D hD).const_mul L) (hSum.const_mul T) pointwise
  change (∫ x, L * ind D x ∂μ) ≤ ∫ x, T * (∑ g, ind (S g) x) ∂μ at integrated
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun g _ => hInd _ (hm g))] at integrated
  have hI (s : Set State) (ms : MeasurableSet s) : ∫ x, ind s x ∂μ = μ.real s :=
    integral_indicator_one ms
  rw [hI D hD] at integrated
  simp_rw [fun g => hI (S g) (hm g)] at integrated
  have est := Finset.sum_le_sum (s := Finset.univ) (fun g _ => bound g)
  have scaled : L * μ.real D ≤ L * (T * U) := by
    calc
      _ ≤ T * ∑ g, μ.real (S g) := integrated
      _ ≤ T * (∑ _ : Coloring J, U) := mul_le_mul_of_nonneg_left est (by dsimp [T]; positivity)
      _ = _ := by simp [L, Coloring]; ring
  exact (mul_le_mul_iff_right₀ (show 0 < L by dsimp [L]; positivity)).mp scaled

noncomputable def binColor {J : ℕ} (h : ℕ → ℝ) (x : State) : Coloring J :=
  fun j => ⟨realBin x h j % 3, Nat.mod_lt _ (by decide)⟩

def bothBad {P N I J : ℕ} {E : Fin P → Set State} {bad : Fin P → State → List (Fin J)}
    {R : ℝ} (G : LocalGeometry P N I J E bad R) : Prop :=
  ∀ t, ∀ x ∈ E t, ∀ y ∈ E t, G.label t x = G.label t y → ∀ j : Fin J,
    G.h j < y 0 - x 0 → y 0 - x 0 ≤ 2 * G.h j → j ∈ bad t x ∧ j ∈ bad t y

def retained {P J : ℕ} (E : Fin P → Set State) (bad : Fin P → State → List (Fin J))
    (B : ℕ) (t : Fin P) := {x ∈ E t | (bad t x).length ≤ B}

noncomputable def aligned {P J : ℕ} (E : Fin P → Set State) (bad : Fin P → State → List (Fin J))
    (B : ℕ) (h : ℕ → ℝ) (g : Coloring J) (t : Fin P) :=
  {x ∈ retained E bad B t | g ∈ compatible (bad t x) (binColor h x)}

/-- Alignment is Borel whenever retention and each level mark are Borel. -/
theorem aligned_measurable {P J B : ℕ} {E : Fin P → Set State}
    {bad : Fin P → State → List (Fin J)} (h : ℕ → ℝ) (t : Fin P)
    (hret : MeasurableSet (retained E bad B t))
    (hbad : ∀ j, MeasurableSet {x | j ∈ bad t x}) (g : Coloring J) :
    MeasurableSet (aligned E bad B h g t) := by
  classical
  have hcoord : Measurable (fun x : State => x 0) := measurable_pi_apply 0
  have hbin (j : Fin J) : Measurable (fun x : State => realBin x h j) := by
    change Measurable (fun x : State => ⌊x 0 / h j⌋₊)
    have hquot : Measurable (fun x : State => x 0 / h j) := hcoord.div_const (h j)
    exact hquot.nat_floor
  have hcol (j : Fin J) : MeasurableSet {x : State | g j = binColor h x j} := by
    let allowed := {n : ℕ | (g j).val = n % 3}
    have hA : MeasurableSet allowed := Set.Countable.measurableSet (Set.to_countable _)
    have eq : {x : State | g j = binColor h x j} =
        (fun x : State => realBin x h j) ⁻¹' allowed := by
      ext x
      exact Fin.ext_iff
    rw [eq]
    exact (hbin j) hA
  have eq : aligned E bad B h g t = retained E bad B t ∩
      ⋂ j : Fin J, ({x : State | j ∈ bad t x}ᶜ ∪ {x : State | g j = binColor h x j}) := by
    ext x
    simp only [aligned, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, compatible_iff]
    constructor
    · rintro ⟨hx, ha⟩
      exact ⟨hx, fun j => by
        by_cases hj : j ∈ bad t x
        · exact Or.inr (ha j hj)
        · exact Or.inl hj⟩
    · rintro ⟨hx, ha⟩
      exact ⟨hx, fun j hj => (ha j).resolve_left (not_not_intro hj)⟩
  rw [eq]
  exact hret.inter (MeasurableSet.iInter fun j => (hbad j).compl.union (hcol j))

private theorem aligned_mass {P N I J : ℕ} {E : Fin P → Set State}
    {bad : Fin P → State → List (Fin J)} {M R : ℝ}
    (G : LocalGeometry P N I J E bad R) (both : bothBad G)
    (μ : Measure State) [IsFiniteMeasure μ] (dom : μ ≤ ENNReal.ofReal M • volume)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (t : Fin P) (B : ℕ) (g : Coloring J) :
    μ.real (aligned E bad B G.h g t) ≤ (N : ℝ) * I * (M * (2*R)^3) := by
  let A := aligned E bad B G.h g
  let empty : Fin P → State → List (Fin J) := fun _ _ => []
  have newG : LocalGeometry P N I J A empty R := {
    label := G.label, h := G.h, positive := G.positive, doubling := G.doubling
    nonneg := fun t' x hx => G.nonneg t' x hx.1.1
    span := fun t' x hx y hy => G.span t' x hx.1.1 y hy.1.1
    companion := fun t' x hx y hy => G.companion t' x hx.1.1 y hy.1.1
    collision := fun t' x hx y hy lab j lo hi => by
      obtain ⟨bx, by'⟩ := both t' x hx.1.1 y hy.1.1 lab j lo hi
      have hxg := compatible_iff.mp hx.2 j bx
      have hyg := compatible_iff.mp hy.2 j by'
      have eq := congrArg Fin.val (hxg.symm.trans hyg)
      have wpos := positive_width G.positive G.doubling j
      exact False.elim ((M2Signature.separated_bins wpos
        (realBin_spec (G.nonneg t' x hx.1.1) wpos) (realBin_spec (G.nonneg t' y hy.1.1) wpos)
        lo.le hi) eq) }
  have bound := retained_mass newG μ dom hM hR t 0
  simpa [A, empty] using bound

/-- Both endpoints marking every separated collision gives a fixed 3^B cost
even when the exceptional levels depend on every coordinate of the state. -/
theorem global_both_bad_bound {P N I J B : ℕ} (hP : 0 < P)
    (μ : Measure State) [IsFiniteMeasure μ] (E : Fin P → Set State)
    (bad : Fin P → State → List (Fin J)) {r M W C c K : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hW : 0 < W) (hC : 0 < C)
    (dom : μ ≤ ENNReal.ofReal M • volume)
    (G : LocalGeometry P N I J E bad (W*r)) (both : bothBad G)
    (measRet : ∀ t, MeasurableSet (retained E bad B t))
    (measBad : ∀ t j, MeasurableSet {x | j ∈ bad t x})
    (hbins : (I : ℝ) * r ≤ C) (hE : P * c ≤ ∑ t, μ.real (E t))
    (hint : ∀ t, Integrable (fun x => ((bad t x).length : ℝ)) μ)
    (hcost : (∑ t, ∫ x, ((bad t x).length : ℝ) ∂μ) ≤ P * K) :
    (c - K / (B + 1)) / (C * M * (2*W)^3 * 3^B * r^2) ≤ N := by
  apply message_bound_from_retained hP μ E bad hr hM hW hC (by positivity) _ hbins hE hint hcost
  intro t
  have bound := mass_of_color_cover μ (retained E bad B t) (measRet t) (bad t) (binColor G.h)
    (fun _ hx => hx.2) (fun g => aligned E bad B G.h g t) (fun _ => rfl)
    (aligned_measurable G.h t (measRet t) (measBad t))
    (aligned_mass G both μ dom hM.le (mul_pos hW hr).le t B)
  calc
    _ ≤ (3 : ℝ)^B * ((N : ℝ) * I * (M * (2*(W*r))^3)) := bound
    _ = _ := by ring

#print axioms compatible_iff
#print axioms compatible_count
#print axioms mass_of_color_cover
#print axioms aligned_measurable
#print axioms global_both_bad_bound
end Dec02.Assembly
