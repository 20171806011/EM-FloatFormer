import GaussianRectangle
import GridFiber
import HarmonicGraph

open MeasureTheory Set M3Assembly M3TripleFiber M3GaussianRectangle
open scoped ENNReal

namespace M3GaussianGraph

noncomputable def bins (σ : ℝ) := ⌈2/σ⌉₊+1
def left (σ : ℝ) (i : ℕ) : ℝ := i*σ-1
noncomputable def mid (σ : ℝ) (i : ℕ) : ℝ := left σ i+σ/2

private theorem choose_bin (b : Reader) (x : State) {σ : ℝ} (hs : 0 < σ)
    (sb : x.1.1 ∈ Icc (0:ℝ) 1) (vb : x.2 ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin (bins σ), |mid σ i - mean b x| ≤ σ/2 := by
  let y := mean b x+1
  have hy : 0 ≤ y := by
    dsimp [y,mean]; nlinarith [mul_le_mul b.legal.2 sb.2 sb.1 (by norm_num : (0:ℝ) ≤ 1), vb.1]
  have hy' : y ≤ 2 := by dsimp [y,mean]; linarith [mul_nonneg b.legal.1 sb.1,vb.2]
  let i := ⌊y/σ⌋₊
  have hi : i ≤ ⌈2/σ⌉₊ := (Nat.floor_le_floor (div_le_div_of_nonneg_right hy' hs.le)).trans
    (Nat.floor_le_ceil _)
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩, ?_⟩
  have lo := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hy hs.le))
  have up := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/σ))
  change |(i:ℝ)*σ-1+σ/2-mean b x| ≤ σ/2
  dsimp only [i,y] at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem cast_dist (i j : ℕ) : (Nat.dist i j : ℝ) = |(i:ℝ)-j| := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem mid_dist (σ : ℝ) (hσ : 0 ≤ σ) (i j : ℕ) :
    |mid σ i - mid σ j| = Nat.dist i j * σ := by
  rw [show mid σ i - mid σ j = ((i:ℝ)-j)*σ by unfold mid left; ring,
    abs_mul, abs_of_nonneg hσ, cast_dist]

private theorem strip {a b : Reader} {σ t τ L : ℝ} {i j : ℕ}
    (hs : 0 < σ) (w : Witness a b σ t τ L (mid σ i) (mid σ j)) :
    (Nat.dist i j : ℝ)*σ ≤ σ + |b.action-a.action| := by
  rw [← mid_dist σ hs.le]
  have hmean : |mean a w.x - mean b w.x| ≤ |b.action-a.action| := by
    rw [show mean a w.x - mean b w.x = (b.action-a.action)*w.x.1.1 by unfold mean; ring,
      abs_mul, abs_of_nonneg w.lower]
    simpa using mul_le_mul_of_nonneg_left w.upper (abs_nonneg (b.action-a.action))
  have h1 := abs_sub_le (mid σ i) (mean a w.x) (mid σ j)
  have h2 := abs_sub_le (mean a w.x) (mean b w.x) (mid σ j)
  have h3 : |mean b w.x-mid σ j| ≤ σ/2 := by rw [abs_sub_comm]; exact w.bin₁
  linarith [w.bin₀]

noncomputable def width (σ δ : ℝ) := ⌈(σ+δ)/σ⌉₊
noncomputable def area (σ δ L : ℝ) := max 16 ⌈4*errorSlope L*δ/(Real.exp (-1)*σ)⌉₊

/-- A single message fiber. The selected pair, its endpoint risks, the source
support and the Gaussian scale determine all the graph and bin capacities. -/
theorem message_graph_mass (μ : Measure State) [IsProbabilityMeasure μ]
    (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (a b z f : Reader) (σ t τ L δ : ℝ) (hs : 0 < σ) (hL : 0 < L)
    (hτ : σ ≤ τ) (hd : |b.action-a.action| ≤ δ)
    (bootstrap : 2*gapConst L 3*σ^2 ≤ τ*σ)
    (S : Set State) (support : ∀ x ∈ S, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    (good : ∀ x ∈ S, risk a σ t x ≤ (L*σ^2)^2 ∧ risk b σ (t+τ) x ≤ (L*σ^2)^2 ∧
      risk z σ 0 x ≤ (L*σ^2)^2 ∧ risk f σ 1 x ≤ (L*σ^2)^2) :
    μ.real S ≤ M3Harmonic.capacity (bins σ) (area σ δ L) (width σ δ) *
      (8*M*(gapConst L 2)^2*σ*(σ^2)^2) := by
  classical
  let B := bins σ
  let cell (i j : ℕ) : Set State := {x | x ∈ S ∧ |mid σ i-mean a x| ≤ σ/2 ∧ |mid σ j-mean b x| ≤ σ/2}
  let e := fun i j ↦ decide (Set.Nonempty (cell i j))
  have witness (i j : ℕ) (h : e i j = true) : Nonempty (Witness a b σ t τ L (mid σ i) (mid σ j)) := by
    obtain ⟨x,hx⟩ := of_decide_eq_true h
    obtain ⟨sa,_⟩ := support x hx.1
    exact ⟨⟨x,sa.1,sa.2,hx.2.1,hx.2.2,(good x hx.1).1,(good x hx.1).2.1⟩⟩
  have band (i j : ℕ) (he : e i j = true) : Nat.dist i j ≤ width σ δ := by
    obtain ⟨w⟩ := witness i j he
    have hd' := strip hs w
    unfold width
    exact_mod_cast ((le_div_iff₀ hs).mpr (hd'.trans (add_le_add le_rfl hd))).trans (Nat.le_ceil _)
  have rect (i k j l : ℕ) (v : e i j = true) (v' : e k j = true)
      (u : e i l = true) (u' : e k l = true) : Nat.dist i k * Nat.dist j l ≤ area σ δ L := by
    obtain ⟨p⟩ := witness _ _ v
    obtain ⟨p'⟩ := witness _ _ v'
    obtain ⟨q⟩ := witness _ _ u
    obtain ⟨q'⟩ := witness _ _ u'
    by_cases small : |b.action-a.action| ≤ σ
    · have localGap {m n : ℕ} (w : Witness a b σ t τ L (mid σ m) (mid σ n)) :
          Nat.dist m n ≤ 2 := by
        have h : (Nat.dist m n : ℝ) ≤ 2 := by
          apply le_of_mul_le_mul_right (a := σ) _ hs
          linarith [strip hs w]
        exact_mod_cast h
      have ri := Nat.dist.triangle_inequality i j k
      have ci := Nat.dist.triangle_inequality j i l
      have ir := localGap p
      have kr := localGap p'
      have il := localGap q
      rw [Nat.dist_comm j k] at ri
      rw [Nat.dist_comm j i] at ci
      exact (Nat.mul_le_mul (by omega : Nat.dist i k ≤ 4) (by omega : Nat.dist j l ≤ 4)).trans
        (le_max_left _ _)
    have vcap := side_product a b σ t τ L (mid σ i) (mid σ k) (mid σ j) (mid σ l)
      hs hL hτ (lt_of_not_ge small) p p' q q'
    rw [mid_dist σ hs.le,mid_dist σ hs.le,Nat.dist_comm k i] at vcap
    have non : 0 ≤ 4*errorSlope L*σ := by unfold errorSlope; positivity
    have bound := vcap.trans (mul_le_mul_of_nonneg_left hd non)
    have h : (Nat.dist i k : ℝ)*Nat.dist j l ≤ 4*errorSlope L*δ/(Real.exp (-1)*σ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      apply le_of_mul_le_mul_right (a := σ) _ hs
      calc
        ((Nat.dist i k : ℝ) * Nat.dist j l) * (Real.exp (-1) * σ) * σ
            = Real.exp (-1) * (Nat.dist i k * σ) * (Nat.dist j l * σ) := by ring
        _ ≤ 4 * errorSlope L * σ * δ := bound
        _ = 4 * errorSlope L * δ * σ := by ring
    exact (show Nat.dist i k * Nat.dist j l ≤ ⌈4*errorSlope L*δ/(Real.exp (-1)*σ)⌉₊ by
      exact_mod_cast h.trans (Nat.le_ceil _)).trans (le_max_right _ _)
  have cap := M3Harmonic.edges_le_capacity B (area σ δ L) (width σ δ) e
    (fun i _ j _ ↦ band i j) (fun i _ k _ j _ l _ ↦ rect i k j l)
  let c := 8*M*(gapConst L 2)^2*σ*(σ^2)^2
  have unit (i j : ℕ) : μ.real (cell i j) ≤ (M3Harmonic.hit e i j : ℝ)*c := by
    by_cases occupied : (cell i j).Nonempty
    · obtain ⟨y,hy⟩ := occupied
      have hit : e i j = true := decide_eq_true ⟨y,hy⟩
      simp only [M3Harmonic.hit,hit,ite_true,Nat.cast_one,one_mul]
      apply M3GridFiber.rectangle_mass μ M hM density a b z f t (t+τ) σ (σ^2) (2*σ) 3 L L
        (left σ i) (y.1.1-σ) (by linarith) hs (by positivity) (by positivity) hL hL
      · have d : |a.action-b.action| ≤ 1 := abs_le.mpr
          ⟨by linarith [a.legal.1,b.legal.2], by linarith [a.legal.2,b.legal.1]⟩
        nlinarith [mul_le_mul_of_nonneg_right d hs.le]
      · rw [add_sub_cancel_left]
        exact bootstrap
      · intro x hx
        have win {v p : ℝ} (H : |p+σ/2-v| ≤ σ/2) : v ∈ Icc p (p+σ) :=
          ⟨by linarith [(abs_le.mp H).2],by linarith [(abs_le.mp H).1]⟩
        have h₀ := M3GridFiber.interval_gap (win (p := left σ i) hx.2.1) (win hy.2.1)
        have h₁ := M3GridFiber.interval_gap (win (p := left σ j) hx.2.2) (win hy.2.2)
        have ga := comparison a σ (σ^2) t L 3 hs (by positivity) hL x y
          (good x hx.1).1 (good y hy.1).1 (by linarith only [h₀,hs])
        have gb := comparison b σ (σ^2) (t+τ) L 3 hs (by positivity) hL x y
          (good x hx.1).2.1 (good y hy.1).2.1 (by linarith only [h₁,hs])
        have diff := M3GridFiber.two_times x y t (t+τ) _ _ (by linarith) ga gb
        rw [add_sub_cancel_left] at diff
        have span : |x.1.1-y.1.1| ≤ σ := by
          apply le_of_mul_le_mul_left (a := τ) _ (hs.trans_le hτ)
          linarith only [diff,bootstrap]
        exact ⟨win hx.2.1, by constructor <;> linarith [(abs_le.mp span).1,(abs_le.mp span).2]⟩
      · exact fun x hx ↦ good x hx.1
    · have emp := Set.not_nonempty_iff_eq_empty.mp occupied
      have hz : e i j = false := decide_eq_false occupied
      simp [emp,M3Harmonic.hit,hz]
  have cover : S ⊆ ⋃ j : Fin B, ⋃ i : Fin B, cell i j := by
    intro x hx
    obtain ⟨i,hi⟩ := choose_bin a x hs (support x hx).1 (support x hx).2
    obtain ⟨j,hj⟩ := choose_bin b x hs (support x hx).1 (support x hx).2
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,hx,hi,hj⟩⟩
  apply (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ j : Fin B, ∑ i : Fin B, (M3Harmonic.hit e i j : ℝ)*c :=
      Finset.sum_le_sum fun j _ ↦ (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun i _ ↦ unit i j)
    _ = (M3Harmonic.edges B e : ℝ)*c := by
      simp only [M3Harmonic.edges, M3Harmonic.column, Nat.cast_sum, Finset.sum_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∑ i : Fin B, (M3Harmonic.hit e i j : ℝ) * c) B]
      apply Finset.sum_congr rfl
      intro j _
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (M3Harmonic.hit e i j : ℝ) * c) B
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (by dsimp [c]; positivity)

#print axioms message_graph_mass
end M3GaussianGraph
