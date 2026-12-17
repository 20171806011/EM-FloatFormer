import TripleFiber

open MeasureTheory Set
open scoped ENNReal
open M3Assembly M3TripleFiber

namespace M3GridFiber

theorem interval_gap {v w p h : ℝ} (hv : v ∈ Icc p (p+h)) (hw : w ∈ Icc p (p+h)) :
    |v-w| ≤ h := abs_le.mpr ⟨by linarith [hv.1, hw.2], by linarith [hv.2, hw.1]⟩

theorem two_times (x y : State) (t u B C : ℝ) (htu : t ≤ u)
    (ht : |label t x - label t y| ≤ B) (hu : |label u x - label u y| ≤ C) :
    (u-t)*|x.1.1-y.1.1| ≤ B+C := by
  have hd : 0 ≤ u-t := sub_nonneg.mpr htu
  apply (mul_le_mul_of_nonneg_left (target_expands _ _) hd).trans
  rw [← abs_of_nonneg hd, ← abs_mul]
  unfold label at ht hu
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  obtain ⟨hc,hd'⟩ := abs_le.mp hu
  apply abs_le.mpr
  constructor <;> linarith

private theorem switch_mean (a b : Reader) (x y : State) (σ H : ℝ)
    (hw : |mean a x - mean a y| ≤ σ) (hs : |x.1.1-y.1.1| ≤ H) :
    |mean b x - mean b y| ≤ σ + |a.action-b.action| * H := by
  rw [show mean b x - mean b y = (mean a x - mean a y) +
      (a.action-b.action)*(x.1.1-y.1.1) by unfold mean; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add hw (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

private theorem legal_gap (a b : Reader) : |a.action-b.action| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.legal.1,b.legal.2], by linarith [a.legal.2,b.legal.1]⟩

/-- Four readers at two selected queries and the endpoints. The sensor and bootstrap
conditions expose the dependence on the query separation and on the Gaussian shift D. -/
theorem rectangle_box (a b e₀ e₁ : Reader) (t u σ r H D L J p q : ℝ)
    (htu : t < u) (hσ : 0 < σ) (hr : 0 < r) (hH : 0 ≤ H) (hL : 0 < L) (hJ : 0 < J)
    (sensor : σ + |a.action-b.action| * H ≤ D*σ)
    (bootstrap : 2*gapConst L D*r ≤ (u-t)*σ) (S : Set State) (hS : S.Nonempty)
    (bin : ∀ x ∈ S, mean a x ∈ Icc p (p+σ) ∧ x.1.1 ∈ Icc q (q+H))
    (good : ∀ x ∈ S, risk a σ t x ≤ (L*r)^2 ∧ risk b σ u x ≤ (L*r)^2 ∧
      risk e₀ σ 0 x ≤ (J*r)^2 ∧ risk e₁ σ 1 x ≤ (J*r)^2) :
    ∃ w : State, S ⊆ shear a.action ⁻¹' box w (4*gapConst J 2*r) (2*gapConst J 2*r) σ := by
  obtain ⟨y,hy⟩ := hS
  refine ⟨((y.1.1-2*gapConst J 2*r,y.1.2-gapConst J 2*r),p), ?_⟩
  intro x hx
  obtain ⟨ax,bx,ex,fx⟩ := good x hx
  obtain ⟨ay,by',ey,fy⟩ := good y hy
  have hw := interval_gap (bin x hx).1 (bin y hy).1
  have hs₀ := interval_gap (bin x hx).2 (bin y hy).2
  have ga := comparison a σ r t L D hσ hr hL x y ax ay (hw.trans (by
    linarith [mul_nonneg (abs_nonneg (a.action-b.action)) hH]))
  have gb := comparison b σ r u L D hσ hr hL x y bx by'
    ((switch_mean a b x y σ H hw hs₀).trans sensor)
  have coarse : |x.1.1-y.1.1| ≤ σ := by
    apply le_of_mul_le_mul_left (a := u-t) _ (sub_pos.mpr htu)
    have z := two_times x y t u _ _ htu.le ga gb
    linarith
  have endpoints (e : Reader) : |mean e x - mean e y| ≤ 2*σ := by
    apply (switch_mean a e x y σ σ hw coarse).trans
    have h := mul_le_mul_of_nonneg_right (legal_gap a e) hσ.le
    linarith
  have gz := comparison e₀ σ r 0 J 2 hσ hr hJ x y ex ey (endpoints e₀)
  have gf := comparison e₁ σ r 1 J 2 hσ hr hJ x y fx fy (endpoints e₁)
  have fin := two_times x y 0 1 _ _ (by norm_num) gz gf
  simp only [sub_zero,one_mul] at fin
  simp only [label,zero_mul,sub_zero] at gz
  obtain ⟨zl,zu⟩ := abs_le.mp gz
  obtain ⟨sl,su⟩ := abs_le.mp fin
  change ((y.1.1-2*gapConst J 2*r ≤ x.1.1 ∧ x.1.1 ≤ y.1.1-2*gapConst J 2*r+4*gapConst J 2*r) ∧
    (y.1.2-gapConst J 2*r ≤ x.1.2 ∧ x.1.2 ≤ y.1.2-gapConst J 2*r+2*gapConst J 2*r)) ∧
    mean a x ∈ Icc p (p+σ)
  exact ⟨⟨⟨by linarith only [sl],by linarith only [su]⟩,
    ⟨by linarith only [zl],by linarith only [zu]⟩⟩, (bin x hx).1⟩

theorem rectangle_mass (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (a b e₀ e₁ : Reader) (t u σ r H D L J p q : ℝ)
    (htu : t < u) (hσ : 0 < σ) (hr : 0 < r) (hH : 0 ≤ H) (hL : 0 < L) (hJ : 0 < J)
    (sensor : σ + |a.action-b.action| * H ≤ D*σ)
    (bootstrap : 2*gapConst L D*r ≤ (u-t)*σ) (S : Set State)
    (bin : ∀ x ∈ S, mean a x ∈ Icc p (p+σ) ∧ x.1.1 ∈ Icc q (q+H))
    (good : ∀ x ∈ S, risk a σ t x ≤ (L*r)^2 ∧ risk b σ u x ≤ (L*r)^2 ∧
      risk e₀ σ 0 x ≤ (J*r)^2 ∧ risk e₁ σ 1 x ≤ (J*r)^2) :
    μ.real S ≤ 8*M*(gapConst J 2)^2*σ*r^2 := by
  have hgap : 0 < gapConst J 2 := by unfold gapConst; positivity
  rcases S.eq_empty_or_nonempty with he | he
  · rw [he, measureReal_empty]
    positivity
  obtain ⟨w,hs⟩ := rectangle_box a b e₀ e₁ t u σ r H D L J p q htu hσ hr hH hL hJ
    sensor bootstrap S he bin good
  apply (measureReal_mono hs).trans
  apply (shear_box_mass μ M hM density a.action w (h := 4*gapConst J 2*r) (k := 2*gapConst J 2*r)
    (w := σ) (by positivity) (by positivity) hσ.le).trans
  exact le_of_eq (by ring)

/-- A retained source event of mass ρ, with a potentially different pair of query times
and actions on each message. An almost-everywhere assignment to occupied rectangles
and the curvature count are the remaining geometric inputs. -/
theorem grid_reader_lower (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 < M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    {N : ℕ} (msg : State → Fin N) (a b e₀ e₁ : Fin N → Reader) (t u : Fin N → ℝ)
    (σ r H D L J C ρ : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hH : 0 < H) (hL : 0 < L)
    (hJ : 0 < J) (hC : 0 < C) (htu : ∀ i, t i < u i)
    (sensor : ∀ i, σ + |(a i).action-(b i).action| * H ≤ D*σ)
    (bootstrap : ∀ i, 2*gapConst L D*r ≤ (u i-t i)*σ)
    (S : Set State) (mass : ρ ≤ μ.real S)
    (good : ∀ x ∈ S, risk (a (msg x)) σ (t (msg x)) x ≤ (L*r)^2 ∧
      risk (b (msg x)) σ (u (msg x)) x ≤ (L*r)^2 ∧
      risk (e₀ (msg x)) σ 0 x ≤ (J*r)^2 ∧ risk (e₁ (msg x)) σ 1 x ≤ (J*r)^2)
    (count : Fin N → ℕ) (p q : (i : Fin N) → Fin (count i) → ℝ)
    (assigned : ∀ᵐ x ∂μ, x ∈ S → ∃ j : Fin (count (msg x)),
      mean (a (msg x)) x ∈ Icc (p (msg x) j) (p (msg x) j+σ) ∧
      x.1.1 ∈ Icc (q (msg x) j) (q (msg x) j+H))
    (occupied : ∀ i, (count i : ℝ) ≤ C/(σ*Real.sqrt H)) :
    ρ * Real.sqrt H / (C*M*(4*gapConst J 2*r)*(2*gapConst J 2*r)) ≤ N := by
  classical
  let fiber (i : Fin N) (j : Fin (count i)) : Set State := {x | x ∈ S ∧ msg x = i ∧
    mean (a i) x ∈ Icc (p i j) (p i j+σ) ∧ x.1.1 ∈ Icc (q i j) (q i j+H)}
  have cell (i : Fin N) (j : Fin (count i)) : ∃ w : State, fiber i j ⊆ shear (a i).action ⁻¹'
      box w (4*gapConst J 2*r) (2*gapConst J 2*r) σ := by
    rcases (fiber i j).eq_empty_or_nonempty with he | he
    · exact ⟨0, he ▸ Set.empty_subset _⟩
    apply rectangle_box (a i) (b i) (e₀ i) (e₁ i) (t i) (u i) σ r H D L J
      (p i j) (q i j) (htu i) hσ hr hH.le hL hJ (sensor i) (bootstrap i) _ he
    · exact fun _ hx ↦ hx.2.2
    intro x hx
    have h := good x hx.1
    rwa [hx.2.1] at h
  choose w hbox using cell
  let covered : Set State := ⋃ i, ⋃ j, shear (a i).action ⁻¹'
    box (w i j) (4*gapConst J 2*r) (2*gapConst J 2*r) σ
  have hcover : ∀ᵐ x ∂μ, x ∈ S → x ∈ covered := by
    filter_upwards [assigned] with x ha
    intro hx
    obtain ⟨j,jh⟩ := ha hx
    exact Set.mem_iUnion.mpr ⟨msg x, Set.mem_iUnion.mpr ⟨j,hbox (msg x) j ⟨hx,rfl,jh⟩⟩⟩
  have hm : μ.real (S ∩ covered) = μ.real S := by
    apply measureReal_congr
    filter_upwards [hcover] with x hx
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,hx h⟩⟩
  have hgap : 0 < gapConst J 2 := by unfold gapConst; positivity
  apply grid_lower μ M (4*gapConst J 2*r) (2*gapConst J 2*r) σ H C ρ hM.le
    (by positivity) (by positivity) hσ hH hC hM density count (fun i ↦ (a i).action) w
    (S := S ∩ covered) (by rwa [hm]) Set.inter_subset_right occupied

/-- Normalize the two selected-query and two endpoint losses to their respective
RMS budgets. Integrating this score permits the pairs to vary with the message. -/
noncomputable def score {N : ℕ} (msg : State → Fin N) (a b e₀ e₁ : Fin N → Reader)
    (t u : Fin N → ℝ) (σ r L J : ℝ) (x : State) : ℝ :=
  (risk (a (msg x)) σ (t (msg x)) x + risk (b (msg x)) σ (u (msg x)) x)/(L*r)^2 +
  (risk (e₀ (msg x)) σ 0 x + risk (e₁ (msg x)) σ 1 x)/(J*r)^2

/-- Markov mass and the endpoint-resolved boxes use the same actual Gaussian risks.
Slot assignments need only hold almost everywhere on the retained source states. -/
theorem grid_markov_lower (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 < M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    {N : ℕ} (msg : State → Fin N) (a b e₀ e₁ : Fin N → Reader) (t u : Fin N → ℝ)
    (σ r H D L J C ρ : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hH : 0 < H) (hL : 0 < L)
    (hJ : 0 < J) (hC : 0 < C) (htu : ∀ i, t i < u i)
    (sensor : ∀ i, σ + |(a i).action-(b i).action| * H ≤ D*σ)
    (bootstrap : ∀ i, 2*gapConst L D*r ≤ (u i-t i)*σ)
    (hm : Measurable (score msg a b e₀ e₁ t u σ r L J))
    (hi : Integrable (score msg a b e₀ e₁ t u σ r L J) μ)
    (budget : ∫ x, score msg a b e₀ e₁ t u σ r L J x ∂μ ≤ 1-ρ)
    (count : Fin N → ℕ) (p q : (i : Fin N) → Fin (count i) → ℝ)
    (assigned : ∀ᵐ x ∂μ, score msg a b e₀ e₁ t u σ r L J x < 1 → ∃ j : Fin (count (msg x)),
      mean (a (msg x)) x ∈ Icc (p (msg x) j) (p (msg x) j+σ) ∧
      x.1.1 ∈ Icc (q (msg x) j) (q (msg x) j+H))
    (occupied : ∀ i, (count i : ℝ) ≤ C/(σ*Real.sqrt H)) :
    ρ * Real.sqrt H / (C*M*(4*gapConst J 2*r)*(2*gapConst J 2*r)) ≤ N := by
  let f := score msg a b e₀ e₁ t u σ r L J
  let S := {x | f x < 1}
  have nn (c : Reader) (v : ℝ) (x : State) : 0 ≤ risk c σ v x :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  have pnon (x : State) : 0 ≤
      (risk (a (msg x)) σ (t (msg x)) x + risk (b (msg x)) σ (u (msg x)) x)/(L*r)^2 :=
    div_nonneg (add_nonneg (nn _ _ _) (nn _ _ _)) (sq_nonneg _)
  have enon (x : State) : 0 ≤
      (risk (e₀ (msg x)) σ 0 x + risk (e₁ (msg x)) σ 1 x)/(J*r)^2 :=
    div_nonneg (add_nonneg (nn _ _ _) (nn _ _ _)) (sq_nonneg _)
  have fpos (x : State) : 0 ≤ f x := add_nonneg (pnon x) (enon x)
  have bad := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fpos) hi 1).trans budget
  have mass : ρ ≤ μ.real S := by
    have hs : S = {x | 1 ≤ f x}ᶜ := by ext x; simp [S]
    rw [hs,probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)]
    linarith
  apply grid_reader_lower μ M hM density msg a b e₀ e₁ t u σ r H D L J C ρ hσ hr hH hL hJ hC
    htu sensor bootstrap S mass _ count p q assigned occupied
  intro x hx
  have small : (risk (a (msg x)) σ (t (msg x)) x + risk (b (msg x)) σ (u (msg x)) x)/(L*r)^2 +
      (risk (e₀ (msg x)) σ 0 x + risk (e₁ (msg x)) σ 1 x)/(J*r)^2 < 1 := hx
  have hp : 0 < (L*r)^2 := by positivity
  have he : 0 < (J*r)^2 := by positivity
  have pcap : risk (a (msg x)) σ (t (msg x)) x + risk (b (msg x)) σ (u (msg x)) x ≤ (L*r)^2 :=
    (div_le_one hp).mp ((le_add_of_nonneg_right (enon x)).trans small.le)
  have ecap : risk (e₀ (msg x)) σ 0 x + risk (e₁ (msg x)) σ 1 x ≤ (J*r)^2 :=
    (div_le_one he).mp ((le_add_of_nonneg_left (pnon x)).trans small.le)
  exact ⟨by linarith only [pcap,nn (b (msg x)) (u (msg x)) x],
    by linarith only [pcap,nn (a (msg x)) (t (msg x)) x],
    by linarith only [ecap,nn (e₁ (msg x)) 1 x],
    by linarith only [ecap,nn (e₀ (msg x)) 0 x]⟩

#print axioms grid_markov_lower
#print axioms interval_gap
#print axioms two_times
#print axioms rectangle_box
#print axioms rectangle_mass
#print axioms grid_reader_lower

end M3GridFiber
