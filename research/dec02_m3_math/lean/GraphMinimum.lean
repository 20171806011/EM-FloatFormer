import GaussianGraph
import MenuMinimum

open M3Assembly M3TripleFiber M3Minimum M3GaussianGraph MeasureTheory Set
open scoped ENNReal

namespace M3GraphMinimum

noncomputable def perMessage (M σ δ : ℝ) :=
  M3Harmonic.capacity (bins σ) (area σ δ 16) (width σ δ) *
    (8*M*(gapConst 16 2)^2*σ*(σ^2)^2)

noncomputable def fourLoss {N : ℕ} (C : Code N) (σ : ℝ) (t u : Fin N → ℝ) (x : State) :=
  (loss C σ (t (C.message x)) x + loss C σ (u (C.message x)) x) +
  (loss C σ 0 x + loss C σ 1 x)

/-- No bin assignments, graphs, vertex budgets or occupied counts occur in the
hypotheses. All are formed on the Gaussian-good message fiber. -/
theorem four_loss_bound (μ : Measure State) [IsProbabilityMeasure μ]
    {M σ δ : ℝ} (hM : 0 ≤ M) (hs : 0 < σ)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (supp : ∀ᵐ x ∂μ, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    {N : ℕ} (C : Code N) (t u : Fin N → ℝ)
    (dt : ∀ i, σ ≤ u i-t i) (sep : ∀ i, 2*gapConst 16 3*σ^2 ≤ (u i-t i)*σ)
    (da : ∀ i, |(C.reader i (u i)).action-(C.reader i (t i)).action| ≤ δ)
    (hm : Measurable (fourLoss C σ t u)) (hi : Integrable (fourLoss C σ t u) μ)
    (budget : ∫ x, fourLoss C σ t u x ∂μ ≤ 27*(σ^2)^2) :
    (7/8 : ℝ) ≤ N * perMessage M σ δ := by
  let R := fourLoss C σ t u
  have nn (v : ℝ) (x : State) : 0 ≤ loss C σ v x := integral_nonneg fun _ ↦ sq_nonneg _
  have mass := retained_mass μ R hm hi
    (fun x ↦ add_nonneg (add_nonneg (nn _ _) (nn _ _)) (add_nonneg (nn _ _) (nn _ _)))
    (r := 3*σ^2) (by positivity) (budget.trans_eq (by ring))
  let G : Set State := {x | R x < 24*(3*σ^2)^2 ∧ x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1}
  have mg : (7/8:ℝ) ≤ μ.real G := by
    apply mass.trans_eq
    apply measureReal_congr
    filter_upwards [supp] with x hx
    exact ⟨fun h ↦ ⟨h,hx⟩,fun h ↦ h.1⟩
  let fiber (i : Fin N) : Set State := {x | x ∈ G ∧ C.message x = i}
  have cells (i : Fin N) : μ.real (fiber i) ≤ perMessage M σ δ := by
    apply message_graph_mass μ M hM density (C.reader i (t i)) (C.reader i (u i))
      (C.reader i 0) (C.reader i 1) σ (t i) (u i-t i) 16 δ hs (by norm_num)
      (dt i) (da i) (sep i) (fiber i) (fun x hx ↦ hx.1.2)
    intro x hx
    have mi : C.message x = i := hx.2
    have small : fourLoss C σ t u x < 24*(3*σ^2)^2 := hx.1.1
    have hcap : 24*(3*σ^2)^2 ≤ (16*σ^2)^2 := by
      have h0 : 0 ≤ (σ^2)^2 := sq_nonneg _
      calc 24*(3*σ^2)^2 = 216*(σ^2)^2 := by ring
        _ ≤ 256*(σ^2)^2 := by linarith only [h0]
        _ = (16*σ^2)^2 := by ring
    have nt := nn (t i) x
    have nu := nn (u i) x
    have nz := nn 0 x
    have nf := nn 1 x
    simp only [fourLoss,loss,mi] at small
    simp only [loss,mi] at nt nu nz nf
    rw [show t i+(u i-t i) = u i by ring]
    constructor
    · linarith only [small,hcap,nu,nz,nf]
    constructor
    · linarith only [small,hcap,nt,nz,nf]
    constructor <;> linarith only [small,hcap,nt,nu,nz,nf]
  have cov : G ⊆ ⋃ i, fiber i := fun x hx ↦ mem_iUnion.mpr ⟨C.message x,hx,rfl⟩
  apply mg.trans ((measureReal_mono cov).trans ((measureReal_iUnion_fintype_le _).trans ?_))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cells i)

/-- Freeze a shared independent seed at an average-menu plus two-endpoint
budget. The nonnegative per-query requirements in Feasible are sufficient. -/
theorem freeze (μ : Measure State) [IsProbabilityMeasure μ] {menu : Set ℝ} {σ r : ℝ}
    {n N : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∀ j, v j ∈ menu)
    (h0 : 0 ∈ menu) (h1 : 1 ∈ menu) (ok : Feasible μ menu σ r N) :
    ∃ C : Code N, Measurable C.message ∧
      (∀ t ∈ menu, Measurable (loss C σ t) ∧ Integrable (loss C σ t) μ) ∧
      (∑ j, ∫ x, loss C σ (v j) x ∂μ)/n +
        ((∫ x, loss C σ 0 x ∂μ)+(∫ x, loss C σ 1 x ∂μ)) ≤ 3*r^2 := by
  obtain ⟨Ω,_,law,_,codes,hm,_,h⟩ := ok
  let V (t : ℝ) (ω : Ω) := ∫ x, loss (codes ω) σ t x ∂μ
  have integ (t : ℝ) (ht : t ∈ menu) : Integrable (V t) law := (h t ht).2.2.1
  have budget (t : ℝ) (ht : t ∈ menu) : ∫ ω, V t ω ∂law ≤ r^2 := (h t ht).2.2.2
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (V (v j)) law :=
    fun j _ ↦ integ _ (hv j)
  have hsum : Integrable (fun ω ↦ ∑ j, V (v j) ω) law := integrable_finsetSum _ hj
  have ends : Integrable (fun ω ↦ V 0 ω + V 1 ω) law := (integ 0 h0).add (integ 1 h1)
  have all : Integrable (fun ω ↦ (∑ j, V (v j) ω)/(n:ℝ) + (V 0 ω + V 1 ω)) law :=
    (hsum.div_const (n:ℝ)).add ends
  obtain ⟨ω,hω⟩ := exists_le_integral all
  have hav : (∫ ω, (∑ j, V (v j) ω)/(n:ℝ) + (V 0 ω + V 1 ω) ∂law) ≤ 3*r^2 := by
    rw [integral_add (hsum.div_const (n:ℝ)) ends, integral_div, integral_finsetSum _ hj,
      integral_add (integ 0 h0) (integ 1 h1)]
    have hpart : (∑ j, ∫ ω, V (v j) ω ∂law) ≤ n*r^2 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ budget _ (hv j))
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have havg : (∑ j, ∫ ω, V (v j) ω ∂law)/(n:ℝ) ≤ r^2 :=
      (div_le_iff₀ hn').mpr (hpart.trans_eq (mul_comm _ _))
    linarith only [havg,budget 0 h0,budget 1 h1]
  exact ⟨codes ω, hm.comp (measurable_const.prodMk measurable_id),
    fun t ht ↦ ⟨(h t ht).1 ω,(h t ht).2.1 ω⟩, hω.trans hav⟩

/-- A graph-based minimum bound valid for every menu with both endpoints. -/
theorem endpoint_minimum (μ : Measure State) [IsProbabilityMeasure μ] {M σ : ℝ}
    (hM : 0 ≤ M) (hs : 0 < σ) (h1σ : σ ≤ 1) (small : 2*gapConst 16 3*σ^2 ≤ σ)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (supp : ∀ᵐ x ∂μ, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    {menu : Set ℝ} (hz : 0 ∈ menu) (ho : 1 ∈ menu) (attain : ∃ N, Feasible μ menu σ (σ^2) N) :
    (7/8 : ℝ) ≤ Nstar μ menu σ (σ^2) * perMessage M σ 1 := by
  have ok := Nat.sInf_mem (s := {N | Feasible μ menu σ (σ^2) N}) attain
  obtain ⟨C,_,good,hb⟩ := freeze μ (n := 1) (by decide) (fun _ ↦ 0) (fun _ ↦ hz) hz ho ok
  obtain ⟨m0,i0⟩ := good 0 hz
  obtain ⟨m1,i1⟩ := good 1 ho
  have ni : 0 ≤ ∫ x, loss C σ 0 x ∂μ := integral_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  apply four_loss_bound μ hM hs density supp C (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ by simpa using h1σ) (fun _ ↦ by simpa using small)
    (fun i ↦ abs_le.mpr ⟨by linarith [(C.reader i 1).legal.1,(C.reader i 0).legal.2],
      by linarith [(C.reader i 1).legal.2,(C.reader i 0).legal.1]⟩)
    ((m0.add m1).add (m0.add m1)) ((i0.add i1).add (i0.add i1))
  have i01 : Integrable (fun x ↦ loss C σ 0 x + loss C σ 1 x) μ := i0.add i1
  change ∫ x, (loss C σ 0 x + loss C σ 1 x) + (loss C σ 0 x + loss C σ 1 x) ∂μ ≤ 27*(σ^2)^2
  rw [integral_add i01 i01, integral_add i0 i1]
  rw [Fin.sum_univ_one, Nat.cast_one, div_one] at hb
  linarith [sq_nonneg (σ^2)]

#print axioms four_loss_bound
#print axioms freeze
#print axioms endpoint_minimum
end M3GraphMinimum
