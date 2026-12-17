import TwoUniformRates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TraceVolume

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

open MeasureTheory
open scoped ENNReal

def eventCube (v : Fin p → ℝ) (k : ℕ) := Set.Icc (fun i => v i-pix k^2/2)
  (fun i => v i+pix k^2/2)

theorem event_volume (v : Fin p → ℝ) (k : ℕ) :
    volume (eventCube v k)=ENNReal.ofReal ((pix k^2)^p) := by
  rw [eventCube,Real.volume_Icc_pi,ENNReal.ofReal_pow (sq_nonneg _) p]
  have hh (i : Fin p) : v i+pix k^2/2-(v i-pix k^2/2)=pix k^2 := by ring
  simp only [hh,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem trace_volume (S : Finset (Fin p → ℝ)) (k : ℕ) :
    volume (traceOpen S k)≤ENNReal.ofReal (S.card*(pix k^2)^p) := by
  have hh : traceOpen S k⊆⋃ v∈S,eventCube v k := by
    intro u hu
    obtain ⟨v,hv,he⟩ := trace_inside.mp hu
    refine Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,?_,?_⟩⟩
    · intro i
      change v i-pix k^2/2≤u i
      linarith only [abs_lt.mp (he i),sq_nonneg (pix k)]
    intro i
    change u i≤v i+pix k^2/2
    linarith only [abs_lt.mp (he i),sq_nonneg (pix k)]
  apply (measure_mono hh).trans
  apply (measure_biUnion_finset_le _ _).trans
  simp only [event_volume,Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) S.card),ENNReal.ofReal_natCast,le_refl]

theorem volume_weight {S : Finset (Fin p → ℝ)}
    (hs : S.card*packWeight k≤meshCount k^p) :
    volume (traceOpen S k)≤ENNReal.ofReal (1/(packWeight k:ℝ)) := by
  apply (trace_volume _ _).trans
  have hp : 0<(packWeight k:ℝ) := by unfold packWeight;positivity
  have hh : (S.card:ℝ)*packWeight k≤(meshCount k:ℝ)^p := by exact_mod_cast hs
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hp,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(pix k^2)^p)).trans
  rw [←mul_pow,mesh_unit,one_pow]

theorem volume_all {S : ℕ → Finset (Fin p → ℝ)}
    (hs : ∀ k,(S k).card*packWeight k≤meshCount k^p) :
    ∑' k,volume (traceOpen (S k) k)≤1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  rintro (_|N)
  · simp
  refine le_trans (Finset.sum_le_sum (fun k _ => volume_weight (hs k))) ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (fraction_sum _ zero_lt_one N).le

end TraceVolume

section TypicalRates

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}
variable {u v : Fin (n-1) → ℝ} {a₀ : Facing J}

open MeasureTheory
open scoped ENNReal

def eventuallyHard (n : ℕ) (u : Fin (n-1) → ℝ) :=
  ∀ᶠ k : ℕ in atTop,∀ m,tubeCompatible n k m u → ¬tooCheap n k m

theorem typical_bound (hn : 2≤n) :
    ∀ᵐ u ∂volume,eventuallyHard n u := by
  choose S hs h using cheap_covered hn
  exact (ae_eventually_notMem ((volume_all hs).trans_lt ENNReal.one_lt_top).ne).mono
    (fun u hu => hu.mono (fun k hk m ht hm => hk (h k m u hm ht)))

theorem eventual_lower {R : ℝ} {w : ℕ → ℕ} (hr : R<streamSlope n)
    (h : ∀ᶠ k : ℕ in atTop,streamSlope n*k<w k+streamLoss n k) :
    ∀ᶠ k : ℕ in atTop,R<perUnit w id k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let g := fun k => if N≤k then w k else streamSlope n*k+1
  have he (k : ℕ) : streamSlope n*k<g k+streamLoss n k := by
    unfold g
    split
    · exact hN _ (by assumption)
    omega
  exact ((stream_from_below hr he).and (eventually_ge_atTop N)).mono
    (fun k hk => by simpa only [perUnit,g,ite_eq_left hk.2] using hk.1)

theorem typical_limit (hn : 2≤n) (a : Facing J) (hb : Function.Surjective s)
    (he : inSettings u) (ht : eventuallyHard n u)
    (hk : Fintype.card K=n+1) (hu : 2*(n+1)≤Fintype.card U) :
    Tendsto (perUnit (settingNames hn a s K U u) id) atTop (𝓝 (streamSlope n:ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    refine eventual_lower hr (ht.mono (fun k h => ?_))
    have hh := slope_error hn (h _ (tubeCompatible_of_fits hb hk
      (price_attains hn a s he hk.ge hu k)))
    rwa [Fintype.card_fin] at hh
  intro r hr
  obtain ⟨B,hB⟩ := uniform_names (J:=J) (I:=I) hn
  exact rate_from_above (q:=streamSlope n) (J:=B) terminal_grows
    (by decide : 0<1) (by simpa using hr) (by simpa using hB a s K U hk.ge hu u he)

theorem streaming_ae (hn : 2≤n) :
    ∀ᵐ u ∂volume, inSettings u → ∀ (a : Facing J) (s : I → Bool)
      (K U : Type) [Fintype K] [Fintype U], Function.Surjective s →
      Fintype.card K=n+1 → 2*(n+1)≤Fintype.card U →
      Tendsto (perUnit (settingNames hn a s K U u) id) atTop (𝓝 (streamSlope n:ℝ)) :=
  (typical_bound hn).mono (fun _ ht he a _ _ _ _ _ hb hk hu =>
    typical_limit hn a hb he ht hk hu)

end TypicalRates

end Feedback

#print axioms Feedback.event_volume
#print axioms Feedback.trace_volume
#print axioms Feedback.volume_weight
#print axioms Feedback.volume_all
#print axioms Feedback.typical_bound
#print axioms Feedback.eventual_lower
#print axioms Feedback.typical_limit
#print axioms Feedback.streaming_ae
