import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

namespace ProxyMargin

structure Geometry (P : Type*) where
  d : P → P → ℝ
  zeroSelf : ∀ p, d p p = 0
  symm : ∀ p q, d p q = d q p
  nonneg : ∀ p q, 0 ≤ d p q
  triangle : ∀ p q r, d p r ≤ d p q + d q r

def Smooth {P : Type*} (G : Geometry P) (L : ℝ) (g : P → ℝ) : Prop :=
  ∀ p q, |g p - g q| ≤ L * G.d p q

def Fits {I P : Type*} (g : P → ℝ) (view : I → P) (lo hi : I → ℝ) : Prop :=
  ∀ i, lo i ≤ g (view i) ∧ g (view i) ≤ hi i

def proxyCompatible {I P : Type*} (G : Geometry P) (L : ℝ)
    (view : I → P) (lo hi : I → ℝ) : Prop :=
  ∃ g, Smooth G L g ∧ Fits g view lo hi

/-- McShane envelope of the lower endpoints, not an extrapolated true score. -/
noncomputable def env {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (lo : I → ℝ) (p : P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => lo i - L*G.d p (view i))

theorem env_each {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (lo : I → ℝ) (p : P) (i : I) :
    lo i - L*G.d p (view i) ≤ env G L view lo p := by
  unfold env
  exact Finset.le_sup' (fun j => lo j - L*G.d p (view j)) (Finset.mem_univ i)

theorem env_one_side {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (hn : 0 ≤ L) (view : I → P) (lo : I → ℝ) (p q : P) :
    env G L view lo p ≤ env G L view lo q + L*G.d p q := by
  unfold env at ⊢
  apply Finset.sup'_le
  intro i hi
  have ht := G.triangle q p (view i)
  rw [G.symm q p] at ht
  have hm := mul_le_mul_of_nonneg_left ht hn
  have hq := env_each G L view lo q i
  unfold env at hq
  linarith

theorem env_smooth {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (hn : 0 ≤ L) (view : I → P) (lo : I → ℝ) :
    Smooth G L (env G L view lo) := by
  intro p q
  apply abs_le.mpr
  have h₁ := env_one_side G L hn view lo p q
  have h₂ := env_one_side G L hn view lo q p
  rw [G.symm q p] at h₂
  constructor <;> linarith

theorem env_fits {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (lo hi : I → ℝ)
    (sep : ∀ i j, lo i-hi j ≤ L*G.d (view i) (view j)) :
    Fits (env G L view lo) view lo hi := by
  intro j
  constructor
  · have h := env_each G L view lo (view j) j
    simpa [G.zeroSelf] using h
  · unfold env
    apply Finset.sup'_le
    intro i _
    have h := sep i j
    rw [G.symm (view i) (view j)] at h
    linarith

/-- Every finite scalar interval constraint can be met iff no single
pair contradicts the independently specified proxy Lipschitz bound. -/
theorem intervals_exact {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (hn : 0 ≤ L) (view : I → P) (lo hi : I → ℝ) :
    proxyCompatible G L view lo hi ↔
      ∀ i j, lo i-hi j ≤ L*G.d (view i) (view j) := by
  constructor
  · rintro ⟨g,hg,hf⟩ i j
    have h := (le_abs_self (g (view i)-g (view j))).trans (hg (view i) (view j))
    linarith [(hf i).1,(hf j).2]
  · intro h
    exact ⟨env G L view lo,env_smooth G L hn view lo,env_fits G L view lo hi h⟩

noncomputable def gap {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (v : I → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun ij : I × I => v ij.1 - v ij.2 - L*G.d (view ij.1) (view ij.2)))

theorem gap_for_all {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (v : I → ℝ) (i j : I) :
    v i-v j-L*G.d (view i) (view j) ≤ gap G L view v := by
  unfold gap
  exact (Finset.le_sup' (fun ij : I × I => v ij.1 - v ij.2 - L*G.d (view ij.1) (view ij.2))
    (Finset.mem_univ (i,j))).trans (le_max_right _ _)

theorem gap_nonneg {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (view : I → P) (v : I → ℝ) : 0≤gap G L view v :=
  le_max_left _ _

theorem exact_uniform_error {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (hl : 0≤L) (view : I → P) (v : I → ℝ) (η : ℝ) (he : 0≤η) :
    (∃ g, Smooth G L g ∧ ∀ i, |g (view i)-v i|≤η) ↔ gap G L view v ≤ 2*η := by
  have hconv (g : P → ℝ) (i : I) :
      |g (view i)-v i|≤η ↔ v i-η≤g (view i) ∧ g (view i)≤v i+η := by
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  change (∃ g, Smooth G L g ∧ ∀ i, _) ↔ _
  simp only [hconv]
  change proxyCompatible G L view (fun i => v i-η) (fun i => v i+η) ↔ _
  rw [intervals_exact G L hl]
  constructor
  · intro h
    apply max_le (by linarith)
    apply Finset.sup'_le
    intro p _
    have hh := h p.1 p.2
    linarith
  · intro h i j
    have z := gap_for_all G L view v i j
    linarith

theorem uniform_error_attain {I P : Type*} [Fintype I] [Nonempty I] (G : Geometry P)
    (L : ℝ) (hl : 0≤L) (view : I → P) (v : I → ℝ) :
    ∃ g, Smooth G L g ∧ ∀ i, |g (view i)-v i|≤gap G L view v / 2 := by
  apply (exact_uniform_error G L hl view v _ (by linarith [gap_nonneg G L view v])).2
  linarith

theorem reject_from_calibrated_pair {P : Type*} (G : Geometry P)
    (L : ℝ) (p q : P) (x y η : ℝ)
    (h : y-x > L*G.d q p+2*η) :
    ¬∃ g, Smooth G L g ∧ |g p-x|≤η ∧ |g q-y|≤η := by
  rintro ⟨g,hl,hp,hq⟩
  have ap := abs_le.mp hp
  have aq := abs_le.mp hq
  have hg := (le_abs_self (g q-g p)).trans (hl q p)
  linarith [ap.1,ap.2,aq.1,aq.2,hg]

theorem any_reader_when_proxy_injective {X P Y : Type*} [Nonempty Y]
    (view : X → P) (hv : Function.Injective view) (f : X → Y) :
    ∃ g : P → Y, ∀ x, g (view x) = f x := by
  classical
  let g : P → Y := fun p => if h : ∃ x, view x=p then f (Classical.choose h)
    else Classical.choice ‹Nonempty Y›
  refine ⟨g, fun x => ?_⟩
  have h : ∃ z, view z=view x := ⟨x,rfl⟩
  unfold g
  simp only [dite_eq_left h]
  exact congrArg f (hv (Classical.choose_spec h))

/-- Full effective input includes prompt, context, and seed if not fixed. -/
theorem invisible_after_input_projection {X W Y : Type*} (producer : X → W)
    (reader : W → Y) (x y : X) (h : producer x = producer y) :
    reader (producer x)=reader (producer y) := congrArg reader h

noncomputable def emits (threshold x : ℝ) : Bool := decide (threshold ≤ x)

theorem raw_shift_hidden_by_threshold (a b t : ℝ) (ha : a<t) (hb : b<t) :
    emits t a = emits t b := by
  simp [emits, not_le_of_gt ha, not_le_of_gt hb]

noncomputable def line : Geometry ℝ where
  d p q := |p-q|
  zeroSelf p := by simp
  symm := abs_sub_comm
  nonneg p q := abs_nonneg (p-q)
  triangle := abs_sub_le

noncomputable def namedFoil (p : ℝ) : ℝ := -5/8+2*p
noncomputable def steepFoil (p : ℝ) : ℝ := -3/4+4*p

theorem named_is_smooth : Smooth line 2 namedFoil := by
  intro p q
  have h : namedFoil p - namedFoil q = 2*(p-q) := by unfold namedFoil; ring
  rw [h,abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rfl

theorem bounded_proxy_rejected_fine :
    ¬∃ g, Smooth line 2 g ∧ |g 0-(-3/4)|≤1/16 ∧ |g (1/8)-(-1/4)|≤1/16 := by
  apply reject_from_calibrated_pair line 2 0 (1/8) (-3/4) (-1/4) (1/16)
  norm_num [line,abs_of_nonneg]

theorem bounded_proxy_fits_at_closed_boundary :
    Smooth line 2 namedFoil ∧ |namedFoil 0-(-3/4)|≤1/8 ∧
      |namedFoil (1/8)-(-1/4)|≤1/8 := by
  exact ⟨named_is_smooth, by norm_num [namedFoil], by norm_num [namedFoil]⟩

theorem unrestricted_proxy_same_taps :
    steepFoil 0 = -3/4 ∧ steepFoil (1/8) = -1/4 := by
  norm_num [steepFoil]

theorem fixed_label_blind_in_fixture :
    emits 0 (-3/4)=emits 0 (-1/4) :=
  raw_shift_hidden_by_threshold _ _ _ (by norm_num) (by norm_num)

theorem one_nonempty_score_never_rejects {P : Type*} (G : Geometry P)
    (L : ℝ) (hL : 0≤L) (p : P) (lo hi : ℝ) (h : lo≤hi) :
    ∃ g, Smooth G L g ∧ lo≤g p ∧ g p≤hi := by
  refine ⟨fun _ => lo, ?_,le_refl _,h⟩
  intro x y
  simpa using mul_nonneg hL (G.nonneg x y)

theorem input_factors_through_proxy {X W P Y : Type*}
    (encode : X → W) (view : X → P) (render : P → W)
    (h : ∀ x, encode x=render (view x)) (host : W → Y) :
    ∃ g : P → Y, ∀ x, (host (encode x)) = g (view x) :=
  ⟨fun p => host (render p),fun x => congrArg host (h x)⟩

theorem matching_proxy_refutes_without_smoothness {X P Y : Type*}
    (view : X → P) (host : X → Y) (a b : X)
    (h : view a=view b) (hn : host a≠host b) :
    ¬∃ g : P → Y, ∀ x, host x=g (view x) := by
  rintro ⟨g,hg⟩
  exact hn ((hg a).trans ((congrArg g h).trans (hg b).symm))

theorem fine_tap_requires_at_least_slope_three (L : ℝ) (g : ℝ → ℝ)
    (hl : Smooth line L g) (a : |g 0-(-3/4)|≤1/16) (b : |g (1/8)-(-1/4)|≤1/16) :
    3≤L := by
  have hp := abs_le.mp a
  have hq := abs_le.mp b
  have h := (le_abs_self (g (1/8)-g 0)).trans (hl (1/8) 0)
  norm_num [line,abs_of_nonneg] at h
  linarith [hp.1,hp.2,hq.1,hq.2]

theorem slope_via_interval {P : Type*} (G : Geometry P) (L : ℝ) (p q : P)
    (lo hi : ℝ) (hl : 0≤L) :
    lo-hi≤L*G.d p q ↔
      (G.d p q=0 → lo≤hi) ∧
      (0<G.d p q → max 0 ((lo-hi)/G.d p q)≤L) := by
  constructor
  · intro h
    constructor
    · intro zero
      rw [zero,mul_zero] at h
      linarith
    · intro pos
      exact max_le hl ((div_le_iff₀ pos).2 h)
  · rintro ⟨h₀,hp⟩
    rcases (G.nonneg p q).eq_or_lt with e | h
    · have hh := h₀ e.symm
      rw [← e,mul_zero]
      linarith
    · exact (div_le_iff₀ h).1 ((le_max_right _ _).trans (hp h))

theorem tap_rejection_with_proxy_distance_upper {P : Type*} (G : Geometry P)
    (L : ℝ) (p q : P) (x y η dUpper : ℝ) (hL : 0≤L)
    (hd : G.d q p ≤ dUpper) (h : y-x > L*dUpper+2*η) :
    ¬∃ g, Smooth G L g ∧ |g p-x|≤η ∧ |g q-y|≤η := by
  apply reject_from_calibrated_pair G L p q x y η
  have hu := mul_le_mul_of_nonneg_left hd hL
  linarith

noncomputable def toyRender (signed : Bool) (n p : ℝ) : ℝ × ℝ × ℝ :=
  (n,3/5, if signed then (4/5)*p else |(4/5)*p|)

theorem same_proxy_typed_visibility (n : ℝ) :
    toyRender false n (-1)=toyRender false n 1 ∧
    toyRender true n (-1)≠toyRender true n 1 := by
  constructor
  · norm_num [toyRender]
  · intro h
    have h0 := congrArg (fun k : ℝ × ℝ × ℝ => k.2.2) h
    norm_num [toyRender] at h0

theorem synthetic_two_phasors_unit :
    (3/5 : ℝ)^2 + ((4/5 : ℝ)*(-1))^2=1 ∧
    (3/5 : ℝ)^2 + ((4/5 : ℝ)*1)^2=1 := by norm_num

theorem normalized_imag_preserves_sign (A p : ℝ) (hn : A≠0) :
    (A*((4/5)*p))/A=(4/5)*p := by field_simp

#print axioms env_each
#print axioms env_one_side
#print axioms env_smooth
#print axioms env_fits
#print axioms intervals_exact
#print axioms gap_for_all
#print axioms gap_nonneg
#print axioms exact_uniform_error
#print axioms uniform_error_attain
#print axioms reject_from_calibrated_pair
#print axioms any_reader_when_proxy_injective
#print axioms invisible_after_input_projection
#print axioms raw_shift_hidden_by_threshold
#print axioms named_is_smooth
#print axioms bounded_proxy_rejected_fine
#print axioms bounded_proxy_fits_at_closed_boundary
#print axioms unrestricted_proxy_same_taps
#print axioms fixed_label_blind_in_fixture
#print axioms one_nonempty_score_never_rejects
#print axioms input_factors_through_proxy
#print axioms matching_proxy_refutes_without_smoothness
#print axioms fine_tap_requires_at_least_slope_three
#print axioms slope_via_interval
#print axioms tap_rejection_with_proxy_distance_upper
#print axioms same_proxy_typed_visibility
#print axioms synthetic_two_phasors_unit
#print axioms normalized_imag_preserves_sign

end ProxyMargin
