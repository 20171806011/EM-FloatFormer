import SuffixFrontier

/-!
A constrained storage channel. Input labels are the hub (none) or a satellite
(some j). A satellite must write slot j. The hub can use any slot according
to a fresh lottery. A shared, independent seed Z can be read on both sides.
Given seed and slot, the decoder is a single stochastic law over all inputs.
-/

noncomputable section
open Finset
namespace SharedSuffix

variable {J Z : Type} [Fintype J] [Fintype Z]

structure Star (J Z : Type) [Fintype J] [Fintype Z] where
  seed : Law Z
  write : Z → Law J
  read : Z → J → Law (Option J)

def hub (P : Star J Z) : ℝ :=
  mean P.seed fun z => mean (P.write z) fun j => (P.read z j).weight none

def satellite (P : Star J Z) (j : J) : ℝ :=
  mean P.seed fun z => (P.read z j).weight (some j)

def achieves (P : Star J Z) (c : ℝ) (d : J → ℝ) : Prop :=
  c ≤ hub P ∧ ∀ j, d j ≤ satellite P j

theorem mean_const (p : Law Z) (x : ℝ) : mean p (fun _ => x) = x := by
  unfold mean
  rw [← sum_mul,p.unit,one_mul]

omit [Fintype J] in
theorem mean_swap (p : Law Z) (U : Finset J) (f : Z → J → ℝ) :
    mean p (fun z => ∑ j ∈ U, f z j) = ∑ j ∈ U, mean p (fun z => f z j) := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]

theorem mean_sub (p : Law Z) (f : Z → ℝ) :
    mean p (fun z => 1-f z) = 1 - mean p f := by
  unfold mean
  simp_rw [mul_sub,mul_one,sum_sub_distrib,p.unit]

theorem law_le_one (p : Law Z) (z : Z) : p.weight z ≤ 1 :=
  (single_le_sum (f := p.weight) (fun i _ => p.nn i) (mem_univ z)).trans_eq p.unit

theorem pair_cap (p : Law (Option J)) (j : J) :
    p.weight none ≤ 1 - p.weight (some j) := by
  have h := p.unit
  rw [Fintype.sum_option] at h
  have hu : p.weight (some j) ≤ ∑ k, p.weight (some k) :=
    single_le_sum (f := fun k => p.weight (some k)) (fun k _ => p.nn _) (mem_univ j)
  linarith

-- One preferred hub slot per seed, not one per true satellite.
theorem seed_subset (P : Star J Z) (c : ℝ) (d : J → ℝ) (h : achieves P c d) (B : Finset Z) :
    ∃ U : Finset J, U.card ≤ B.card ∧
      (∑ z ∈ B, P.seed.weight z) ≤ 1 - c + ∑ j ∈ U, (1-d j) := by
  classical
  obtain ⟨z₀,_⟩ := supported P.seed
  obtain ⟨j₀,_⟩ := supported (P.write z₀)
  have ne : (univ : Finset J).Nonempty := ⟨j₀,mem_univ _⟩
  choose j hj using fun z => univ.exists_max_image
    (fun i => (P.read z i).weight none) ne
  let U := B.image j
  refine ⟨U,card_image_le,?_⟩
  let v := fun z => mean (P.write z) (fun i => (P.read z i).weight none)
  have hv (z : Z) : v z ≤ 1 :=
    (mean_mono (P.write z) _ (fun _ => 1) fun i _ => law_le_one _ _).trans_eq (mean_const _ _)
  have hslot (z : Z) (hz : z ∈ B) :
      mean (P.write z) (fun i => (P.read z i).weight none) ≤
        ∑ i ∈ U, (1-(P.read z i).weight (some i)) := by
    calc
      _ ≤ mean (P.write z) (fun _ => (P.read z (j z)).weight none) :=
          mean_mono _ _ _ fun i _ => (hj z).2 i (mem_univ i)
      _ = _ := mean_const _ _
      _ ≤ 1 - (P.read z (j z)).weight (some (j z)) := pair_cap _ _
      _ ≤ _ := single_le_sum (f := fun i => 1-(P.read z i).weight (some i))
         (fun i _ => sub_nonneg.mpr (law_le_one _ _)) (mem_image_of_mem j hz)
  have hb : (∑ z ∈ B, P.seed.weight z * v z) ≤ ∑ i ∈ U, (1-d i) := by
    refine (sum_le_sum (s := B) fun z hz => mul_le_mul_of_nonneg_left (hslot z hz)
        (P.seed.nn z)).trans ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have hq (z : Z) : 0 ≤ P.seed.weight z * (1-(P.read z i).weight (some i)) :=
      mul_nonneg (P.seed.nn z) (sub_nonneg.mpr (law_le_one _ _))
    refine (sum_le_univ_sum_of_nonneg hq).trans ?_
    change mean P.seed (fun z => 1-(P.read z i).weight (some i)) ≤ 1-d i
    rw [mean_sub]
    exact sub_le_sub_left (h.2 i) 1
  have hr : (∑ z ∈ B, P.seed.weight z * (1-v z)) ≤ 1-c := by
    refine (sum_le_univ_sum_of_nonneg
      (fun z => mul_nonneg (P.seed.nn z) (sub_nonneg.mpr (hv z)))).trans ?_
    change mean P.seed (fun z => 1-v z) ≤ 1-c
    rw [mean_sub]
    exact sub_le_sub_left h.1 1
  simp_rw [mul_sub,mul_one,sum_sub_distrib] at hr
  linarith

theorem seed_converse (P : Star J Z) (c : ℝ) (d : J → ℝ) (h : achieves P c d) :
    ∃ U : Finset J, U.card ≤ Fintype.card Z ∧ c ≤ ∑ j ∈ U, (1-d j) := by
  obtain ⟨U,hu,hb⟩ := seed_subset P c d h univ
  rw [P.seed.unit] at hb
  exact ⟨U, hu.trans_eq card_univ, by linarith⟩

variable [DecidableEq J]

def twoWay (j : J) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law (Option J) where
  weight b := if b = none then p else if b = some j then 1-p else 0
  nn b := by
    split
    · exact hp
    split
    · exact sub_nonneg.mpr hu
    exact le_rfl
  unit := by
    rw [Fintype.sum_option]
    simp

def funded (U : Finset J) (d : J → ℝ) (hd : ∀ j, d j ≤ 1)
    (hf : 0 < ∑ j ∈ U, (1-d j)) : Law U where
  weight z := (1-d z.val) / (∑ j ∈ U, (1-d j))
  nn z := div_nonneg (sub_nonneg.mpr (hd z.val)) hf.le
  unit := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← Finset.sum_coe_sort U (fun j => 1-d j)]
    have hp : 0 < ∑ j : U, (1-d j.val) := by
      rw [Finset.sum_coe_sort U (fun j => 1-d j)]
      exact hf
    exact mul_inv_cancel₀ hp.ne'

def buildStar (U : Finset J) (c : ℝ) (d : J → ℝ) (h0 : 0 < c)
    (hc : c ≤ 1) (hd : ∀ j, d j ≤ 1)
    (hU : c ≤ ∑ j ∈ U, (1-d j)) : Star J U where
  seed := funded U d hd (h0.trans_le hU)
  write z := point z.val
  read z j := twoWay j (if z.val = j then c else 0)
    (by split; exact h0.le; exact le_rfl) (by split; exact hc; norm_num)

theorem seed_construction (U : Finset J) (c : ℝ) (d : J → ℝ) (h0 : 0 < c)
    (hc : c ≤ 1) (hd : ∀ j, d j ≤ 1)
    (hU : c ≤ ∑ j ∈ U, (1-d j)) :
    achieves (buildStar U c d h0 hc hd hU) c d := by
  let P := buildStar U c d h0 hc hd hU
  have hh (z : U) : mean (P.write z) (fun j => (P.read z j).weight none) = c := by
    unfold mean
    rw [sum_eq_single z.val]
    · simp [P, buildStar, twoWay, point]
    · intro j _ hj
      simp [P,buildStar,point,hj]
    · simp
  refine ⟨?_, ?_⟩
  · change c ≤ hub P
    unfold hub
    simp_rw [hh,mean_const]
    exact le_rfl
  intro j
  have ha (z : U) : (P.read z j).weight (some j) =
      1 - (if z.val = j then c else 0) := by simp [P,buildStar,twoWay]
  change d j ≤ satellite P j
  unfold satellite
  simp_rw [ha]
  rw [mean_sub]
  have hf := h0.trans_le hU
  suffices h : mean P.seed (fun z => if z.val = j then c else 0) ≤ 1 - d j by
    linarith
  unfold mean
  by_cases hj : j ∈ U
  · rw [sum_eq_single (⟨j,hj⟩ : U)]
    · simp only [ite_true]
      change (1-d j) / (∑ i ∈ U, (1-d i)) * c ≤ 1-d j
      rw [div_mul_eq_mul_div, div_le_iff₀ hf]
      exact mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr (hd j))
    · intro z _ hz
      have hne : z.val ≠ j := fun h => hz (Subtype.ext h)
      simp [hne]
    · simp
  rw [sum_eq_zero]
  · exact sub_nonneg.mpr (hd j)
  intro z _
  have hne : z.val ≠ j := fun he => hj (he ▸ z.property)
  simp [hne]

-- The seed alphabet is itself a cost. It is not the private random source.
def withSeed (L : ℕ) (c : ℝ) (d : J → ℝ) : Prop :=
  ∃ (Z : Type) (f : Fintype Z), letI := f
    Fintype.card Z ≤ L ∧ ∃ P : Star J Z, achieves P c d

theorem seed_exact (L : ℕ) (c : ℝ) (d : J → ℝ) (h0 : 0 < c)
    (hc : c ≤ 1) (hd : ∀ j, d j ≤ 1) :
    withSeed L c d ↔
    ∃ U : Finset J, U.card ≤ L ∧ c ≤ ∑ j ∈ U, (1-d j) := by
  constructor
  · rintro ⟨Z,f,hf,P,hP⟩
    let := f
    obtain ⟨U,hu,hb⟩ := seed_converse P c d hP
    exact ⟨U,hu.trans hf,hb⟩
  rintro ⟨U,hu,hb⟩
  exact ⟨↥U,inferInstance,by simpa only [Fintype.card_coe] using hu,
    buildStar U c d h0 hc hd hb, seed_construction U c d h0 hc hd hb⟩

def noiseGuarantees (L : ℕ) (a : ℝ) (b : J → ℝ) : Set ℝ :=
  {e | ∃ (Z : Type) (f : Fintype Z), letI := f
    Fintype.card Z ≤ L ∧ ∃ P : Star J Z,
      a * (1 - hub P) ≤ e ∧ ∀ j, b j * (1 - satellite P j) ≤ e}

-- The physical signal equals the old label with probability a, otherwise
-- a uniform draw on the answer alphabet. The uniform part cancels in regret.
theorem noisy_excess (a r u : ℝ) :
    (1-(a*r+(1-a)*u)) - (1-(a+(1-a)*u)) = a*(1-r) := by ring

omit [DecidableEq J] in
theorem hub_le (P : Star J Z) : hub P ≤ 1 := by
  have h (z : Z) : mean (P.write z) (fun j => (P.read z j).weight none) ≤ 1 := by
    calc
      _ ≤ mean (P.write z) (fun _ => 1) := mean_mono _ _ _ fun j _ => law_le_one _ _
      _ = 1 := mean_const _ _
  calc
    _ ≤ mean P.seed (fun _ => 1) := mean_mono _ _ _ fun z _ => h z
    _ = 1 := mean_const _ _

-- U maximizes the sum of inverse weights among at most L usable slots.
-- No assumption that the encoder or decoder is deterministic.
theorem noisy_minimax (L : ℕ) (a : ℝ) (b : J → ℝ) (ha : 0 < a)
    (hb : ∀ j, 0 < b j) (U : Finset J) (hne : U.Nonempty) (hu : U.card ≤ L)
    (hmax : ∀ V : Finset J, V.card ≤ L → (∑ j ∈ V, (b j)⁻¹) ≤ ∑ j ∈ U, (b j)⁻¹) :
    IsLeast (noiseGuarantees L a b) ((a⁻¹ + ∑ j ∈ U, (b j)⁻¹)⁻¹) := by
  let D := a⁻¹ + ∑ j ∈ U, (b j)⁻¹
  have hS : 0 < ∑ j ∈ U, (b j)⁻¹ := sum_pos (fun j _ => inv_pos.mpr (hb j)) hne
  have hD : 0 < D := add_pos (inv_pos.mpr ha) hS
  have he : 0 < D⁻¹ := inv_pos.mpr hD
  have heq : D⁻¹ * (a⁻¹ + ∑ j ∈ U, (b j)⁻¹) = 1 := inv_mul_cancel₀ hD.ne'
  constructor
  · let c := 1 - D⁻¹ * a⁻¹
    let d := fun j => 1 - D⁻¹ * (b j)⁻¹
    have hc0 : 0 < c := by
      have h := mul_pos he hS
      rw [mul_add] at heq
      unfold c
      linarith
    have hc : c ≤ 1 := sub_le_self _ (mul_nonneg he.le (inv_pos.mpr ha).le)
    have hd (j : J) : d j ≤ 1 :=
      sub_le_self _ (mul_nonneg he.le (inv_pos.mpr (hb j)).le)
    have hU : c ≤ ∑ j ∈ U, (1-d j) := by
      simp only [d,sub_sub_cancel,← mul_sum,c]
      rw [mul_add] at heq
      linarith
    obtain ⟨Z,f,hz,P,hP⟩ := (seed_exact L c d hc0 hc hd).mpr ⟨U,hu,hU⟩
    let := f
    refine ⟨Z,f,hz,P,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hP.1 1) ha.le).trans ?_
      change a * (1-c) ≤ D⁻¹
      rw [show 1-c = D⁻¹*a⁻¹ by simp [c], mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one]
    intro j
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (hP.2 j) 1) (hb j).le).trans ?_
    change b j * (1-d j) ≤ D⁻¹
    rw [show 1-d j = D⁻¹*(b j)⁻¹ by simp [d], mul_left_comm,
      mul_inv_cancel₀ (hb j).ne', mul_one]
  rintro e ⟨Z,f,hz,P,h0,h1⟩
  let := f
  obtain ⟨V,hv,hc⟩ := seed_converse P (hub P) (satellite P)
    ⟨le_rfl,fun _ => le_rfl⟩
  have hen : 0 ≤ e := (mul_nonneg ha.le (sub_nonneg.mpr (hub_le P))).trans h0
  have hl : 1 - hub P ≤ e * a⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ ha,mul_comm]
    exact h0
  have hs : hub P ≤ e * ∑ j ∈ U, (b j)⁻¹ := by
    refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hmax V (hv.trans hz)) hen))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← div_eq_mul_inv,le_div_iff₀ (hb j),mul_comm]
    exact h1 j
  change D⁻¹ ≤ e
  rw [← one_div,div_le_iff₀ hD]
  unfold D
  rw [mul_add]
  linarith

end SharedSuffix
#print axioms SharedSuffix.mean_const
#print axioms SharedSuffix.mean_swap
#print axioms SharedSuffix.mean_sub
#print axioms SharedSuffix.law_le_one
#print axioms SharedSuffix.pair_cap
#print axioms SharedSuffix.seed_subset
#print axioms SharedSuffix.seed_converse
#print axioms SharedSuffix.seed_construction
#print axioms SharedSuffix.seed_exact
#print axioms SharedSuffix.noisy_excess
#print axioms SharedSuffix.hub_le
#print axioms SharedSuffix.noisy_minimax
