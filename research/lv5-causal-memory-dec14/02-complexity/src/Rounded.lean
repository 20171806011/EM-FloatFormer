import Corollary

/-! The extra wrongly routed labels cannot create a cheaper U policy.
A global fill bit, chosen offline, repairs misrouting without a seed. -/
namespace ChoiceBarrier
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [Nonempty V] [Fintype E] [Nonempty E]

def fill (t z : Bool) (l : Tag) : Bool := if l.1 = z then l.2 else t

def chooseFill (P : Plan V E) (t z : Bool) (x : V) : Bool := fill t z (P.first x z)

def edgeWeights (z : Bool) (a b : Tag) : ℚ :=
  routeProb a.1 z + one (a≠b) * routeProb b.1 z

theorem compete (z : Bool) (a b : Tag) (f : Tag → Bool) :
    (routeProb a.1 z * one (f a = false) + routeProb b.1 z * one (f b = true))/2 ≤
      edgeWeights z a b / 2 := by
  by_cases h : a=b
  · subst b
    cases f a <;> norm_num [edgeWeights,one]
  unfold edgeWeights
  rw [show one (a≠b) = 1 by simp [one,h],one_mul]
  have h₀ := mul_le_mul_of_nonneg_left (one_le (f a = false)) (route_bounds a.1 z).1
  have h₁ := mul_le_mul_of_nonneg_left (one_le (f b = true)) (route_bounds b.1 z).1
  linarith only [h₀,h₁]

theorem repaired_edge (z : Bool) (a b : Tag) :
    edgeWeights z a b ≤ (7/8) * (1 + (one (fill false z a ≠ fill false z b)
      + one (fill true z a ≠ fill true z b))/2) := by
  obtain ⟨r,l⟩ := a
  obtain ⟨s,k⟩ := b
  cases z <;> cases r <;> cases l <;> cases s <;> cases k <;>
    norm_num [edgeWeights,routeProb,bsc,fill,one]

theorem truth_rounded (g : Endpoints V E) (P : Plan V E) (e : E) (z : Bool) :
    mean (fun s => hitBoth P e s z (g e s)) ≤ (7/8) *
      ((1 + (edgeCut g (chooseFill P false z) e + edgeCut g (chooseFill P true z) e)/2)/2) := by
  simp only [hitBoth,hitSide,←mean_mul]
  rw [mean_swap]
  calc
    _ ≤ mean (fun _ : Bool => edgeWeights z (P.first (g e false) z) (P.first (g e true) z)/2) := by
      apply mean_mono
      intro d
      rw [mean_bool]
      exact compete z _ _ (fun t => (P.second t e d).1)
    _ ≤ _ := by
      rw [mean_const]
      have he := repaired_edge z (P.first (g e false) z) (P.first (g e true) z)
      change edgeWeights z (P.first (g e false) z) (P.first (g e true) z) ≤
        (7/8) * (1+(edgeCut g (chooseFill P false z) e + edgeCut g (chooseFill P true z) e)/2) at he
      linarith only [he]

theorem every_policy_bound (g : Endpoints V E) (P : Plan V E) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) :
    Exposure g (hitBoth P) ≤ (7/8)*(1/2+(3/8)*k) := by
  have ht :
      mean (fun e => mean (fun z => mean (fun s => hitBoth P e s z (g e s)))) ≤
        (7/8) * (1+k)/2 := by
    rw [mean_swap]
    calc
      _ ≤ mean (fun z => mean (fun e => (7/8) *
          ((1 + (edgeCut g (chooseFill P false z) e + edgeCut g (chooseFill P true z) e)/2)/2))) :=
        mean_mono (fun z => mean_mono (fun e => truth_rounded g P e z))
      _ ≤ _ := by
        rw [←mean_const (A:=Bool) ((7/8) * (1+k)/2)]
        apply mean_mono
        intro z
        simp only [div_eq_mul_inv,mul_comm _ (2:ℚ)⁻¹,mean_mul,mean_add,mean_const]
        have a := cap (chooseFill P false z)
        have b := cap (chooseFill P true z)
        unfold cut at a b
        linarith only [a,b]
  have hf :
      mean (fun e => mean (fun z => mean (fun x => mean (fun s => hitBoth P e s z x)))) ≤
      (7/8)/2 := by
    calc
      _ = mean (fun e : E => mean (fun z => mean (fun x => routeProb (P.first x z).1 z/2))) := by
        simp only [fallback_part]
      _ ≤ mean (fun _ : E => mean (fun _ : Bool => mean (fun _ : V => (7/8:ℚ)/2))) := by
        apply mean_mono
        intro e
        apply mean_mono
        intro z
        apply mean_mono
        intro x
        linarith only [(route_bounds (P.first x z).1 z).2]
      _ = _ := by simp only [mean_const]
  unfold Exposure
  linarith only [ht,hf]

theorem sharp_U (g : Endpoints V E) (P : Plan V E) (k : ℚ)
    (cap : ∀ c : V → Bool, cut g c ≤ k) : tariff*(1-k) ≤ excessU g P := by
  have hu := exposure_mono g (scoreU_bound P)
  rw [exposure_add,exposure_const,exposure_mul] at hu
  have h := every_policy_bound g P k cap
  unfold excessU tariff
  linarith only [hu,h]

theorem dominance (g : Endpoints V E) (P : Plan V E) :
    ∃ c : V → Bool, excessU g (compiler g c) ≤ excessU g P ∧ excessV g (compiler g c) = 0 := by
  obtain ⟨c,k⟩ := cut_maximum g
  obtain ⟨hu,hv⟩ := physical_attained g c
  exact ⟨c,hu.trans_le (sharp_U g P _ k),hv⟩

theorem pure_gate (g : Endpoints V E) (εu εv : ℚ) (h : 0 ≤ εv) :
    (∃ P : Plan V E, excessU g P ≤ εu ∧ excessV g P ≤ εv) ↔
      ∃ c : V → Bool, tariff*(1-cut g c) ≤ εu := by
  constructor
  · rintro ⟨P,hu,_⟩
    obtain ⟨c,hk⟩ := cut_maximum g
    exact ⟨c,(sharp_U g P _ hk).trans hu⟩
  rintro ⟨c,hc⟩
  obtain ⟨hu,hv⟩ := physical_attained g c
  exact ⟨compiler g c,hu.trans_le hc,hv.trans_le h⟩

def robustGate : ℚ := tariff * (121/1024)
def robustMargin : ℚ := tariff * (3/512)

theorem robust_yes (g : Endpoints V E) (c : V → Bool) (h : 1023/1152 ≤ cut g c) :
    excessU g (compiler g c) ≤ robustGate-robustMargin ∧
      excessV g (compiler g c) ≤ robustGate-robustMargin := by
  obtain ⟨hu,hv⟩ := physical_attained g c
  rw [hu,hv]
  unfold robustGate robustMargin tariff
  constructor <;> linarith only [h]

theorem robust_no {A : Type} [Fintype A] (g : Endpoints V E) (P : A → Plan V E) (p : A → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (cap : ∀ c : V → Bool, cut g c ≤ 1009/1152) :
    robustGate+robustMargin < mix p (fun a => excessU g (P a)) := by
  have h := mix_mono p hp (fun a => sharp_U g (P a) (1009/1152) cap)
  rw [mix_const p hs] at h
  unfold robustGate robustMargin tariff at *
  linarith only [h]

end ChoiceBarrier
