import TripleFiber
import Mathlib.Data.Int.Interval

open M3Assembly M3ExpGeometry M3TripleFiber
open scoped BigOperators

namespace M3GaussianWindow

abbrev Edge := ℤ × ℤ

noncomputable def center (σ : ℝ) (k : ℤ) := ((k : ℝ) + 1/2) * σ

/-- Each edge has a physical witness in one fixed z-height band. Only the
far-query noise risk is needed by these two counting bounds. -/
structure Valid (a b f : Reader) (σ L height : ℝ) (e : Edge) (k : ℤ) (x : State) : Prop where
  row : |center σ e.1 - mean a x| ≤ σ/2
  col : |center σ e.2 - mean b x| ≤ σ/2
  far : |center σ k - mean f x| ≤ σ/2
  z : x.1.2 ∈ Set.Icc height (height + σ)
  good : risk f σ 1 x ≤ (L * σ^2)^2

private theorem perturb (u v p q ε : ℝ) (hx : |p-u| ≤ ε/2) (hy : |q-v| ≤ ε/2) :
    |u-v| ≤ |p-q|+ε ∧ |p-q| ≤ |u-v|+ε := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [le_abs_self (p-q),neg_abs_le (p-q)]
  · apply abs_le.mpr
    constructor <;> linarith [le_abs_self (u-v),neg_abs_le (u-v)]

private theorem center_diff (σ : ℝ) (hσ : 0 ≤ σ) (k l : ℤ) :
    |center σ k - center σ l| = |(k:ℝ)-l| * σ := by
  rw [show center σ k - center σ l = ((k:ℝ)-l)*σ by unfold center; ring,
    abs_mul, abs_of_nonneg hσ]

private theorem change_sensor (a b : Reader) (x y : State) :
    |mean b x - mean b y| ≤ |mean a x - mean a y| + |x.1.1-y.1.1| := by
  have h : |a.action-b.action| ≤ 1 := abs_le.mpr
    ⟨by linarith [a.legal.1,b.legal.2],by linarith [a.legal.2,b.legal.1]⟩
  rw [show mean b x - mean b y = (mean a x-mean a y)+(a.action-b.action)*(x.1.1-y.1.1)
    by unfold mean; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (x.1.1-y.1.1))]

private theorem label_ball {σ u v T : ℝ} {i j : ℤ} {R : ℕ} (hσ : 0 < σ)
    (hu : |center σ i-u| ≤ σ/2) (hv : |center σ j-v| ≤ σ/2)
    (h : |u-v| ≤ T*σ) (hR : T+1 ≤ (R:ℝ)) :
    i ∈ Finset.Icc (j-R) (j+R) := by
  have p := (perturb _ _ _ _ _ hu hv).2
  rw [center_diff _ hσ.le] at p
  have bound : |(i:ℝ)-j| ≤ T+1 := by
    apply (mul_le_mul_iff_left₀ hσ).mp
    rw [add_mul, one_mul]
    linarith
  obtain ⟨hl,hh⟩ := abs_le.mp (bound.trans hR)
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast (by linarith : (j:ℝ)-R ≤ i)
  · exact_mod_cast (by linarith : (i:ℝ) ≤ j+R)

private theorem ball_card (k : ℤ) (R : ℕ) :
    (Finset.Icc (k-R) (k+R)).card = 2*R+1 := by
  rw [Int.card_Icc]
  omega

/-- Exact finite bounded multiplicity for an arbitrary set of distinct near
bin pairs with one far sensor bin and one auxiliary height. -/
theorem fixed_far_card (a b f : Reader) (σ L height : ℝ) (hσ : 0 < σ) (small : σ ≤ 1)
    (hL : 0 < L) (k : ℤ) (edges : Finset Edge) (x : Edge → State)
    (good : ∀ e ∈ edges, Valid a b f σ L height e k (x e))
    (R : ℕ) (hR : 3+gapConst L 1 ≤ (R:ℝ)) :
    edges.card ≤ (2*R+1)^2 := by
  classical
  rcases edges.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  have gp := good p hp
  let rowBox := Finset.Icc (p.1-R) (p.1+R)
  let colBox := Finset.Icc (p.2-R) (p.2+R)
  have cover : edges ⊆ rowBox ×ˢ colBox := by
    intro e he
    have g := good e he
    have m := (perturb _ _ _ _ _ g.far gp.far).1
    simp only [sub_self,abs_zero,zero_add] at m
    have z : |(x e).1.2-(x p).1.2| ≤ σ :=
      abs_le.mpr ⟨by linarith [g.z.1,gp.z.2], by linarith [g.z.2,gp.z.1]⟩
    have hF := comparison f σ (σ^2) 1 L 1 hσ (by positivity) hL _ _
      g.good gp.good (by simpa using m)
    simp only [label,one_mul] at hF
    obtain ⟨fl,fu⟩ := abs_le.mp hF
    obtain ⟨zl,zu⟩ := abs_le.mp z
    have G : 0 ≤ gapConst L 1 := by unfold gapConst; positivity
    have ray : σ^2 ≤ σ := by nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr small)]
    have ordinates : |target (x e).1.1-target (x p).1.1| ≤ (1+gapConst L 1)*σ := by
      have h := mul_le_mul_of_nonneg_left ray G
      rw [add_mul, one_mul]
      apply abs_le.mpr
      constructor <;> linarith
    have s := (target_expands _ _).trans ordinates
    have span (t : Reader) : |mean t (x e)-mean t (x p)| ≤ (2+gapConst L 1)*σ := by
      have hc := change_sensor f t (x e) (x p)
      rw [add_mul, one_mul] at s
      rw [add_mul]
      linarith
    apply Finset.mem_product.mpr
    exact ⟨label_ball hσ g.row gp.row (span a) (by linarith),
      label_ball hσ g.col gp.col (span b) (by linarith)⟩
  calc
    _ ≤ (rowBox ×ˢ colBox).card := Finset.card_le_card cover
    _ = _ := by simp only [Finset.card_product,rowBox,colBox,ball_card,pow_two]

/-- Count the actual distinct near edges in a physical square of width S
integer bins. Each far bin has the preceding bounded multiplicity. -/
theorem window_card (a b f : Reader) (σ L height S : ℝ) (hσ : 0 < σ) (small : σ ≤ 1)
    (hL : 0 < L) (hd : 0 < |b.action-a.action|) (edges : Finset Edge)
    (x : Edge → State) (far : Edge → ℤ)
    (good : ∀ e ∈ edges, Valid a b f σ L height e (far e) (x e))
    (window : ∀ e ∈ edges, ∀ p ∈ edges, |(e.1:ℝ)-p.1| ≤ S ∧ |(e.2:ℝ)-p.2| ≤ S)
    (R K : ℕ) (hR : 3+gapConst L 1 ≤ (R:ℝ))
    (hK : (S+1) + 2*(S+1)/|b.action-a.action| + 1 ≤ (K:ℝ)) :
    edges.card ≤ (2*K+1)*(2*R+1)^2 := by
  classical
  rcases edges.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · simp [he]
  let ks := Finset.Icc (far p-K) (far p+K)
  have gp := good p hp
  have maps : (edges : Set Edge).MapsTo far ks := by
    intro e he
    have g := good e he
    obtain ⟨w₀,w₁⟩ := window e he p hp
    have near {i j : ℤ} {u v : ℝ} (hu : |center σ i-u| ≤ σ/2)
        (hv : |center σ j-v| ≤ σ/2) (w : |(i:ℝ)-j| ≤ S) : |u-v| ≤ (S+1)*σ := by
      have m := (perturb _ _ _ _ _ hu hv).1
      rw [center_diff _ hσ.le] at m
      rw [add_mul, one_mul]
      linarith [mul_le_mul_of_nonneg_right w hσ.le]
    have m₀ := near g.row gp.row w₀
    have m₁ := near g.col gp.col w₁
    have slope : |b.action-a.action| * |(x e).1.1-(x p).1.1| ≤ 2*(S+1)*σ := by
      rw [← abs_mul, show (b.action-a.action)*((x e).1.1-(x p).1.1) =
        (mean a (x e)-mean a (x p))-(mean b (x e)-mean b (x p)) by unfold mean; ring]
      obtain ⟨al,au⟩ := abs_le.mp m₀
      obtain ⟨bl,bu⟩ := abs_le.mp m₁
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have span : |(x e).1.1-(x p).1.1| ≤ (2*(S+1)/|b.action-a.action|)*σ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
      exact slope
    apply label_ball hσ g.far gp.far _ hK
    rw [add_mul]
    linarith [change_sensor a f (x e) (x p)]
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _k ∈ ks, (2*R+1)^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply fixed_far_card a b f σ L height hσ small hL k _ x _ R hR
      intro e he
      obtain ⟨he',eq⟩ := Finset.mem_filter.mp he
      exact eq ▸ good e he'
    _ = ks.card * (2*R+1)^2 := by simp
    _ = _ := by dsimp only [ks]; rw [ball_card]

/-- In the source box, all far means lie between -1 and 1. Counting all far
bins gives the separate O(1/sigma) cap for one entire height band. -/
theorem band_card (a b f : Reader) (σ L height : ℝ) (hσ : 0 < σ) (small : σ ≤ 1)
    (hL : 0 < L) (edges : Finset Edge) (x : Edge → State) (far : Edge → ℤ)
    (good : ∀ e ∈ edges, Valid a b f σ L height e (far e) (x e))
    (source : ∀ e ∈ edges, (x e).1.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (x e).2 ∈ Set.Icc (0 : ℝ) 1)
    (R K : ℕ) (hR : 3+gapConst L 1 ≤ (R:ℝ)) (hK : 1/σ+1 ≤ (K:ℝ)) :
    edges.card ≤ (2*K+1)*(2*R+1)^2 := by
  classical
  let ks := Finset.Icc (0-(K:ℤ)) (0+(K:ℤ))
  have maps : (edges : Set Edge).MapsTo far ks := by
    intro e he
    obtain ⟨hs,hv⟩ := source e he
    have hs₀ : 0 ≤ f.action*(x e).1.1 := mul_nonneg f.legal.1 hs.1
    have hs₁ : f.action*(x e).1.1 ≤ 1 := by
      simpa using mul_le_mul f.legal.2 hs.2 hs.1 (by norm_num : (0:ℝ) ≤ 1)
    have bounded : |mean f (x e) - 0| ≤ (1/σ)*σ := by
      rw [div_mul_cancel₀ _ hσ.ne']
      unfold mean
      exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    apply label_ball hσ (good e he).far (v := 0) (j := 0) _ bounded hK
    have hc : center σ 0 = σ/2 := by unfold center; push_cast; ring
    rw [hc, sub_zero, abs_of_nonneg (by positivity : 0 ≤ σ/2)]
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _k ∈ ks, (2*R+1)^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply fixed_far_card a b f σ L height hσ small hL k _ x _ R hR
      intro e he
      obtain ⟨he',eq⟩ := Finset.mem_filter.mp he
      exact eq ▸ good e he'
    _ = ks.card * (2*R+1)^2 := by simp
    _ = _ := by dsimp only [ks]; rw [ball_card]

#print axioms fixed_far_card
#print axioms window_card
#print axioms band_card

end M3GaussianWindow
