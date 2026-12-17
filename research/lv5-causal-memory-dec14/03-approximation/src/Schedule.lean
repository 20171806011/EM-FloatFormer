import Spread

/- Arithmetic compiler for the pending digits.  Orient the cell toward
the stream with the longer public prefix, and put the equal-length
orientation change before the transition. -/
namespace DigitLag
open Finset

def clip (p k : ℤ) := max (-1) (min p k)
def tag (p k : ℤ) := (clip p k + 1).toNat

theorem tag_bound {p : ℤ} (hp : 1 ≤ p) (k : ℤ) : tag p k < p.toNat+2 := by
  unfold tag clip
  omega

theorem tag_sound {p k z : ℤ} (hp : 1 ≤ p) (he : tag p k = tag p z) :
    clip p k = clip p z := by
  unfold tag clip at *
  omega

theorem tag_active {p k : ℤ} (hl : -1 ≤ k) (hh : k ≤ p) : clip p k = k := by
  unfold clip
  omega

theorem high_step {p : ℤ} (hp : 1 ≤ p) (k b : ℤ) (hb : b=0 ∨ b=1) :
    clip (2*p) (2*clip p k+b) = clip (2*p) (2*k+b) := by
  unfold clip
  omega

theorem low_step {p : ℤ} (hp : 1 ≤ p) (k b : ℤ) (hb : b=0 ∨ b=1) :
    clip p (clip (2*p) k-b*p) = clip p (k-b*p) := by
  rcases hb with rfl | rfl <;> simp only [zero_mul,one_mul,clip] <;> omega

theorem reorient (k : ℤ) : -clip 1 k = clip 1 (-k) := by
  unfold clip
  omega

def outcome (h k u v t : ℤ) : Prop := 0 < 2*(k*h+u-v)+t

theorem suffix_sound {p h u v t : ℤ} (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hu : 0 ≤ u ∧ u<h) (hv : 0 ≤ v ∧ v<p*h) (ht : -1 ≤ t ∧ t ≤ 1) (k : ℤ) :
    outcome h (clip p k) u v t ↔ outcome h k u v t := by
  by_cases hl : k < -1
  · have hc : clip p k = -1 := by unfold clip; omega
    have hm := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ h by omega)
    rw [hc]
    unfold outcome
    omega
  by_cases hr : p < k
  · have hc : clip p k = p := by unfold clip; omega
    have hm := mul_le_mul_of_nonneg_right hr.le (show 0 ≤ h by omega)
    rw [hc]
    unfold outcome
    omega
  rw [tag_active (by omega : -1 ≤ k) (by omega : k ≤ p)]

theorem distinguish {p h k z : ℤ} (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hl : -1 ≤ k) (hmid : k < z) (hr : z ≤ p) :
    ∃ v t, (0 ≤ v ∧ v<p*h) ∧ (t=1 ∨ t= -1) ∧
      ¬outcome h k 0 v t ∧ outcome h z 0 v t := by
  by_cases hk : k < 0
  · have hm := mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ h by omega)
    have hp' := mul_pos (show 0 < p by omega) (show 0 < h by omega)
    refine ⟨0,1,⟨by omega,hp'⟩,Or.inl rfl,?_⟩
    rw [show k= -1 by omega]
    unfold outcome
    omega
  · have hm := mul_lt_mul_of_pos_right hmid (show 0 < h by omega)
    have hm' := mul_le_mul_of_nonneg_right hr (show 0 ≤ h by omega)
    refine ⟨k*h,-1,⟨mul_nonneg (by omega) (by omega),hm.trans_le hm'⟩,Or.inr rfl,?_⟩
    unfold outcome
    omega

def localLag (b : ℕ) (ij : ℕ × ℕ) :=
  ThresholdGrid.gap (min ij.1 b) (min ij.2 b)

def lag (S : Finset (ℕ × ℕ)) (b : ℕ) := S.sup (localLag b)

theorem cap_local (i j b c : ℕ) (h : b ≤ c) :
    localLag b (i,j) ≤ localLag c (i,j) ∧
    localLag c (i,j) ≤ localLag b (i,j) + (c-b) := by
  simp only [localLag,ThresholdGrid.gap]
  omega

theorem cap_global (S : Finset (ℕ × ℕ)) (b c : ℕ) (h : b ≤ c) :
    lag S b ≤ lag S c ∧ lag S c ≤ lag S b + (c-b) := by
  unfold lag
  constructor
  · apply Finset.sup_le_iff.mpr
    rintro ⟨i,j⟩ hij
    exact ((cap_local i j b c h).1).trans (le_sup (f:=localLag c) hij)
  · apply Finset.sup_le_iff.mpr
    rintro ⟨i,j⟩ hij
    exact ((cap_local i j b c h).2).trans
      (Nat.add_le_add_right (le_sup (f:=localLag b) hij) _)

theorem blocked (S : Finset (ℕ × ℕ)) {n b : ℕ} (hb : b ≤ n) (h : (n,0) ∈ S) :
    lag S b = b := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro ij _
    unfold localLag ThresholdGrid.gap
    omega
  · have hh := le_sup (f:=localLag b) h
    simpa [lag,localLag,ThresholdGrid.gap,min_eq_right hb] using hh

theorem paired (S : Finset (ℕ × ℕ)) (b : ℕ)
    (h : ∀ z ∈ S, z.1 ≤ z.2+1 ∧ z.2 ≤ z.1+1) : lag S b ≤ 1 := by
  apply Finset.sup_le_iff.mpr
  intro ij hij
  obtain ⟨h1,h2⟩ := h ij hij
  unfold localLag ThresholdGrid.gap
  omega

end DigitLag
