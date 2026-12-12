import SeamEntropy
import SeamPacking

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {V M : Type} [Fintype M]

abbrev Questions (V : Type) := {z : V × V // z.1 ≠ z.2}

def cheap (p : Questions V) : V := p.val.1
def costly (p : Questions V) : V := p.val.2

theorem ordered_value {η g : ℝ} (hg : 0 < g) (hu : η+g ≤ 1/2) (F : Channel V M) (q : ℝ) :
    ActiveAt η g (q/2) cheap costly F ↔ Separating F q := by
  rw [active_value hg hu]
  constructor
  · intro h a b ne
    have e : exposure F a b / 2 ≤ q / 2 := h ⟨(a,b),ne⟩
    linarith
  · intro h p
    exact div_le_div_of_nonneg_right (h (cheap p) (costly p) p.property) (by norm_num)

def realizableSize (M : Type) [Fintype M] (n : ℕ) (η g q h : ℝ) : Prop :=
  ∃ F : Channel (Fin n) M, (∀ v, entropy (F.p v) ≤ h) ∧ ActiveAt η g (q/2) cheap costly F

theorem restrict_bank {η g h q : ℝ} (hg : 0 < g) (hu : η+g ≤ 1/2)
    [Fintype V] (F : Channel V M) (win : Separating F q) (cost : ∀ v, entropy (F.p v) ≤ h)
    {n : ℕ} (size : n ≤ Fintype.card V) : realizableSize M n η g q h := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := V)
    (by simpa only [Fintype.card_fin] using size)
  let H : Channel (Fin n) M :=
    { p := fun v => F.p (e v), nn := fun v => F.nn (e v), rows := fun v => F.rows (e v) }
  refine ⟨H,fun v => cost (e v),(ordered_value hg hu H q).mpr ?_⟩
  exact fun v w ne => win _ _ (e.injective.ne ne)

theorem deterministic_bank {η g h q : ℝ} (hg : 0 < g) (hu : η+g ≤ 1/2)
    (hq : 0 ≤ q) (hn : 0 ≤ h) {n : ℕ} (size : n ≤ Fintype.card M) :
    realizableSize M n η g q h :=
  restrict_bank hg hu _ (deterministic_separates hq)
    (fun v => (deterministic_cost v).le.trans hn) size

theorem binary_nonneg {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) : 0 ≤ binaryCost q := by
  have low : 0 < q := by linarith
  have e₀ := Real.log_le_log low lt.le
  have e₁ := Real.log_le_log (sub_pos.mpr lt) (show 1-q ≤ 1 by linarith)
  rw [Real.log_one] at e₀ e₁
  unfold binaryCost
  linarith [mul_nonpos_of_nonneg_of_nonpos low.le e₀,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lt.le) e₁]

theorem below_threshold (M : Type) [Fintype M] (n : ℕ) {η g h q : ℝ}
    (hg : 0 < g) (hu : η+g ≤ 1/2) (half : 1/2 ≤ q) (lt : q < 1)
    (nonnegative : 0 ≤ h) (low : h < binaryCost q) :
    realizableSize M n η g q h ↔ n ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,hf,hp⟩
    have hd := (entropy_ceiling half lt F ((ordered_value hg hu F q).mp hp)).1
      (fun v => (hf v).trans_lt low)
    simpa only [Fintype.card_fin] using hd
  · exact deterministic_bank hg hu (by linarith) nonnegative

theorem at_threshold (M : Type) [Fintype M] (n : ℕ) {η g q : ℝ}
    (hg : 0 < g) (hu : η+g ≤ 1/2) (half : 1/2 ≤ q) (lt : q < 1) :
    realizableSize M n η g q (binaryCost q) ↔
      n ≤ max (Fintype.card M) ((Fintype.card M).choose 2) := by
  constructor
  · rintro ⟨F,hf,hp⟩
    have hd := (entropy_ceiling half lt F ((ordered_value hg hu F q).mp hp)).2 hf
    simpa only [Fintype.card_fin] using hd
  · intro h
    rcases le_max_iff.mp h with h|h
    · exact deterministic_bank hg hu (by linarith) (binary_nonneg half lt) h
    · rw [← pair_letters M] at h
      exact restrict_bank hg hu (biasedPairs M q half lt) (biased_wins half lt)
        (fun v => (biased_cost half lt v).le) h

theorem six_by_four (η g : ℝ) (hg : 0 < g) (hu : η+g ≤ 1/2) :
    realizableSize (Fin 4) 6 η g (3/4) (binaryCost (3/4)) ∧
    ¬realizableSize (Fin 3) 6 η g (3/4) (binaryCost (3/4)) ∧
    ∀ h : ℝ, 0 ≤ h → h < binaryCost (3/4) → ¬realizableSize (Fin 5) 6 η g (3/4) h := by
  have half : (1 : ℝ)/2 ≤ 3/4 := by norm_num
  have lt : (3 : ℝ)/4 < 1 := by norm_num
  rw [at_threshold _ _ hg hu half lt, at_threshold _ _ hg hu half lt]
  refine ⟨by decide,by decide,?_⟩
  intro h h₀ h₁
  rw [below_threshold _ _ hg hu half lt h₀ h₁]
  decide

end Seam

#print axioms Seam.ordered_value
#print axioms Seam.restrict_bank
#print axioms Seam.deterministic_bank
#print axioms Seam.binary_nonneg
#print axioms Seam.below_threshold
#print axioms Seam.at_threshold
#print axioms Seam.six_by_four
