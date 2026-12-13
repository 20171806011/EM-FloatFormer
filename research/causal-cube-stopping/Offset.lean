import Plain
noncomputable section
namespace Transcript

theorem layer_order (d k : ℕ) : layerSum d k ≤ layerSum d (k+1) := by
  rw [layer_step]; omega

theorem layer_pos (d k : ℕ) : 1 ≤ layerSum d (k+1) := by
  induction k with
  | zero => exact (layer_one d).ge
  | succ k ih => exact ih.trans (layer_order _ _)

theorem corner (d j : ℕ) :
    low d (layerSum (d+1) (j+1))=layerSum d (j+1) ∧
    high d (layerSum (d+1) (j+1))=layerSum d j := by
  have u := layer_bill d j
  have h := high_fit d (layerSum (d+1) (j+1))
  have l := low_high d (layerSum (d+1) (j+1))
  have t := layer_pascal d j
  have t' := layer_step d j
  omega

theorem low_layer (d j : ℕ) :
    low d (layerSum (d+1) j)=layerSum d j := by
  cases j with
  | zero =>
    rw [layer_empty,layer_empty]
    have e := low_high d 0
    omega
  | succ j => exact (corner d j).1

theorem high_level (d j : ℕ) :
    high d (layerSum (d+1) (j+1))=layerSum d j := (corner d j).2

-- One full section, one variable section. For the neighbourhood offset
-- the empty variable section at j=0 is deliberately excluded.
def OffsetLaw (d : ℕ) := ∀ j x : ℕ, 0 < x → layerSum d j ≤ x → x ≤ layerSum d (j+1+1) →
  near (d+1) (layerSum d (j+1)+x) = layerSum d (j+1+1) + near d x

theorem first_high (d x : ℕ) (h : x ≤ d+1+1) :
    high (d+1) (1+x)=high d x := by
  have e := high_iff d x 1
  have f := high_iff (d+1) (1+x) 1
  have u := high_iff d x 2
  have v := high_iff (d+1) (1+x) 2
  have u' := near_mono d (show 1 ≤ 2 by omega)
  have v' := near_mono (d+1) (show 1 ≤ 2 by omega)
  rw [near_one] at e f u' v'
  omega

theorem offset_high_pos (d j x : ℕ) (ih : OffsetLaw d)
    (l : layerSum (d+1) (j+1) ≤ x) (r : x ≤ layerSum (d+1) (j+1+1+1)) :
    high (d+1) (layerSum (d+1) (j+1+1)+x) = layerSum d (j+1)+high d x := by
  have q := high_monotone d l
  have t := high_monotone d r
  rw [high_level d j] at q
  rw [high_level d (j+1+1)] at t
  have p := layer_pascal d (j+1)
  have g := (high_iff d x (high d x)).mp le_rfl
  apply le_antisymm
  · by_cases e : high d x = layerSum d (j+1+1)
    · have w := high_monotone (d+1)
        (show layerSum (d+1) (j+1+1)+x ≤ layerSum (d+1+1) (j+1+1+1) by
          rw [layer_pascal (d+1) (j+1+1)]; omega)
      rw [high_level (d+1) (j+1+1)] at w
      omega
    by_contra b
    have a := (high_iff (d+1) (layerSum (d+1) (j+1+1)+x)
      (layerSum d (j+1)+(high d x+1))).mp (by omega)
    rw [ih j (high d x+1) (by omega) (by omega) (by omega)] at a
    have v := (high_iff d x (high d x+1)).mpr (by omega)
    omega
  apply (high_iff _ _ _).mpr
  by_cases h : 0 < high d x
  · rw [ih _ _ h q t]; omega
  cases j with
  | zero =>
    rw [layer_one] at l
    rw [layer_one,show high d x=0 by omega,add_zero,near_one,layer_two]
    omega
  | succ j =>
    have v := layer_pos d j
    omega

theorem offset_high (d j x : ℕ) (ih : OffsetLaw d)
    (l : layerSum (d+1) j ≤ x) (r : x ≤ layerSum (d+1) (j+1+1)) :
    high (d+1) (layerSum (d+1) (j+1)+x) = layerSum d j+high d x := by
  cases j with
  | zero =>
    rw [layer_two] at r
    rw [layer_one,layer_empty,zero_add,first_high _ _ (by omega)]
  | succ j => exact offset_high_pos d j x ih l r

theorem offset_low (d j x : ℕ) (ih : OffsetLaw d)
    (l : layerSum (d+1) j ≤ x) (r : x ≤ layerSum (d+1) (j+1+1)) :
    low (d+1) (layerSum (d+1) (j+1)+x) = layerSum d (j+1)+low d x := by
  have g := offset_high d j x ih l r
  have u := low_high (d+1) (layerSum (d+1) (j+1)+x)
  have v := low_high d x
  have w := layer_pascal d j
  omega

theorem offset_law (d : ℕ) : OffsetLaw d := by
  induction d with
  | zero =>
    intro j x p l r
    rw [layer_zero] at r
    rw [layer_zero,layer_zero,show x=1 by omega,near]
    exact near_full 1
  | succ d ih =>
    intro j x p l r
    have u := low_monotone d l
    have v := low_monotone d r
    rw [low_layer] at u v
    have a := low_high d x
    have b := low_large d x
    rw [stable_recursion,offset_low d j x ih l r,ih j _ (by omega) u v,
      layer_pascal d (j+1),stable_recursion d x]
    omega

theorem offset_bill (d j x : ℕ) (l : layerSum (d+1) j ≤ x)
    (r : x ≤ layerSum (d+1) (j+1+1)) :
    ibill (d+1+1) (layerSum (d+1) (j+1)+x)=d.choose j+ibill (d+1) x := by
  have a := high_fit (d+1) (layerSum (d+1) (j+1)+x)
  rw [offset_high d j x (offset_law d) l r] at a
  have b := high_fit d x
  have e := layer_pascal d j
  have z := layer_step d j
  omega

end Transcript
end

#print axioms Transcript.layer_order
#print axioms Transcript.layer_pos
#print axioms Transcript.corner
#print axioms Transcript.low_layer
#print axioms Transcript.high_level
#print axioms Transcript.first_high
#print axioms Transcript.offset_high_pos
#print axioms Transcript.offset_high
#print axioms Transcript.offset_low
#print axioms Transcript.offset_law
#print axioms Transcript.offset_bill
