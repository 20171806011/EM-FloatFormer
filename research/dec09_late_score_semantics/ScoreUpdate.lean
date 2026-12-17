import Std
namespace ScoreUpdate

def beats (i j : Nat) (a b : Int) : Prop :=
  b < a ∨ (a = b ∧ i < j)

def tiePenalty (i j : Nat) : Int := if i < j then 0 else 1

theorem beats_threshold (i j : Nat) (a b : Int) :
    beats i j a b ↔ b + tiePenalty i j ≤ a := by
  by_cases h : i < j <;> simp [beats,tiePenalty,h] <;> omega

theorem threshold_identifiable (a b lo hi : Int)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hs : ∀ z, lo ≤ z → z ≤ hi → (a ≤ z ↔ b ≤ z)) :
    a = b := by
  have hba := (hs a ha.1 ha.2).mp (by omega)
  have hab := (hs b hb.1 hb.2).mpr (by omega)
  omega

theorem anchor_gap (i j : Nat) (x a y b B : Int)
    (hx : 0 ≤ x ∧ x ≤ a ∧ a ≤ B)
    (hy : 0 ≤ y ∧ y ≤ b ∧ b ≤ B)
    (h : ∀ z, -B-1 ≤ z → z ≤ B+1 → (beats i j (x+z) a ↔ beats i j (y+z) b)) :
    a-x = b-y := by
  have d : a-x+tiePenalty i j = b-y+tiePenalty i j := by
    apply threshold_identifiable _ _ (-B-1) (B+1)
    · unfold tiePenalty; split <;> omega
    · unfold tiePenalty; split <;> omega
    · intro z hlo hhi
      have k := h z hlo hhi
      rw [beats_threshold, beats_threshold] at k
      omega
  omega

theorem replacement_max (i j : Nat) (a b B : Int)
    (ha : 0 ≤ a ∧ a ≤ B) (hb : 0 ≤ b ∧ b ≤ B)
    (h : ∀ z, -B-1 ≤ z → z ≤ B+1 → (beats i j z a ↔ beats i j z b)) :
    a = b := by
  have d : a+tiePenalty i j = b+tiePenalty i j := by
    apply threshold_identifiable _ _ (-B-1) (B+1)
    · unfold tiePenalty; split <;> omega
    · unfold tiePenalty; split <;> omega
    · intro z hlo hhi
      simpa only [beats_threshold] using h z hlo hhi
  omega

theorem translation_cancel (i j : Nat) (a b c : Int) :
    beats i j (a+c) (b+c) ↔ beats i j a b := by
  simp only [beats_threshold]; omega

theorem relative_and_anchor (w : Nat) (x y : Nat → Int)
    (hAnchor : x w = y w) (hGap : ∀ i, x w - x i = y w - y i) : x = y := by
  funext i
  have g := hGap i
  omega

def countAbsolute (m B : Nat) : Nat := 1 + m*B + (m*(m-1)/2)*B^2
def countAdd (m B : Nat) : Nat := (B+1)^m - B^m

theorem absolute_32x8 : 2^24 < countAbsolute 32 255 ∧ countAbsolute 32 255 ≤ 2^25 := by decide
theorem additive_32x8 : 2^252 < countAdd 32 255 ∧ countAdd 32 255 ≤ 2^253 := by decide

theorem both_32x8 : ((255+1)^32 : Nat) = 2^256 := by decide

#print axioms relative_and_anchor
#print axioms both_32x8
#print axioms beats_threshold
#print axioms threshold_identifiable
#print axioms anchor_gap
#print axioms replacement_max
#print axioms translation_cancel
#print axioms absolute_32x8
#print axioms additive_32x8

end ScoreUpdate
