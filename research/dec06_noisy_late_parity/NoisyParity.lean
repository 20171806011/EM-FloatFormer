import Std

namespace NoisyParity

-- Corners 00, 01, 10, 11; A=zero flips, B=one specified flip, C=two flips.
-- Integer weights permit exact rational specialization by a common denominator.
def w (b : Bool) (z : Int) : Int := if b then z else 0
def r00 (a b c d : Bool) (A B C : Int) := w a A + w b B + w c B + w d C
def r01 (a b c d : Bool) (A B C : Int) := w (!a) B + w (!b) A + w (!c) C + w (!d) B
def r10 (a b c d : Bool) (A B C : Int) := w (!a) B + w (!b) C + w (!c) A + w (!d) B
def r11 (a b c d : Bool) (A B C : Int) := w a C + w b B + w c B + w d A

def three (p q r s : Prop) : Prop :=
  (p ∧ q ∧ r) ∨ (p ∧ q ∧ s) ∨ (p ∧ r ∧ s) ∨ (q ∧ r ∧ s)

def threeGood (a b c d : Bool) (A B C D : Int) : Prop :=
  three (r00 a b c d A B C ≤ D) (r01 a b c d A B C ≤ D)
    (r10 a b c d A B C ≤ D) (r11 a b c d A B C ≤ D)

def fourGood (a b c d : Bool) (A B C D : Int) : Prop :=
  r00 a b c d A B C ≤ D ∧ r01 a b c d A B C ≤ D ∧
  r10 a b c d A B C ≤ D ∧ r11 a b c d A B C ≤ D

def affineAllowed (a b c d : Bool) : Prop :=
  ¬ (a = false ∧ b = true ∧ c = true ∧ d = false) ∧
  ¬ (a = true ∧ b = false ∧ c = false ∧ d = true)

theorem any_decoder_three_floor (a b c d : Bool) (A B C D : Int)
    (hab : B ≤ A) (hbc : C ≤ B) (h0 : 0 ≤ C) (hbsc : 2*B ≤ A+C) (hcap : 2*D < A+2*B+C)
    (hlt : D < 2*B) : ¬ threeGood a b c d A B C D := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [threeGood,three,r00,r01,r10,r11,w] <;> omega

theorem affine_three_floor (a b c d : Bool) (A B C D : Int)
    (hab : B ≤ A) (hbc : C ≤ B) (hcap : 2*D < A+2*B+C)
    (ha : affineAllowed a b c d) (hlt : D < 2*B+C) :
    ¬ threeGood a b c d A B C D := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [affineAllowed,threeGood,three,r00,r01,r10,r11,w] <;> omega

theorem affine_no_four_below_half (a b c d : Bool) (A B C D : Int)
    (hab : B ≤ A) (hbc : C ≤ B) (hcap : 2*D < A+2*B+C)
    (ha : affineAllowed a b c d) : ¬ fourGood a b c d A B C D := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [affineAllowed,fourGood,r00,r01,r10,r11,w] <;> omega

theorem affine_three_witness (A B C D : Int) (hbc : 0 ≤ C ∧ C ≤ B)
    (h : 2*B+C ≤ D) : threeGood false true false false A B C D := by
  simp [threeGood,three,r00,r01,r10,r11,w]
  omega

theorem xor_four_witness (A B C D : Int) (h : 2*B ≤ D) :
    fourGood false true true false A B C D := by
  simp [fourGood,r00,r01,r10,r11,w]
  omega

def oneReadAllowed (a b c d : Bool) : Prop :=
  (a = c ∧ b = d) ∨ (a = b ∧ c = d)

theorem one_read_no_three (a b c d : Bool) (A B C D : Int)
    (hcap : 2*D < A+2*B+C)
    (ha : oneReadAllowed a b c d) : ¬ threeGood a b c d A B C D := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [oneReadAllowed,threeGood,three,r00,r01,r10,r11,w] <;> omega

def mismatch (a b c d : Bool) : Int :=
  w a 1 + w (!b) 1 + w (!c) 1 + w d 1

theorem risk_sum_identity (a b c d : Bool) (A B C : Int) :
    r00 a b c d A B C + r01 a b c d A B C +
      r10 a b c d A B C + r11 a b c d A B C =
      8*B + (A+C-2*B)*mismatch a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [mismatch,w,r00,r01,r10,r11,Int.mul_add] <;> omega

theorem affine_averaged_risk_floor (a b c d : Bool) (A B C : Int)
    (h : 2*B ≤ A+C) (ha : affineAllowed a b c d) :
    A+C+6*B ≤ r00 a b c d A B C + r01 a b c d A B C +
      r10 a b c d A B C + r11 a b c d A B C := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [affineAllowed,w,r00,r01,r10,r11] <;> omega

#print axioms risk_sum_identity
#print axioms affine_averaged_risk_floor
#print axioms any_decoder_three_floor
#print axioms affine_three_floor
#print axioms affine_no_four_below_half
#print axioms affine_three_witness
#print axioms xor_four_witness
#print axioms one_read_no_three
end NoisyParity
