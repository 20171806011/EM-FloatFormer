import Std

namespace FiniteAudit

def wPlus (a b : Nat) : Nat := 5^a*3^b
def wMinus (a b : Nat) : Nat := 3^a*5^b
def wd (a b : Nat) : Nat :=
  max (wPlus a b) (wMinus a b) - min (wPlus a b) (wMinus a b)
def wt (a b : Nat) : Nat := wPlus a b+wMinus a b

def advantage (a b c d : Nat) : Nat := wd a b*wd c d
def eligible (a b c d : Nat) : Nat :=
  if 10*advantage a b c d ≥ 3*(wt a b*wt c d) then wt a b*wt c d else 0

def opt (leaf : Nat → Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0,a,b,c,d => leaf a b c d
  | k+1,a,b,c,d => max
    (opt leaf k (a+1) b c d + opt leaf k a (b+1) c d)
    (opt leaf k a b (c+1) d + opt leaf k a b c (d+1))

def takeRight : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,a,b,c,d => advantage a b c d
  | k+1,a,b,c,d => takeRight k a b (c+1) d+takeRight k a b c (d+1)

def fixed : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,r,a,b,c,d => takeRight r a b c d
  | k+1,r,a,b,c,d => fixed k r (a+1) b c d+fixed k r a (b+1) c d

set_option maxRecDepth 8192 in
theorem five_label_adaptive_exact :
    opt advantage 5 0 0 0 0=15872 := by decide

set_option maxRecDepth 8192 in
theorem five_label_fixed_exact :
    [fixed 0 5 0 0 0 0,fixed 1 4 0 0 0 0,fixed 2 3 0 0 0 0,
      fixed 3 2 0 0 0 0,fixed 4 1 0 0 0 0,fixed 5 0 0 0 0 0]
    = [0,12032,12032,12032,12032,0] := by decide

set_option maxRecDepth 8192 in
theorem certified_five_label_exact :
    opt eligible 5 0 0 0 0=20672 := by decide

set_option maxRecDepth 8192 in
theorem no_early_posterior_certificate :
    [opt eligible 0 0 0 0 0,opt eligible 1 0 0 0 0,opt eligible 2 0 0 0 0,
      opt eligible 3 0 0 0 0,opt eligible 4 0 0 0 0] = [0,0,0,0,0] := by decide

theorem parity_signed_mass (x₁ x₂ y₁ y₂ : Int) :
    (x₁*y₁+x₂*y₂)-(x₁*y₂+x₂*y₁)=(x₁-x₂)*(y₁-y₂) := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

theorem extra_label_gain_numerator :
    (287*2 : Nat)-559=15 := by decide

theorem full_five_routing_and_cover_conversion :
    4*8^5=131072 ∧ 15872+131072=287*512 ∧ 12032+131072=559*256 ∧
    20672=323*64 := by decide

theorem unanimous_both_thresholds :
    10*advantage 2 0 3 0 ≥ 3*(wt 2 0*wt 3 0) ∧
    10*advantage 1 0 4 0 < 3*(wt 1 0*wt 4 0) ∧
    (2*(wt 2 0*wt 3 0)-(wt 2 0*wt 3 0+advantage 2 0 3 0))*646
      = 225*(2*(wt 2 0*wt 3 0)) := by decide

#print axioms five_label_adaptive_exact
#print axioms five_label_fixed_exact
#print axioms certified_five_label_exact
#print axioms no_early_posterior_certificate
#print axioms parity_signed_mass
#print axioms extra_label_gain_numerator
#print axioms full_five_routing_and_cover_conversion
#print axioms unanimous_both_thresholds

end FiniteAudit
