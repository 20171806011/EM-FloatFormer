import Lean
namespace Gate

-- Nonnegative integer cell masses, with a as the joint-correct mass.
theorem one_flip_interval (a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let p := a+b
    let q := a+c
    let n := a+b+c+d
    2 * max 0 (p+q-n) - q ≤ a-c ∧ a-c ≤ 2 * min p q - q := by
  omega

-- All coupling values between the two endpoints realize a valid table.
theorem interval_attainable (t p q n : Int)
    (hl : max 0 (p+q-n) ≤ t) (hu : t ≤ min p q) :
    0 ≤ t ∧ 0 ≤ p-t ∧ 0 ≤ q-t ∧ 0 ≤ n-p-q+t ∧
    t+(p-t)+(q-t)+(n-p-q+t)=n := by
  omega

theorem two_flip_exact (a b c d : Int) :
    a-d = (a+b)+(a+c)-(a+b+c+d) := by omega

theorem two_flip_majority (a b c d : Int)
    (hp : a+b+c+d ≤ 2*(a+b)) (hq : a+b+c+d ≤ 2*(a+c)) :
    d ≤ a := by omega

#print axioms one_flip_interval
#print axioms interval_attainable
#print axioms two_flip_exact
#print axioms two_flip_majority
end Gate
