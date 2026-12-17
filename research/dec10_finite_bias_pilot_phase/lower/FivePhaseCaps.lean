import Std

/-! Ordered scalar certificates for the five-coordinate collision adversary.
Use explicit common scaling for rational data. The continuous transcript
induction and the real-to-rational transfer are documented separately. -/
set_option linter.unusedVariables false
namespace FivePhaseCaps

def h (a eta : Int) : Int := max 0 (a - eta)

private theorem excess2 (x y n w : Int) (hxy : x ≤ y) (hw : 0 ≤ w)
    (hy : y ≤ n+w) (hs : x+y ≤ 2*n+w) : h x n + h y n ≤ w := by
  simp only [h, Int.max_def]; split <;> split <;> omega

private theorem free2 (x y z n : Int) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : x ≤ n) (hxz : x+z ≤ 2*n) (hs : x+y+z ≤ 3*n) :
    x + h y n + h z n ≤ n := by
  simp only [h, Int.max_def]; split <;> split <;> omega

/-- First shot in (T,2T]: keep the c,d-chain and a,b free. -/
theorem initialLow (a b c d e n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hs : a+b+c+d+e ≤ 2*(n+w)) :
    h c n+h d n ≤ w ∧ b+h c n+h d n ≤ n := by
  constructor
  · apply excess2 <;> omega
  · apply free2 <;> omega

/-- First shot in (2T,3T]: keep b,c-chain, with a free. -/
theorem initialMiddle (a b c d e n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hs : a+b+c+d+e ≤ 3*(n+w)) :
    h b n+h c n ≤ w ∧ a+h b n+h c n ≤ n := by
  constructor
  · apply excess2 <;> omega
  · apply free2 <;> omega

/-- Cost at most 4T: weakest pair admits a corner. -/
theorem initialHigh (a b c d e n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hs : a+b+c+d+e ≤ 4*(n+w)) :
    h a n+h b n ≤ w := by
  apply excess2 <;> omega

/-- At a 5T budget some coordinate is a confusable singleton. -/
theorem initialLast (a b c d e t : Int) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hs : a+b+c+d+e ≤ 5*t) : a ≤ t := by omega

/-- Cheap residual L × square: if the largest amplitude is on the path,
fix its edge. The three remaining amplitudes p,q,r form a full cube. -/
theorem residualLargestPath (p q r y n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (hp : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hry : r ≤ y) (hs : p+q+r+y ≤ 2*(n+w)) :
    h q n+h r n ≤ w ∧ p+h q n+h r n ≤ n := by
  constructor
  · apply excess2 <;> omega
  · apply free2 <;> omega

/-- Otherwise v is largest, m=min(x,u), M=max(x,u); keep a prism in
cube (m,M,v) if the other path edge is fixed and M ≤ noise or y ≥ noise. -/
theorem residualLargestFree (m M y v n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (hm : 0 ≤ m) (hmM : m ≤ M) (hmy : m ≤ y)
    (hMv : M ≤ v) (hyv : y ≤ v) (hs : m+M+y+v ≤ 2*(n+w))
    (hbig : n+w < y+M) (hcase : M ≤ n ∨ n ≤ y) :
    h M n+h v n ≤ w ∧ m+h M n+h v n ≤ n := by
  rcases hcase with hlo|hhi
  · simp only [h, Int.max_def]; split <;> split <;> omega
  · simp only [h, Int.max_def]; split <;> split <;> omega

/-- Exceptional pendant construction when the other path edge is weak and
the smaller free coordinate is strong. -/
theorem residualPendant (x y u v n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hxy : x ≤ y) (hx : 0 ≤ x) (hy : y < n) (hu : n < u) (huv : u ≤ v)
    (hs : x+y+u+v ≤ 2*(n+w)) (hbig : n+w < y+u) :
    x+u ≤ n+w ∧ u-n ≤ w ∧ 2*n+w < x+y+u+v := by omega

/-- Medium residual: two same-family quiet alternatives or a cross square. -/
theorem residualMiddle (x y u v n w : Int) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hphase : 3*w ≤ 2*n) (hx : 0 ≤ x) (hu : 0 ≤ u) (hxy : x ≤ y)
    (huv : u ≤ v) (hs : x+y+u+v ≤ 3*(n+w)) :
    (n+w < x → u+v < n+w) ∧ (n+w < u → x+y < n+w) ∧
    (x ≤ n+w → u ≤ n+w → h x n+h u n ≤ w) := by
  refine ⟨by omega, by omega, ?_⟩
  intro hx' hu'
  by_cases hxu : x ≤ u
  · apply excess2 <;> omega
  · rw [Int.add_comm (h x n)]
    apply excess2 <;> omega

theorem residualLast (x y u v t : Int) (hxy : x ≤ y) (huv : u ≤ v)
    (hs : x+y+u+v ≤ 4*t) : x ≤ t ∨ u ≤ t := by omega

/-- Pendant budget 3T-η. In its middle band, either remove a single
over-threshold coordinate or retain a corner in the full 2-square. -/
theorem pendantMiddle (x y z n w : Int) (hw : 0 ≤ w) (hnw : w ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z ≤ 2*(n+w)-n) :
    (n+w < x → y+z < w) ∧ (n+w < y → x+z < w) ∧ (n+w < z → x+y < w) ∧
    (x ≤ n+w → y ≤ n+w → h x n+h y n ≤ w) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hx' hy'
  by_cases hxy : x ≤ y
  · apply excess2 <;> omega
  · rw [Int.add_comm (h x n)]
    apply excess2 <;> omega

theorem pendantLast (x y z n w : Int) (hn : 0 ≤ n)
    (hs : x+y+z ≤ 3*(n+w)-n) : x ≤ n+w ∨ y ≤ n+w ∨ z ≤ n+w := by omega

/-- In the medium all-vary exception at high B, the old chain order
(e,a,b,c,d) has centered radius strictly less than 4η/3 (and ≤ 3η/2).
The last two conjuncts protect the inherited same/cross sign checks. -/
theorem highFiveChain (a b c d e n : Int) (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (has : a ≤ n) (hp : 2*n < a+b) (hs : a+b+c+d+e ≤ 6*n) :
    let H := (b-n)+(c-n)+(d-n)+(e-n)
    3*H < 4*n ∧ 2*H ≤ 3*n ∧ H ≤ n+a ∧ H-(d-n) ≤ n ∧ n < b := by
  dsimp; omega

/-- Strong pair exception: choose weakest singleton and put the rest
in the second flip group, so the exact centered radius is h(a)+h(e). -/
theorem highAllVaryGroups (a b c d e n : Int) (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hp : 3*n < a+b) (hs : a+b+c+d+e ≤ 8*n) :
    n < a ∧ e ≤ 2*n ∧ 2*((a-n)+(e-n)) ≤ 3*n := by omega

end FivePhaseCaps

#print axioms FivePhaseCaps.initialLow
#print axioms FivePhaseCaps.initialMiddle
#print axioms FivePhaseCaps.initialHigh
#print axioms FivePhaseCaps.initialLast
#print axioms FivePhaseCaps.residualLargestPath
#print axioms FivePhaseCaps.residualLargestFree
#print axioms FivePhaseCaps.residualPendant
#print axioms FivePhaseCaps.residualMiddle
#print axioms FivePhaseCaps.residualLast
#print axioms FivePhaseCaps.pendantMiddle
#print axioms FivePhaseCaps.pendantLast
#print axioms FivePhaseCaps.highFiveChain
#print axioms FivePhaseCaps.highAllVaryGroups

