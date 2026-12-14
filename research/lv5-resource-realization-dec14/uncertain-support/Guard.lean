import Chance
/- The same noisy Bayesian endpoints can be strictly positive.
   A protected oriented inversion cell gives a directional slack.
   At one-write-per-view endpoints the two levels recover the exact
   order cone even though both endpoints are interior on each support. -/
namespace RobustRevision
set_option maxHeartbeats 1800000

def leftHigh (p q guard : Rat) := (1-q-guard, q-p+guard, guard, p-guard)

theorem pair_mass (p q k : Rat) :
    (1-q-k)+(q-p+k)+k+(p-k)=1 := by grind

theorem pair_margins (p q k : Rat) :
    k+(p-k)=p ∧ (q-p+k)+(p-k)=q := by grind

theorem paired_guard (p q k : Rat) :
    (0≤1-q-k ∧ 0≤q-p+k ∧ 0≤k ∧ 0≤p-k) ↔
      (p≤q+k ∧ k≤p ∧ q+k≤1 ∧ 0≤k) := by grind

theorem paired_positive (p q k : Rat) :
    (0<1-q-k ∧ 0<q-p+k ∧ 0<k ∧ 0<p-k) ↔
      (p<q+k ∧ k<p ∧ q+k<1 ∧ 0<k) := by grind

theorem endpoint_pair (p k : Rat) (h : 0<k ∧ k<p ∧ p+k<1) :
    0<1-p-k ∧ 0<p-p+k ∧ 0<k ∧ 0<p-k := by grind

theorem low_high_order (a c k x y : Rat) (hk : 0≤k) (hd : a+k<c)
    (hx : x=a ∨ x=c) (hy : y=a ∨ y=c) :
    x≤y+k ↔ x≤y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> grind

theorem positive_order_pair (a c k x y : Rat) (hk : 0<k ∧ k<a ∧ c+k<1)
    (hd : a<c) (hx : x=a ∨ x=c) (hy : y=a ∨ y=c) (g : x≤y) :
    0<1-y-k ∧ 0<y-x+k ∧ 0<k ∧ 0<x-k := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> grind

theorem normalized_noisy_bridge (p q c : Rat) (hp : p≠0) :
    p*(c*q*p⁻¹)=c*q := by
  have g := Rat.mul_inv_cancel p hp
  grind

theorem scalar_margin (x y k : Rat) (hx : x≤y+k) (hy : y≤x+k) :
    -k≤x-y ∧ x-y≤k := by grind

end RobustRevision
