import Gate

/- Algebra of the one-optional-read exact frontier. Integrals are evaluated
   in the accompanying paper. Rat stands for the resulting normalized masses. -/
namespace CausalGate
set_option maxHeartbeats 3000000

def gain (z : Rat) : Rat := z - z*z + z*z*z/3
def envelope (s a : Rat) : Rat := gain s - s*a*a/3
def slope (s a : Rat) : Rat := (1-s)*(1-s)-a*a
def baseRisk (rho : Rat) : Rat := 1/2-rho/4
def frontier (rho s a : Rat) : Rat := baseRisk rho - rho*envelope s a/4

theorem terminal_identity (x z w rho : Rat) (hx : x*x = 1) :
    (1+x*rho*z)*(1+x*rho*w) = 1+rho*rho*z*w+x*rho*(z+w) := by grind

theorem posterior_seen (z : Rat) :
    ((1+z)*(1+z)+(1-z)*(1-z))/4 = (1+z*z)/2 := by grind

theorem centered_gain (z : Rat) (h : 0 ≤ z) :
    1+z*z-2*z.abs = (1-z)*(1-z) := by
  rw [Rat.abs_of_nonneg h]; grind

theorem tail_exchange (x y s : Rat) (hy : y ≤ 1)
    (hxs : x ≤ s) (hsy : s ≤ y) :
    (1-y)*(1-y) ≤ (1-s)*(1-s) ∧ (1-s)*(1-s) ≤ (1-x)*(1-x) := by
  have := Rat.mul_nonneg (show 0 ≤ y-s by grind) (show 0 ≤ 2-y-s by grind)
  have := Rat.mul_nonneg (show 0 ≤ s-x by grind) (show 0 ≤ 2-s-x by grind)
  grind

theorem cubic_support (x a : Rat) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a*a*a + 3*a*a*(x-a) ≤ x*x*x := by
  have := Rat.mul_nonneg (sq_nn (x-a)) (show 0 ≤ x+2*a by grind)
  grind

theorem cell_support (cells : List Rat) (a : Rat)
    (hx : ∀ x ∈ cells, 0 ≤ x) (ha : 0 ≤ a) :
    3*a*a*tot cells id - 2*a*a*tot cells (fun _ => a) ≤ tot cells (fun x => x*x*x) := by
  induction cells with
  | nil => simp only [tot]; grind
  | cons x xs ih =>
    have h := ih (fun u hu => hx u (by simp [hu]))
    have := cubic_support x a (hx x (by simp)) ha
    simp only [tot,id]; grind

theorem tangent (z s : Rat) (hz : z ≤ 1) (hs : s ≤ 1) :
    gain z ≤ gain s + (1-s)*(1-s)*(z-s) := by
  have := Rat.mul_nonneg (sq_nn (z-s)) (show 0 ≤ 3-z-2*s by grind)
  unfold gain; grind

theorem use_cells (z s a reward : Rat) (cells : List Rat)
    (hz : z ≤ 1) (hs : s ≤ 1) (ha : 0 ≤ a)
    (hx : ∀ x ∈ cells, 0 ≤ x) (hz' : tot cells id = z)
    (hs' : tot cells (fun _ => a) = s)
    (hr : reward ≤ gain z - tot cells (fun x => x*x*x)/3) :
    reward ≤ envelope s a + slope s a * (z-s) := by
  have h := cell_support cells a hx ha
  rw [hz',hs'] at h
  have ht := tangent z s hz hs
  unfold envelope slope; grind

theorem slope_nonnegative (s a : Rat) (ha : 0 ≤ a) (ha' : s+a ≤ 1) :
    0 ≤ slope s a := by
  have := Rat.mul_nonneg (show 0 ≤ 1-s-a by grind) (show 0 ≤ 1-s+a by grind)
  unfold slope; grind

theorem slope_saturated (s a : Rat) (ha : s+a=1) :
    slope s a = 0 := by unfold slope; grind

theorem mix_lower {X : Type} (xs : List X) (p cost value : X → Rat)
    (v price cap : Rat) (hp : law xs p) (hn : 0 ≤ price)
    (h : ∀ x ∈ xs, v + price*(cap-cost x) ≤ value x)
    (hc : avg xs p cost ≤ cap) :
    v ≤ avg xs p value := by
  have hw := avg_mono xs p (fun x => (v+price*cap)+(-price)*cost x) value hp
    (fun x hx => by have := h x hx; grind)
  rw [avg_affine _ _ _ _ _ hp] at hw
  have := Rat.mul_le_mul_of_nonneg_left hc hn
  grind

theorem cap_point (rho s a reward z loss b : Rat)
    (hr : 0 ≤ rho) (hb : b=s ∨ slope s a=0)
    (h : reward ≤ envelope s a + slope s a * (z-s))
    (hl : baseRisk rho - rho*reward/4 ≤ loss) :
    frontier rho s a + (rho*slope s a/4)*(b-z) ≤ loss := by
  have hs : slope s a * (b-z) = slope s a * (s-z) := by rcases hb with t|t <;> rw [t] <;> grind
  have ht : (rho*slope s a/4)*(b-z) = (rho*slope s a/4)*(s-z) := by grind
  have := Rat.mul_le_mul_of_nonneg_left h hr
  unfold frontier; rw [ht]; grind

theorem zero_cost_bound (rho s a b : Rat)
    (hr : 0 ≤ rho) (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : b=s ∨ slope s a=0) :
    frontier rho s a + (rho*slope s a/4)*b ≤ baseRisk rho := by
  have hh : 0 ≤ s*s*(3-2*s) := Rat.mul_nonneg (sq_nn s) (by grind)
  have hi := Rat.mul_nonneg hs (sq_nn a)
  have gt : 0 ≤ envelope s a - slope s a * b := by
    rcases hb with t|t
    · rw [t]; unfold envelope gain slope; grind
    · have : slope s a * b = slope s a * s := by grind
      rw [this]; unfold envelope gain slope; grind
  have := Rat.mul_nonneg hr gt
  unfold frontier; grind

theorem margin_upper (v base price b loss delta : Rat) (hd : 0 ≤ delta)
    (h : (1-delta)*(v+price*b) - price*b ≤ loss)
    (hb : v + price*b ≤ base) : v-loss ≤ delta*base := by
  have := Rat.mul_le_mul_of_nonneg_left hb hd
  grind

theorem equal_cells (n a s : Rat) (h : n*a=s) :
    gain s - n*(a*a*a)/3 = envelope s a := by unfold envelope; grind

theorem risk_anchor :
    frontier (3/4) (1/2) (1/4) = 133/512 ∧
    frontier (3/4) (1/2) (1/2) = 17/64 ∧
    baseRisk (3/4) = 5/16 := by unfold frontier baseRisk envelope gain; grind

end CausalGate
