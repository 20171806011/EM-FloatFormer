import Potential

namespace Ordinal
set_option maxHeartbeats 3000000

/-- A neighboring word-score can lie inside a different wording orbit. -/
theorem next_anchor (a b c e : Int) (h : c≤b) (g : b≤a+e) :
    c≤a+e := by omega

theorem chain_distance (a : Nat → Int) (k : Nat) (tol : Int)
    (h : ∀ i < k, a (i+1)≤a i+tol) : a k≤a 0+(k:Int)*tol := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun i hi => h i (by omega))
    have h1 := h n (by omega)
    have hN : (Nat.succ n : Int) = (n:Int)+1 := by omega
    rw [hN,Int.add_mul,Int.one_mul]
    omega

/-- The first compare inversion already costs half a confidence step. -/
theorem direct_gap (p c a b ell : Int)
    (hx : p-ell≤a) (hy : b≤c+ell) (h : a≤b) : p-c≤2*ell := by omega

/-- A long chain costs only the path length in spectator tolerances. -/
theorem far_gap (p c a b ell tol : Int) (k : Nat)
    (hx : p-ell≤a) (hy : b≤c+ell)
    (h : a≤b+(k:Int)*tol) : p-c≤2*ell+(k:Int)*tol := by omega

theorem collapse (a b c d : Int) (h1 : a≤b) (h2 : b≤c) (h3 : c≤d)
    (he : a=d) : a=b ∧ b=c ∧ c=d := by omega

def forecast (p scale : Int) (bit : Bool) := if bit then p else scale-p

theorem same_polarity (a b s t : Int)
    (ha : 2*a>s) (hb : 2*b>s) (hc : t=s) (i : Bool) :
    decide (2*forecast a s i > t) = decide (2*forecast b s i > t) := by
  cases i <;> unfold forecast <;> split <;> simp_all <;> omega

/-- Weighted Brier reduction, without real divisions or analytic assumptions. -/
theorem brier_cost (p n g : Int) :
    p*(n-g)^2+(n-p)*g^2 -
      (p*(n-p)^2+(n-p)*p^2) = n*(p-g)^2 := by grind

theorem variance_pair (a b x : Int) :
    2*((x-a)^2+(x-b)^2) = (a-b)^2+(2*x-a-b)^2 := by grind

/-- When posterior intervals separate by more than the entire path slack,
    no recalibrator fitting those intervals can satisfy the constraints. -/
theorem certificate (d : A → A → Int) (lp up q : A → Int)
    (h : ok d lp up q) (i j:A) (r : Int)
    (l : lp j ≤ q j+r) (u : q i-r ≤ up i) :
    lp j-up i ≤ d i j+2*r := by
  have h2 := h.2 i j
  omega

theorem prospective_reject (d : A → A → Int)
    (q post lower upper : A → Int) (r : Int)
    (bound : ∀ a, lower a≤post a ∧ post a≤upper a)
    (close : ∀ a, post a-r≤q a ∧ q a≤post a+r)
    (legal : ∀ i j, q j≤q i+d i j)
    (i j : A) : lower j-upper i≤d i j+2*r := by
  have l := (bound j).1
  have u := (bound i).2
  have h := legal i j
  have c := (close j).1
  have k := (close i).2
  omega

end Ordinal

