import Std
namespace ClockBits

theorem plus_period (z m : Int) : (z+m)%m = z%m := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

/-- A double-length short arc has no wrap into the accepted short arc. -/
theorem short_arc_lift (m w z : Int)
    (hm : 2*w < m) (hz : -w ≤ z ∧ z ≤ 2*w) :
    z % m ≤ w ↔ (0 ≤ z ∧ z ≤ w) := by
  by_cases hn : 0 ≤ z
  · rw [Int.emod_eq_of_lt hn (by omega : z < m)]
    omega
  · have h := plus_period z m
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ z+m) (by omega : z+m < m)] at h
    omega

theorem modular_representatives (m x y q : Int) :
    (x%m + y%m - q%m)%m = (x+y-q)%m := by
  rw [Int.sub_emod (x+y) q, Int.add_emod x y, Int.sub_emod (x%m + y%m) (q%m),
      Int.emod_emod]

/-- Extrema of independently varying lifted cells fit in one acceptance arc. -/
theorem span_converse (m w lA uA lB uB q : Int)
    (hm : 2*w < m)
    (a : 0 ≤ lA ∧ lA ≤ uA ∧ uA ≤ w)
    (b : 0 ≤ lB ∧ lB ≤ uB ∧ uB ≤ w) (hq : 0 ≤ q ∧ q ≤ w)
    (lo : (lA+lB-q)%m ≤ w) (hi : (uA+uB-q)%m ≤ w) :
    (uA-lA)+(uB-lB) ≤ w := by
  have ha := (short_arc_lift m w (lA+lB-q) hm (by omega)).mp lo
  have hb := (short_arc_lift m w (uA+uB-q) hm (by omega)).mp hi
  omega

theorem interval_coding_works (r loA hiA loB hiB x y : Int) 
    (hx : loA ≤ x ∧ x ≤ hiA) (hy : loB ≤ y ∧ y ≤ hiB)
    (hspan : (hiA-loA)+(hiB-loB) ≤ 2*r) :
    -r ≤ x+y-(loA+loB+r) ∧ x+y-(loA+loB+r) ≤ r := by omega

/-- A nonempty subset of residues closed under the one-step successor
contains every residue. This is the cyclic boundary step. -/
theorem successor_closed_all (m : Int) (p : Int → Prop)
    (hm : 0 < m) (c : Int) (hc : p (c%m))
    (hs : ∀ z, p z → p ((z+1)%m)) : ∀ z, p (z%m) := by
  have hN : ∀ n : Nat, p ((c + n) % m) := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ k ih =>
      have h := hs _ ih
      rw [Int.add_emod ((c + (k:Int))%m) 1 m, Int.emod_emod,
          ← Int.add_emod (c + (k:Int)) 1 m] at h
      have h' : c+(k:Int)+1 = c+(k+1:Nat) := by omega
      rw [h'] at h
      exact h
  intro z
  let k := ((z-c)%m).toNat
  have hk : (k:Int) = (z-c)%m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h := hN k
  rw [hk, Int.add_emod c ((z-c)%m), Int.emod_emod, ← Int.add_emod c (z-c), show c+(z-c)=z by omega] at h
  exact h

theorem successor_boundary (m : Int) (p : Int → Prop) (hm : 0 < m)
    (i j : Int) (hI : p (i%m)) (hJ : ¬ p (j%m)) :
    ∃ z, p z ∧ ¬ p ((z+1)%m) := by
  classical
  apply Classical.byContradiction
  intro h
  apply hJ
  apply successor_closed_all m p hm i hI
  intro z hz
  exact Classical.byContradiction (fun hnext => h ⟨z,hz,hnext⟩)

theorem cardinal_growth (limit : Nat) (f : Nat → Nat)
    (hmono : ∀ j, f j ≤ f (j+1))
    (hstep : ∀ j, f j < limit → f j + 1 ≤ f (j+1)) :
    ∀ j, min limit (f 0+j) ≤ f j := by
  intro j
  induction j with
  | zero => omega
  | succ k ih =>
    have mo := hmono k
    by_cases h : f k < limit
    · have step := hstep k h
      omega
    · omega

def cap (m b : Nat) : Nat := (m + 2^b - 1)/(2^b)
def feasible (m r b₁ b₂ : Nat) : Bool := decide (cap m b₁ + cap m b₂ ≤ 2*r+2)
def fits (t : Nat) : Bool := ((List.range (t+1)).any
  (fun k => feasible 256 4 k (t-k)))

theorem exact_budget_256 : !fits 11 = true ∧ fits 12 = true := by decide
theorem example_pairs : feasible 256 4 5 7 = true ∧ feasible 256 4 6 6 = true
    ∧ feasible 256 4 7 5 = true ∧ feasible 256 4 8 4 = false := by decide

#print axioms successor_closed_all
#print axioms successor_boundary
#print axioms cardinal_growth
#print axioms plus_period
#print axioms short_arc_lift
#print axioms modular_representatives
#print axioms span_converse
#print axioms interval_coding_works
#print axioms exact_budget_256
#print axioms example_pairs
end ClockBits
