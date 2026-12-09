import Std
namespace ModeExchange

def walk {X : Type} (next : X→X) : Nat→X→X
  | 0,i => i
  | n+1,i => next (walk next n i)

theorem carry_difference {X : Type} (next : X→X) (diff : X→Bool)
    (h : ∀ i, diff i=true → diff (next i)=true) (i : X) (k : Nat) :
    diff i=true → diff (walk next k i)=true := by
  intro in0
  induction k with
  | zero => exact in0
  | succ k ih => exact h _ ih

/-- A forward implication is equality on an edge that returns around a cycle. -/
theorem constant_cycle_edge {X : Type} (next : X→X) (diff : X→Bool)
    (h : ∀ i, diff i=true → diff (next i)=true)
    (i : X) (k : Nat) (returns : walk next k (next i)=i) :
    diff i=diff (next i) := by
  cases a : diff i <;> cases b : diff (next i)
  · rfl
  · have g := carry_difference next diff h (next i) k b
    rw [returns,a] at g
    contradiction
  · have g := h _ a
    rw [b] at g
    contradiction
  · rfl

theorem hard_reachable_kills {X : Type} (next : X→X) (diff : X→Bool)
    (h : ∀ i, diff i=true → diff (next i)=true)
    (i : X) (k : Nat) (hard : diff (walk next k i)=false) :
    diff i=false := by
  cases v : diff i
  · rfl
  · have eq1 := carry_difference next diff h i k v
    rw [hard] at eq1
    contradiction

/-- The compatible binary target agrees on each proxy fiber, hence it factors
through the two proxy values as an ordinary deterministic readout. -/
theorem factors_through_proxy {X : Type} (target proxy : X→Bool)
    (same : ∀ x y, proxy x=proxy y → target x=target y) :
    ∃ out : Bool→Bool, ∀ x, target x=out (proxy x) := by
  classical
  let out : Bool→Bool := fun b => decide (∃ x, proxy x=b ∧ target x=true)
  refine ⟨out,?_⟩
  intro x
  cases hx : target x
  · apply Eq.symm
    apply decide_eq_false
    rintro ⟨y,hy,htrue⟩
    have eq := same y x hy
    rw [hx,htrue] at eq
    contradiction
  · apply Eq.symm
    exact decide_eq_true ⟨x,rfl,hx⟩

/-- Unnormalized two-state likelihood overlap when a drift flip is shared
by the whole read block. Summing this identity gives δ+(1−2δ)τ. -/
theorem mixed_overlap (den e x y : Nat) (he : 2*e≤den) :
    min ((den-e)*x+e*y) ((den-e)*y+e*x) =
      e*(x+y)+(den-2*e)*min x y := by
  let s := den-2*e
  have eq : den-e=e+s := by dsimp [s]; omega
  have l : (den-e)*x+e*y=e*(x+y)+s*x := by
    rw [eq,Nat.add_mul,Nat.mul_add]
    omega
  have r : (den-e)*y+e*x=e*(x+y)+s*y := by
    rw [eq,Nat.add_mul,Nat.mul_add]
    omega
  rw [l,r]
  change min (e*(x+y)+s*x) (e*(x+y)+s*y)=e*(x+y)+s*min x y
  by_cases h : x≤y
  · rw [Nat.min_eq_left h,
      Nat.min_eq_left (Nat.add_le_add_left (Nat.mul_le_mul_left s h) _)]
  · have hh : y≤x := by omega
    rw [Nat.min_eq_right hh,
      Nat.min_eq_right (Nat.add_le_add_left (Nat.mul_le_mul_left s hh) _)]

#print axioms factors_through_proxy
#print axioms mixed_overlap

def wiredXor (bit0 bit1 : Bool) := xor bit0 bit1

theorem crossed_two_mode_decode (x0 x1 : Bool) :
    (xor (wiredXor x0 x1) x1 = x0) ∧ (xor (wiredXor x0 x1) x0 = x1) := by
  cases x0 <;> cases x1 <;> decide

def twinPairs (i : Nat) : Nat := if i%2=0 then i+1 else i-1
def okMask (h m : Nat) : Bool :=
  (List.range 4).all (fun i => !(m.testBit i) || (!(h.testBit i) && m.testBit (twinPairs i)))
def expectedMask (h m : Nat) : Bool :=
  ((m.testBit 0)==(m.testBit 1)) && ((m.testBit 2)==(m.testBit 3)) &&
  (!m.testBit 0 || (!h.testBit 0 && !h.testBit 1)) &&
  (!m.testBit 2 || (!h.testBit 2 && !h.testBit 3))

theorem two_cycles_all_masks :
    (List.range 16).all (fun h => (List.range 16).all (fun m => okMask h m == expectedMask h m)) = true := by
  decide

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allWords n).flatMap (fun w => [false::w,true::w])

def majorityErrorTwiceNumerator (q p d : Nat) : Nat :=
  ((allWords q).map (fun w =>
    let k := (w.filter id).length
    let wt := p^k*(d-p)^(q-k)
    (if q<2*k then 2 else if q==2*k then 1 else 0)*wt)).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
/-- Before seven matched iid quarter-crossover reads, 1/10 is unattainable;
at seven the symmetric majority rule meets the target. -/
theorem seven_matched_reads :
    ((List.range 7).all (fun q => decide (2*4^q < 10*majorityErrorTwiceNumerator q 1 4)) = true) ∧
    10*majorityErrorTwiceNumerator 7 1 4 ≤ 2*4^7 := by decide

/-- (1/8)+(3/4)(1/6)=1/4, but 1/8>1/10. Integer cross-multiplied. -/
theorem equal_marginal_different_floor :
    1*3+3 = 6 ∧ 6*4 = 24 ∧ 8<10 := by decide

#print axioms carry_difference
#print axioms constant_cycle_edge
#print axioms hard_reachable_kills
#print axioms crossed_two_mode_decode
#print axioms two_cycles_all_masks
#print axioms seven_matched_reads
#print axioms equal_marginal_different_floor
end ModeExchange
