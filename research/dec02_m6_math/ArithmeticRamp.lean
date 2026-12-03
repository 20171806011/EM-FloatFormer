import ParallelADC

/-! A one-state k-lane arithmetic ramp. No threshold, branch, or output lookup
array is an argument of the program. The public clock supplies the block number. -/
namespace M6.ArithmeticRamp
open ParallelADC

private def digit : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k+1, bits => if bits (Fin.last k) then k+1 else digit k (fun i => bits i.castSucc)

private theorem digit_grid (k b x : ℕ) (bits : Fin k → Bool)
    (hbits : ∀ i, bits i = true ↔ b + i.val + 1 ≤ x) :
    digit k bits = min k (x - b) := by
  induction k with
  | zero => simp [digit]
  | succ k ih =>
    simp only [digit]
    rw [ih (fun i => bits i.castSucc) (fun i => hbits i.castSucc)]
    by_cases h : bits (Fin.last k) = true
    · have hle : b + k + 1 ≤ x := (hbits (Fin.last k)).mp h
      rw [ite_eq_left h]; omega
    · have hlt : ¬ b + k + 1 ≤ x := fun hle => h ((hbits (Fin.last k)).mpr hle)
      rw [ite_eq_right h]; omega

/-- Base A and stride Δ can be applied by a common calibrated threshold DAC.
The rank comparator below uses A=0, Δ=1. -/
def ramp (k T : ℕ) : Reader k 1 ℕ ℕ where
  initial := 0
  threshold j _ i := j*k+i.val+1
  branch j _ bits :=
    let d := digit k bits
    if d < k then .inr (j*k+d) else .inl 0
  finish _ := T*k

private theorem during (k T x j : ℕ) :
    run (ramp k T) x j = if x < j*k then .inr x else .inl 0 := by
  induction j with
  | zero => simp [run,ramp]
  | succ j ih =>
    rw [run,ih,Nat.succ_mul]
    by_cases past : x < j*k
    · simp [past,show x < j*k+k by omega]
    · simp only [ite_eq_right past]
      have hbits : ∀ i : Fin k, decide ((ramp k T).threshold j 0 i ≤ x) = true ↔ j*k+i.val+1 ≤ x :=
        fun _ => decide_eq_true_iff
      change (if digit k (fun i => decide ((ramp k T).threshold j 0 i ≤ x)) < k then
        Sum.inr (j*k + digit k (fun i => decide ((ramp k T).threshold j 0 i ≤ x))) else Sum.inl 0) = _
      rw [digit_grid k (j*k) x _ hbits]
      by_cases h : x-j*k < k
      · have hd : min k (x-j*k) = x-j*k := Nat.min_eq_right (by omega)
        simp [hd,h,show x < j*k+k by omega,show j*k+(x-j*k) = x by omega]
      · simp [Nat.min_eq_left (by omega : k ≤ x-j*k),show ¬ x < j*k+k by omega]

theorem arithmetic_ramp (k T x : ℕ) :
    ParallelADC.read (ramp k T) x T = min x (T*k) := by
  unfold ParallelADC.read
  rw [during]
  by_cases h : x < T*k
  · simp [h,Nat.min_eq_left h.le]
  · simp [h,ramp,Nat.min_eq_right (by omega : T*k ≤ x)]

theorem zero_state_optimal (k T : ℕ) :
    capacity k 0 T = T*k+1 := by
  induction T with
  | zero => simp [capacity, budget]
  | succ T ih =>
    change budget k 1 T + k * live k 1 T + 1 = (T+1)*k+1
    change budget k 1 T + 1 = T*k+1 at ih
    simp only [live, Nat.min_eq_right (Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos k))),
      Nat.mul_one, Nat.succ_mul]
    omega

#print axioms arithmetic_ramp
#print axioms zero_state_optimal
end M6.ArithmeticRamp

