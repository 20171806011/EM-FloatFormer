import Ring
namespace Weave
open TapeGap
noncomputable section
variable {d m n L T j r H s w : ℕ} {F : Word → Bool} {f : Colors m L}

/-- Inclusive bounds, not an equality claim for the deterministic minimum. -/
structure Band (d T : ℕ) (F : Word → Bool) (H m : ℕ) : Prop where
  floor : ∀ w, Det d T F w → H^d+1≤w
  iid : ∀ w, Iid d T F w ↔ H^d+1≤w
  ceiling : ∀ w, H^d+2^(m*d)≤w → Det d T F w

theorem ring_band (h : Layout m L) (win : Windows f r) (l : r≤n)
    (span : (n+1)*760≤L-1) (p : 0<d) :
    Band d (m+L+n) (target h f) (m*L+1) m := by
  have full := ring_full h win (le_refl _) l
  have mp := h.count
  have room := h.room
  constructor
  · intro w ok
    rw [←live_count]
    exact exact_floor p full ok
  · intro w
    rw [←live_count]
    constructor
    · exact fresh_floor p full
    · intro budget
      rw [show m+L+n=m+(L-1)+(n+1) by omega]
      exact fresh_roof _ (ring_guard h f) p (by omega) span budget
  · intro w budget
    apply exact_roof (ring h f) p (by omega) (by omega)
    rwa [live_count]

def Price (P : ℕ → Prop) (b : ℕ) := ∀ k, P (2^k) ↔ b≤k

theorem price_of_interval {P : ℕ → Prop} {b a z : ℕ} (pos : 0<b)
    (floor : ∀ k, P k → a≤k) (ceiling : ∀ k, z≤k → P k)
    (lo : 2^(b-1)<a) (hi : z≤2^b) : Price P b := by
  intro k
  constructor
  · intro ok
    by_contra! small
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (show k≤b-1 by omega)
    exact (not_le_of_gt lo) ((floor _ ok).trans h)
  · intro enough
    exact ceiling _ (hi.trans (Nat.pow_le_pow_right (by decide) enough))

theorem band_price (b : Band d T F H m) {k : ℕ} (pos : 0<k)
    (lo : 2^(k-1)<H^d+1) (hi : H^d+2^(m*d)≤2^k) :
    Price (Iid d T F) k ∧ Price (Det d T F) k := by
  have one : 0<(2:ℕ)^(m*d) := by positivity
  exact ⟨price_of_interval pos (fun w => (b.iid w).mp) (fun w => (b.iid w).mpr) lo
    (by omega),price_of_interval pos b.floor b.ceiling lo hi⟩

theorem one_bit_at_most (b : Band d T F H m) (small : 2^m≤H)
    (paid : Iid d T F (2^s)) : Det d T F (2^(s+1)) := by
  have c := (b.iid _).mp paid
  have le := Nat.pow_le_pow_left small d
  apply b.ceiling
  rw [pow_mul,pow_succ]
  omega

theorem above_dyadic (b : Band d T F (2^s) m) (small : m≤s) :
    Price (Iid d T F) (s*d+1) ∧ Price (Det d T F) (s*d+1) := by
  apply band_price b (by omega)
  · rw [Nat.add_sub_cancel,pow_mul];omega
  · have c := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul_right d small)
    rw [pow_succ,←pow_mul];omega

theorem binomial (H d : ℕ) :
    (H+1)^(d+1)≤H^(d+1)+(d+1)*(H+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have m := Nat.mul_le_mul_right H ih
    have z := Nat.mul_le_mul_left (d+1) (Nat.mul_le_mul_left ((H+1)^d) (Nat.le_succ H))
    rw [←pow_succ] at z
    calc
      _ = (H+1)^(d+1)*H+(H+1)^(d+1) := by rw [pow_succ _ (d+1),Nat.mul_succ]
      _ ≤ (H^(d+1)+(d+1)*(H+1)^d)*H+(H+1)^(d+1) := Nat.add_le_add_right m _
      _ ≤ _ := by rw [Nat.add_mul,←pow_succ,mul_assoc,Nat.succ_mul (d+1)];omega

theorem below_hi (h : H+1=2^s) (small : 2*m≤s) (many : 2≤d) :
    H^d+2^(m*d)≤2^(s*d) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have a := Nat.mul_le_mul_right t small
  have u : m ≤ m*t := Nat.le_mul_of_pos_right _ (by omega)
  have order : m*(t+1)≤s*t := by rw [Nat.mul_succ];rw [Nat.mul_assoc] at a;omega
  have z := Nat.pow_le_pow_right (n:=2) (by decide) order
  rw [pow_mul,pow_mul] at z
  rw [pow_mul 2 s,←h,pow_succ,pow_succ (H+1),Nat.mul_succ]
  rw [←h,←pow_mul] at z
  exact Nat.add_le_add (Nat.mul_le_mul_right H (Nat.pow_le_pow_left (Nat.le_succ H) t)) z

theorem below_lo (h : H+1=2^s) (many : 2≤d) (few : 2*d≤H+1) (pos : 0<s) :
    2^(s*d-1)<H^d+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have a := binomial H t
  have c := Nat.mul_le_mul_right ((H+1)^t) few
  rw [Nat.mul_assoc,←pow_succ'] at c
  have same : 2^(s*(t+1)-1)*2=(H+1)^(t+1) := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1≤s*(t+1) from Nat.mul_pos pos (by omega)),pow_mul,h]
  rw [Nat.succ_eq_add_one t] at c ⊢
  omega

theorem below_dyadic (b : Band d T F H m) (h : H+1=2^s) (small : 2*m≤s)
    (many : 2≤d) (few : 2*d≤H+1) (pos : 0<s) :
    Price (Iid d T F) (s*d) ∧ Price (Det d T F) (s*d) :=
  band_price b (Nat.mul_pos pos (by omega)) (below_lo h many few pos) (below_hi h small many)

#print axioms ring_band
#print axioms price_of_interval
#print axioms band_price
#print axioms one_bit_at_most
#print axioms above_dyadic
#print axioms binomial
#print axioms below_hi
#print axioms below_lo
#print axioms below_dyadic
end
end Weave
