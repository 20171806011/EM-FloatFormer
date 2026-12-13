import Seats
noncomputable section
namespace Gate

abbrev Cell (K : ℕ) := Fin K × Bool

-- One private index. The paid set is a function of index and gate only;
-- the exceptional arm can be reached only when the neutral probe is bought.
structure Rule (A : Type) (K : ℕ) where
  enter : Fin K → Bool
  paid : Finset (Cell K)
  allowed : ∀ x ∈ paid, enter x.1=true
  high : Cell K → Arm A
  low : Cell K → Arm A

variable {I A : Type} {K : ℕ} (G : Game I A) (c : Quote A)
variable (r a : ℝ) (P : Rule A K)

def act (f : Cell K → Arm A) (x : Cell K) : Arm A :=
  if P.enter x.1 then f x else .stop 0

def takeAt (i : I) (x : Cell K) : ℝ :=
  let h := branch G c i x.2 (act P P.high x)
  let l := branch G c i x.2 (act P P.low x)
  h + (if x ∈ P.paid then r*(l-h)-a*U G else 0) -
    (if P.enter x.1 then c.start else 0)

def turnover (i : I) := ∑ x,takeAt G c r a P i x

variable [Fintype A]
def clears (G : Game I A) (K : ℕ) (r a : ℝ) : Prop :=
  ∃ margin : ℝ, 0 < margin ∧ ∀ c : Quote A, ∃ P : Rule A K,
    ∀ i, (Fintype.card (Cell K):ℝ)*(W G c i-U G)+margin ≤ turnover G c r a P i

def cutoff (m r : ℝ) := if 0 < r then 1/(m-1+1/r+1/(1-r)) else 0

theorem cell_count (K : ℕ) : Fintype.card (Cell K)=2*K := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]

theorem cell_lower (h : 0 < K) : (2:ℝ) ≤ Fintype.card (Cell K) := by
  rw [cell_count]
  exact_mod_cast (show 2 ≤ 2*K by omega)

omit [Fintype A] in
theorem receipt_marginal (r : ℝ) :
    (1/2:ℝ)*(1-r) + (1/2)*r=1/2 ∧ (1/2:ℝ)*r + (1/2)*(1-r)=1/2 := by
  constructor <;> ring

variable {m : ℝ}

theorem positive_cut (b : 2 ≤ m) (p : 0 < r) (q : r ≤ 1/2) :
    0 < cutoff m r ∧ cutoff m r*(m-1+1/r+1/(1-r))=1 := by
  have d : 0 < 1-r := by linarith
  have h : 0 < m-1+1/r+1/(1-r) := by
    have : 0 < m-1 := by linarith
    positivity
  rw [cutoff,ite_eq_left p]
  exact ⟨by positivity,one_div_mul_cancel h.ne'⟩

theorem repeat_cut (b : 2 ≤ m) (p : 0 < r) (q : r ≤ 1/2) :
    r/(1+2*r*m) ≤ cutoff m r := by
  have d : 0 < 1-r := by linarith
  have l : 0 < m := by linarith
  have h : 0 < m-1+1/r+1/(1-r) := by
    have : 0 < m-1 := by linarith
    positivity
  have f : 1/(1-r) ≤ 2 := (div_le_iff₀ d).mpr (by linarith)
  rw [cutoff,ite_eq_left p,div_le_div_iff₀ (by positivity) h]
  linarith only [mul_le_mul_of_nonneg_left (show 1/(1-r) ≤ m+1 by linarith) p.le,
    mul_one_div_cancel p.ne']

theorem cap_nonneg (b : 2 ≤ m) (q : r ≤ 1/2) : 0 ≤ cutoff m r := by
  rcases le_or_gt r 0 with v|v
  · rw [cutoff,ite_eq_right (not_lt.mpr v)]
  exact (positive_cut r b v q).1.le

end Gate
end

#print axioms Gate.cell_count
#print axioms Gate.cell_lower
#print axioms Gate.receipt_marginal
#print axioms Gate.positive_cut
#print axioms Gate.repeat_cut
#print axioms Gate.cap_nonneg
