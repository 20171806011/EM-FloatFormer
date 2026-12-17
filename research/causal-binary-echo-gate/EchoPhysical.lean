import EchoBound
open Finset
noncomputable section
namespace Echo
open scoped Classical

def channel (w : ℝ) (t u : Bool) : ℝ :=
  if u = t then 1 - w else w

def readRisk (w : ℝ) (q : Bool) (d : Bool → Bool) : ℝ :=
  (∑ t, ∑ u, channel w t u * (if d u = t ^^ q then 0 else 1)) / 2

theorem bayes_read {w : ℝ} (hw : w ≤ 1/2) (q : Bool) (d : Bool → Bool) :
    w ≤ readRisk w q d := by
  cases q <;> cases ht : d true <;> cases hf : d false <;>
    norm_num [readRisk,Fintype.sum_bool,channel,ht,hf] <;> linarith

theorem read_attains (w : ℝ) (q : Bool) :
    readRisk w q (fun u => u ^^ q) = w := by
  cases q <;> norm_num [readRisk,Fintype.sum_bool,channel]

theorem cue_policy (r f d : Bool) :
    ((d ^^ r) = (f ^^ r)) ↔ d = f := by
  cases r <;> cases f <;> cases d <;> decide

theorem unit_sign {u : ℝ} (hu : u * u = 1) :
    sgn (decide (u < 0)) = u := by
  have h : (u - 1) * (u + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · rw [show u = 1 by linarith]
    norm_num [sgn]
  · rw [show u = -1 by linarith]
    norm_num [sgn]

variable {n : ℕ}

def part (A : Finset (Fin n)) (x y : Bits n) := ∏ i ∈ A, sgn (x i && y i)
def partBit (A : Finset (Fin n)) (x y : Bits n) := decide (part A x y < 0)

theorem part_sign (A : Finset (Fin n)) (x y : Bits n) :
    sgn (partBit A x y) = part A x y := by
  apply unit_sign
  simp only [part,← prod_mul_distrib,sgn_sq,prod_const_one]

def preferred (x y : Bits n) (b : Bool) : Bool := b ^^ partBit univ x y

theorem preferred_sign (x y : Bits n) (b : Bool) :
    sgn (preferred x y b) = walsh x y * sgn b := by
  rw [preferred,sgn_xor,part_sign,mul_comm]
  rfl

theorem loss_identity (g : ℝ) (x y : Bits n) (b d : Bool) :
    (if d = preferred x y b then 0 else g) =
      g * (1 - walsh x y * sgn b * sgn d) / 2 := by
  rw [← preferred_sign]
  cases preferred x y b <;> cases d <;> norm_num [sgn]

def regret (g k : ℝ) (x y : Bits n) (b : Bool) (z : Bits n) (d : Bool) :=
  if d = preferred x y b then 0 else if x = z then g else k

def restart (A : Finset (Fin n)) (c : Bool) (y : Bits n) (b : Bool) (z : Bits n) :=
  b ^^ (c ^^ partBit Aᶜ z y)

theorem restart_diagonal (A : Finset (Fin n)) (x y : Bits n) (b : Bool) :
    restart A (partBit A x y) y b x = preferred x y b := by
  have hinj : Function.Injective sgn := by
    intro i j h
    cases i <;> cases j <;> norm_num [sgn] at *
  apply hinj
  rw [preferred_sign,restart,sgn_xor,sgn_xor,part_sign,part_sign,mul_comm]
  unfold part walsh
  rw [prod_mul_prod_compl]

theorem one_cut (A : Finset (Fin n)) (x y z : Bits n) (b : Bool)
    (g k : ℝ) (hk : 0 ≤ k) :
    regret g k x y b z (restart A (partBit A x y) y b z) ≤ k := by
  unfold regret
  by_cases h : x = z
  · subst z
    simpa only [restart_diagonal,ite_true] using hk
  · rw [ite_eq_right h]
    split
    · exact hk
    · exact le_rfl

theorem diagonal_forces (x y : Bits n) (b : Bool) (d : Bool → Bool)
    {g k : ℝ} (hg : 0 < g)
    (h : (regret g k x y b x (d false) + regret g k x y b x (d true)) / 2 < g / 2) :
    ∀ r, d r = preferred x y b := by
  unfold regret at h
  simp only [ite_true] at h
  by_cases hf : d false = preferred x y b <;>
    by_cases ht : d true = preferred x y b <;> simp only [hf,ht,ite_true,ite_false] at h
  · intro r; cases r <;> assumption
  all_goals linarith

theorem separates (x z : Bits n) (hne : x ≠ z) :
    ∃ y, preferred x y false ≠ preferred z y false := by
  by_contra! same
  have eq (y : Bits n) : walsh x y = walsh z y := by
    have hh := congrArg sgn (same y)
    rw [preferred_sign,preferred_sign] at hh
    simpa [sgn] using hh
  have h0 := walsh_orthogonal n x z
  have h1 := walsh_orthogonal n z z
  simp only [eq,ite_eq_right hne] at h0
  simp only [ite_true,h0] at h1
  exact ne_of_lt (show (0 : ℝ) < Fintype.card (Bits n) from
    Nat.cast_pos.mpr Fintype.card_pos) h1

theorem collision {K : Type} (e : Bits n → K)
    (d : K → Bits n → Bool → Bits n → Bool → Bool)
    (diag : ∀ x y b r, d (e x) y b x r = preferred x y b)
    (x z : Bits n) (hne : x ≠ z) (he : e x = e z) (g k : ℝ) :
    ∃ y, ∀ r, regret g k x y false z (d (e x) y false z r) = k := by
  obtain ⟨y,hy⟩ := separates x z hne
  exact ⟨y, fun r => by simp only [regret,he,diag,ite_eq_right hy.symm,ite_eq_right hne]⟩

end Echo

#print axioms Echo.bayes_read
#print axioms Echo.read_attains
#print axioms Echo.cue_policy
#print axioms Echo.unit_sign
#print axioms Echo.part_sign
#print axioms Echo.preferred_sign
#print axioms Echo.loss_identity
#print axioms Echo.restart_diagonal
#print axioms Echo.one_cut
#print axioms Echo.diagonal_forces
#print axioms Echo.separates
#print axioms Echo.collision
