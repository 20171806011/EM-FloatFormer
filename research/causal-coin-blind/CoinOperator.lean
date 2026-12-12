import CoinSmooth

noncomputable section
namespace Needle

/-- Action of n iid bits on a test of the head count. -/
def op (p : Bool) (n : ℕ) (F : ℕ → ℝ) (i : ℕ) := mass p n (fun k => F (i+k))
def diff (F : ℕ → ℝ) (i : ℕ) := F (i+1) - F i
def thirdDiff (F : ℕ → ℝ) := diff (diff (diff F))
def unitTest (F : ℕ → ℝ) := ∀ i, 0 ≤ F i ∧ F i ≤ 1

theorem op_zero (p : Bool) (F : ℕ → ℝ) : op p 0 F = F := by
  funext i
  simp [op,mass,avg,heads]

theorem op_step (p : Bool) (n : ℕ) (F : ℕ → ℝ) (i : ℕ) :
    op p (n+1) F i = pbit p false * op p n F i + pbit p true * op p n F (i+1) := by
  rw [op,mass_step,op,op]
  simp only [Nat.add_assoc,Nat.add_comm 1]

theorem op_cat (p : Bool) (m n : ℕ) (F : ℕ → ℝ) :
    op p (m+n) F = op p m (op p n F) := by
  funext i
  simp only [op,mass,avg_cat p m n,heads_append,Nat.add_assoc]

theorem commute (p q : Bool) (m n : ℕ) (F : ℕ → ℝ) :
    op p m (op q n F) = op q n (op p m F) := by
  funext i
  simp only [op,mass]
  rw [avg_swap p q m n (fun x y => F (i+heads x+heads y))]
  apply avg_congr
  intro y _
  apply avg_congr
  intro x _
  rw [Nat.add_right_comm]

theorem op_shift (p : Bool) (n : ℕ) (F : ℕ → ℝ) (a i : ℕ) :
    op p n (fun k => F (a+k)) i = op p n F (a+i) := by
  simp only [op,Nat.add_assoc]

theorem op_diff (p : Bool) (n : ℕ) (F : ℕ → ℝ) :
    op p n (diff F) = diff (op p n F) := by
  funext i
  simp only [op,diff,mass,avg_sub,Nat.add_assoc,Nat.add_comm 1]

theorem op_affine (p : Bool) (n : ℕ) (F : ℕ → ℝ) (a c : ℝ) (i : ℕ) :
    op p n (fun k => c + a * F k) i = c + a * op p n F i := by
  rw [op,mass_linear,mass_const]
  rfl

theorem op_unit (p : Bool) (n : ℕ) {F : ℕ → ℝ} (u : unitTest F) : unitTest (op p n F) := by
  intro i
  have a := mass_mono p n (F := fun _ => 0) (G := fun k => F (i+k)) (fun _ _ => (u _).1)
  have b := mass_mono p n (F := fun k => F (i+k)) (G := fun _ => 1) (fun _ _ => (u _).2)
  rw [mass_const] at a b
  exact ⟨a,b⟩

theorem first_smoothing (p : Bool) (n : ℕ) {F : ℕ → ℝ} (r : unitTest F) (b : ℝ)
    (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (i : ℕ) :
    |b * diff (op p n F) i| ≤ 1 := by
  have t := smooth (p := p) (fun k => F (i+k)) (fun _ => r _) b h
  simp only [diff,op,Nat.add_assoc,Nat.add_comm 1] at t ⊢
  exact t

theorem further_smoothing (p : Bool) (n : ℕ) {F : ℕ → ℝ} {c d : ℝ}
    (z : 0 < d) (r : ∀ i, |c * F i| ≤ d) (b : ℝ)
    (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (i : ℕ) :
    |(b*c) * diff (op p n F) i| ≤ 2*d := by
  let G (k : ℕ) := 1/2 + (c/(2*d))*F k
  have f : unitTest G := by
    intro k
    dsimp [G]
    have t := abs_le.mp (r k)
    constructor <;> field_simp <;> linarith
  have q := first_smoothing p n f b h i
  unfold G at q
  rw [diff,op_affine,op_affine] at q
  apply abs_le.mpr
  constructor
  · have a := (abs_le.mp q).1
    field_simp at a
    unfold diff
    linarith only [a]
  have a := (abs_le.mp q).2
  field_simp at a
  unfold diff
  linarith only [a]

theorem third_smoothing (p : Bool) (n : ℕ) {F : ℕ → ℝ} (r : unitTest F) (b : ℝ)
    (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (i : ℕ) :
    |b^3 * thirdDiff (op p (3*n) F) i| ≤ 4 := by
  have v := further_smoothing p n (by norm_num) (first_smoothing p n r b h) b h
  have t := further_smoothing p n (by norm_num) v b h i
  rw [show 3*n = n+(n+n) by omega,op_cat,op_cat p n n,thirdDiff]
  simp only [op_diff] at t
  rw [show b^3 = b*(b*b) by ring,show (4:ℝ) = 2*(2*1) by norm_num]
  exact t

end Needle

#print axioms Needle.op_zero
#print axioms Needle.op_step
#print axioms Needle.op_cat
#print axioms Needle.commute
#print axioms Needle.op_shift
#print axioms Needle.op_diff
#print axioms Needle.op_affine
#print axioms Needle.op_unit
#print axioms Needle.first_smoothing
#print axioms Needle.further_smoothing
#print axioms Needle.third_smoothing
