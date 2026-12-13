import Bounds
noncomputable section
namespace Tri

def fan (k : ℕ) := branch (.leaf (decide (0<k))) (.leaf (decide (1<k)))
    (.leaf (decide (2<k)))
def row (i j k : ℕ) := branch (fan i) (fan j) (fan k)
def e0 := row 0 0 0
def e1 := row 0 0 1
def e4 := row 0 2 2
def e5 := row 0 2 3
def e6 := row 2 2 2
def e7 := row 2 2 3
def e8 := row 2 3 3

-- The original forecast and its low-strength competitor.
def cobalt := branch e1 e4 e4
def amber := branch e0 e4 e5

-- Four-position witnesses. Subscripts give the numbers of accepting words.
def block5 := branch e0 e1 e4
def block6 := branch e1 e1 e4
def block8 := branch e0 e4 e4
def block11 := branch e1 e4 e6
def block15 := branch e4 e4 e7
def block16 := branch e4 e4 e8

def leftTree := branch block8 block8 block11
def middleTree := branch block6 block6 block15
def rightTree := branch block5 block6 block16

theorem depth_one : size (fan 1)=1 ∧ pre (fan 1)=3 ∧ post (fan 1)=3 := by decide +kernel

theorem depth_two : size (row 0 1 2)=3 ∧ pre (row 0 1 2)=6 ∧ post (row 0 1 2)=8 := by
  decide +kernel

theorem cobalt_counts : size cobalt=9 ∧ pre cobalt=15 ∧ post cobalt=21 := by decide +kernel

theorem amber_counts : size amber=9 ∧ pre amber=15 ∧ post amber=22 := by decide +kernel

theorem left_counts : size leftTree=27 ∧ pre leftTree=42 ∧ post leftTree=63 := by decide +kernel

theorem middle_counts : size middleTree=27 ∧ pre middleTree=45 ∧ post middleTree=61 := by
  decide +kernel

theorem right_counts : size rightTree=27 ∧ pre rightTree=48 ∧ post rightTree=60 := by
  decide +kernel

def Hardest {n : ℕ} (u : ℝ) (r s m : ℕ) (A : Event n) :=
  size A=m ∧ ∀ B : Event n, size B=m → value u r s A ≤ value u r s B

def Both {n : ℕ} (u : ℝ) (m : ℕ) (A : Event n) :=
  Hardest u 1 0 m A ∧ Hardest u 0 1 m A

variable {n : ℕ} {u : ℝ}

theorem single_pair (a : 0 ≤ u) (n : ℕ) (h : n ≤ 3) (m : ℕ) (A : Event n)
    (q : size A=m ∧ pre A=pa n m ∧ post A=pb n m) : Both u m A := by
  constructor
  · refine ⟨q.1,?_⟩
    intro B e
    have t := (three_lower h B).1
    rw [e] at t
    rw [single_pre a,single_pre a,q.1,e,q.2.1]
    unfold trial
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast t) a)
  refine ⟨q.1,?_⟩
  intro B e
  have t := (three_lower h B).2
  rw [e] at t
  rw [single_post a,single_post a,q.1,e,q.2.2]
  unfold trial
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast t) a)

theorem early_pairs (a : 0 ≤ u) :
    Both u 1 (fan 1) ∧ Both u 3 (row 0 1 2) ∧ Both u 9 cobalt := by
  exact ⟨single_pair a 1 (by omega) 1 _ depth_one,
    single_pair a 2 (by omega) 3 _ depth_two,single_pair a 3 (by omega) 9 _ cobalt_counts⟩

theorem four_separate (a : 0 ≤ u) :
    Hardest u 1 0 27 leftTree ∧ Hardest u 0 1 27 rightTree := by
  constructor
  · refine ⟨left_counts.1,?_⟩
    intro B e
    have t := frontier B e
    unfold Dominated at t
    have z : pre leftTree ≤ pre B := by rw [left_counts.2.1];omega
    rw [single_pre a,single_pre a,left_counts.1,e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast z) a)
  refine ⟨right_counts.1,?_⟩
  intro B e
  have t := frontier B e
  unfold Dominated at t
  have z : post rightTree ≤ post B := by rw [right_counts.2.2];omega
  rw [single_post a,single_post a,right_counts.1,e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast z) a)

theorem four_conflict (a : 0 < u) : ¬ ∃ A : Event 4, Both u 27 A := by
  rintro ⟨A,⟨g,p⟩,⟨_,q⟩⟩
  specialize p leftTree left_counts.1
  specialize q rightTree right_counts.1
  rw [single_pre a.le,single_pre a.le,g,left_counts.1,left_counts.2.1] at p
  rw [single_post a.le,single_post a.le,g,right_counts.1,right_counts.2.2] at q
  unfold trial at p q
  have v : pre A ≤ 42 := by
    have t := le_of_mul_le_mul_left (le_of_add_le_add_left p) a
    exact_mod_cast t
  have h : post A ≤ 60 := by
    have t := le_of_mul_le_mul_left (le_of_add_le_add_left q) a
    exact_mod_cast t
  have z := frontier A g
  unfold Dominated at z
  omega

end Tri
end

#print axioms Tri.depth_one
#print axioms Tri.depth_two
#print axioms Tri.cobalt_counts
#print axioms Tri.amber_counts
#print axioms Tri.left_counts
#print axioms Tri.middle_counts
#print axioms Tri.right_counts
#print axioms Tri.single_pair
#print axioms Tri.early_pairs
#print axioms Tri.four_separate
#print axioms Tri.four_conflict
