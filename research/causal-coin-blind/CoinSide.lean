import CoinBlock

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {t m n : ℕ} {d : Bool}

open Classical in
def crosses (D : Device S) (p : Bool) (x : Word) : ℝ :=
  if out D x = endpoint p then 0 else 1/4

def side (D : Device S) (p : Bool) (t : ℕ) :=
  nodes t (fun x => iid p x * crosses D p x) []

theorem sides (a : AtEnds D t) : risk D mix truth t = side D true t + side D false t := by
  rw [side,side,← node_sum]
  apply nodes_congr
  intro x l
  obtain ⟨h,k⟩ := a x (by simpa using l)
  rw [pay_endpoint k]
  cases h <;> norm_num [bill,crosses,k,endpoint]

def mismatch (p d : Bool) : ℝ := if p = d then 0 else 1/4

theorem side_update (a : Trial D t m d) (p : Bool) :
    side D p (t+m) = (1-pbit p d ^ m) * side D p t + pbit p d ^ m * mismatch p d := by
  have u (x : Word) (l : x.length = t) (y : Word) (z : y.length = m) :
      crosses D p (x++y) = if streak d y then mismatch p d else crosses D p x := by
    rw [crosses,a.done x y l z]
    split
    · cases p <;> cases d <;> norm_num [mismatch,endpoint]
    rfl
  have h : nodes t (iid p) [] = 1 := normalized (iid_balance p) t
  rw [side,node_cat,side,← node_scale,show pbit p d ^ m * mismatch p d =
      (pbit p d ^ m * mismatch p d)*nodes t (iid p) [] by rw [h,mul_one],
      ← node_scale,← node_sum]
  apply nodes_congr
  intro x l
  rw [streak_nodes (p := p) (u x (by simpa using l))]
  ring

theorem two_trials (a : Trial D t m true) (b : Trial D (t+m) m false) :
    risk D mix truth (t+m+m) ≤
      (1-(3/4:ℝ)^m)*risk D mix truth t + (1/4:ℝ)^m/2 := by
  have u : 0 ≤ risk D mix truth t := by
    rw [risk]
    have q := node_order (x := []) (n := t) (F := fun _ => 0)
      (G := loss D mix truth) (fun x _ =>
        mul_nonneg (mix_balance.2.1 x).le (abs_nonneg _))
    have z := nodes_congr (n := t) (x := []) (F := fun _ => 0)
      (G := fun y => (0:ℝ) * mix y) (fun y _ => (zero_mul _).symm)
    rw [z,node_scale,zero_mul] at q
    exact q
  have z : 0 ≤ 1-(3/4:ℝ)^m :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have n := mul_nonneg (mul_nonneg z (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m)) u
  have k := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) m)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m)
  rw [sides (trial_ends b),side_update b,side_update b,side_update a,side_update a,
    sides a.before]
  rw [sides a.before] at n
  norm_num [pbit,mismatch]
  linarith only [n,k]

end Needle

#print axioms Needle.sides
#print axioms Needle.side_update
#print axioms Needle.two_trials
