import TailMass
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat} {E : Encoder b} {c : Rat → Bool → Rat}

theorem legacy_normalization (k n : Nat) (u : Word) :
    total (8^n) (fun i => weight48 k u (digits 8 n i))=48^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have row (i : Nat) (_ : i<8^n) :
        total 8 (fun j => weight48 k u (digits 8 (n+1) (8*i+j)))=weight48 k u (digits 8 n i)*48 := by
      have single (j : Nat) (l : j<8) :
          weight48 k u (digits 8 (n+1) (8*i+j)) = weight48 k u (digits 8 n i)*law48 k (digits 8 n i ++ u) j := by
        rw [digits,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div (by decide :0<8),
          Nat.div_eq_of_lt l,Nat.add_zero,weight48]
      rw [eq_sum single,sum_scale]
      exact congrArg (weight48 k u (digits 8 n i) * ·) (legacy_row _ _ false).1
    rw [Nat.pow_succ,Nat.mul_comm _ 8,radix_sum,eq_sum row,sum_right,ih,Nat.pow_succ]

theorem count_light (p : 0<k) (ad : Admissible 8 E) (out : Report b) (s : Separating c) :
    total (8^k) (fun i => hit (Light k E out c (digits 8 k i))) ≤ ball b k := by
  apply ball_count (initial b) (fun i => run E (digits 8 k i)) _ (Nat.le_refl _)
  · intro i j a d e f n h t
    omega
  · intro i j l r a d eq
    have u := digits_ok (by decide :0<8) i k
    have v := digits_ok (by decide :0<8) j k
    exact digits_diff (by decide) l r (one_light p u.1 v.1 u.2 v.2 eq s a d)
  · intro i _ _
    have t := digits_ok (by decide :0<8) i k
    simpa [run] using (after_block (h:=[]) ad trivial t.1 t.2)

theorem legacy_light (l : b≤12) (a : Admissible 8 E) (out : Report b) (s : Separating c) :
    total (8^4) (fun i => hit (Light 4 E out c (digits 8 4 i))) ≤ 794 :=
  Nat.le_trans (count_light (by decide) a out s)
    (Nat.le_trans (ball_mono _ _ 4 l) (by decide +kernel))

theorem heavy_mass (l : b≤12) (a : Admissible 8 E) (out : Report b) (s : Separating c) :
    1871424 ≤ total (8^4) (fun i =>
      hit (¬Light 4 E out c (digits 8 4 i))*weight48 4 [] (digits 8 4 i)) := by
  let P := fun i => Light 4 E out c (digits 8 4 i)
  have each (i : Nat) (_ : i<8^4) :
      min 1296 (weight48 4 [] (digits 8 4 i)) ≤
      1296*hit (P i)+hit (¬P i)*weight48 4 [] (digits 8 4 i) := by
    by_cases x : P i
    · simp [hit,x]; exact Nat.min_le_left _ _
    · simp [hit,x]; exact Nat.min_le_right _ _
  have t := le_sum each
  rw [layout 4 (fun w => min 1296 (weight48 4 [] w)),old_clip,sum_add,sum_scale] at t
  have z := legacy_light l a out s
  unfold P at t
  omega

end Window

#print axioms Window.legacy_normalization
#print axioms Window.count_light
#print axioms Window.legacy_light
#print axioms Window.heavy_mass
