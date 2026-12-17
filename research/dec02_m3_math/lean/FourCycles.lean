import Std

namespace M3Rectangles

/-- Sums over half-open index intervals. All counting below is exact over ℤ. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih, h]

private theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i+g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem total_mul (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a*f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; grind

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

private theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = (n:Int)*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem total_comm (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_zero]
  | succ n ih =>
    simp only [total, ih]
    exact (total_add m _ _).symm

private theorem total_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total]; have := h n; omega

/-- Cauchy--Schwarz in counting measure from expanding sum (f_i-f_j)^2. -/
theorem count_cs (n : Nat) (f : Nat → Int) :
    (total n f)^2 ≤ (n:Int) * total n (fun i => (f i)^2) := by
  have sq (x : Int) : 0 ≤ x^2 := Int.sq_nonneg x
  have hi (i : Nat) : total n (fun j => (f i-f j)^2) =
      (n:Int)*(f i)^2 + ((-2)*f i)*(total n f) + total n (fun j => (f j)^2) := by
    calc
      _ = total n (fun j => ((f i)^2 + ((-2)*f i)*(f j)) + (f j)^2) := total_congr (by intro j; grind)
      _ = _ := by rw [total_add, total_add, total_const, total_mul]
  have nonneg := total_nonneg n (fun i => total n (fun j => (f i-f j)^2))
    (fun i => total_nonneg n _ (fun j => sq _))
  have rewriteSum : total n (fun i => total n (fun j => (f i-f j)^2)) =
      (n:Int)* (total n (fun j => (f j)^2)) + ((-2)*(total n f))*(total n f)
      + (n:Int)*(total n (fun j => (f j)^2)) := by
    calc
      _ = total n (fun i => ((n:Int)*(f i)^2 + ((-2)*(total n f))*(f i)) + total n (fun j => (f j)^2)) := by
        apply total_congr
        intro i
        rw [hi]
        grind
      _ = _ := by rw [total_add, total_add, total_mul, total_mul, total_const]
  rw [rewriteSum] at nonneg
  grind

private theorem cs_product (I : Nat) (b : Nat → Nat → Int) :
    (total I (fun i => total I (b i)))^2 ≤
      (I:Int)^2 * total I (fun i => total I (fun k => (b i k)^2)) := by
  have h := count_cs I (fun i => total I (b i))
  have h2 := total_nonneg I (fun i => ((I:Int) * total I (fun k => (b i k)^2)) + (-1)*(total I (b i))^2)
    (by intro i; have := count_cs I (b i); omega)
  rw [total_add, total_mul, total_mul] at h2
  have z : (0:Int) ≤ I := by omega
  have h3 := Int.mul_le_mul_of_nonneg_left (show total I (fun i => (total I (b i)) ^ 2) ≤
      (I:Int) * total I (fun i => total I (fun k => (b i k)^2)) by omega) z
  grind

def dot (J : Nat) (a : Nat → Nat → Int) (i k : Nat) : Int :=
  total J (fun j => a i j * a k j)

private theorem count_pairs (I J : Nat) (a : Nat → Nat → Int) :
    total I (fun i => total I (dot J a i)) =
      total J (fun j => (total I (fun i => a i j))^2) := by
  unfold dot
  calc
    _ = total I (fun i => total J (fun j => total I (fun k => a i j * a k j))) :=
      total_congr (by intro i; exact total_comm I J _)
    _ = total J (fun j => total I (fun i => total I (fun k => a i j * a k j))) := total_comm I J _
    _ = _ := by
      apply total_congr
      intro j
      calc
        _ = total I (fun i => (total I (fun k => a k j)) * a i j) := by
          apply total_congr
          intro i
          rw [total_mul, Int.mul_comm]
        _ = _ := by rw [total_mul]; grind

/-- Four ordered edges, allowing repeated row or column vertices.  For an
adjacency indicator the RHS is I² J² times the exact ordered rectangle count. -/
theorem rectangle_density (I J : Nat) (a : Nat → Nat → Int) :
    (total J (fun j => total I (fun i => a i j)))^4 ≤
      (I:Int)^2 * (J:Int)^2 * total I (fun i => total I (fun k => (dot J a i k)^2)) := by
  let e := total J (fun j => total I (fun i => a i j))
  let b := dot J a
  let s := total I (fun i => total I (b i))
  let c := total I (fun i => total I (fun k => (b i k)^2))
  have h1 : e^2 ≤ (J:Int)*s := by
    dsimp [e,s,b]
    rw [count_pairs]
    exact count_cs J _
  have h2 : s^2 ≤ (I:Int)^2*c := cs_product I b
  have epos : 0 ≤ e^2 := Int.sq_nonneg _
  have xpos : 0 ≤ (J:Int)*s := by omega
  have h3 := Int.mul_le_mul_of_nonneg_left h1 epos
  have h4 := Int.mul_le_mul_of_nonneg_right h1 xpos
  have jpos : 0 ≤ (J:Int)^2 := Int.sq_nonneg _
  have h5 := Int.mul_le_mul_of_nonneg_left h2 jpos
  change e^4 ≤ _ * _ * c
  grind

/-- Exact edge count of the Boolean incidence matrix on [0,I) × [0,J). -/
def edgeCount (I J : Nat) (edges : Nat → Nat → Bool) :=
  total J (fun j => total I (fun i => if edges i j then 1 else 0))

/-- Exact number of ordered choices of the two rows and the two columns
with all four corners occupied. Diagonal row or column pairs are included. -/
def fourCycles (I J : Nat) (edges : Nat → Nat → Bool) :=
  total I (fun i => total I (fun k => total J (fun j => total J (fun l =>
    if edges i j && edges k j && edges i l && edges k l then 1 else 0))))

private theorem square_as_pairs (J : Nat) (x : Nat → Int) :
    (total J x)^2 = total J (fun j => total J (fun l => x j * x l)) := by
  symm
  calc
    _ = total J (fun j => (total J x)*x j) := by
      apply total_congr
      intro j
      rw [total_mul, Int.mul_comm]
    _ = _ := by rw [total_mul]; grind

/-- Equality of four-corner occupancy count with the sum of squared
common-neighbor counts, with no asymptotic or injectivity assumptions. -/
theorem four_corner_identity (I J : Nat) (edges : Nat → Nat → Bool) :
    fourCycles I J edges = total I (fun i => total I (fun k =>
      (dot J (fun v w => if edges v w then 1 else 0) i k)^2)) := by
  unfold fourCycles dot
  apply total_congr
  intro i
  apply total_congr
  intro k
  rw [square_as_pairs]
  apply total_congr
  intro j
  apply total_congr
  intro l
  dsimp only
  cases edges i j <;> cases edges k j <;> cases edges i l <;> cases edges k l <;> decide

/-- Rectangle supersaturation for an actual Boolean graph. Valid for all
finite sizes, including a zero degree or zero dimensions. -/
theorem four_cycle_lower (I J : Nat) (edges : Nat → Nat → Bool) :
    (edgeCount I J edges)^4 ≤ fourCycles I J edges * ((I:Int)*(J:Int))^2 := by
  have h := rectangle_density I J (fun v w => if edges v w then 1 else 0)
  rw [← four_corner_identity] at h
  unfold edgeCount
  grind

#print axioms four_corner_identity
#print axioms four_cycle_lower

#print axioms count_cs
#print axioms rectangle_density
end M3Rectangles
