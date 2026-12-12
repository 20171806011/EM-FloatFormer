import CoinAverage

noncomputable section
namespace Needle

def mass (p : Bool) (n : ℕ) (F : ℕ → ℝ) :=
  avg p n (fun x => F (heads x))

theorem mass_linear (p : Bool) (n : ℕ) (F G : ℕ → ℝ) (a : ℝ) :
    mass p n (fun i => F i + a * G i) = mass p n F + a * mass p n G := by
  rw [mass,mass,mass,avg_add,avg_scale]

theorem mass_const (p : Bool) (n : ℕ) (a : ℝ) : mass p n (fun _ => a) = a :=
  avg_const p n a

theorem mass_mono (p : Bool) (n : ℕ) {F G : ℕ → ℝ} (h : ∀ i ≤ n, F i ≤ G i) :
    mass p n F ≤ mass p n G :=
  avg_mono p (fun x l => h _ ((heads_le x).trans l.le))

theorem mass_step (p : Bool) (n : ℕ) (F : ℕ → ℝ) :
    mass p (n+1) F = pbit p false * mass p n F +
      pbit p true * mass p n (fun i => F (i+1)) := by
  simp only [mass,avg_step p n,heads,bit,Bool.false_eq_true,ite_false,ite_true,zero_add,
    Nat.add_comm 1]

def center (p : Bool) : ℕ := if p then 3 else 1
def dev (p : Bool) (n i : ℕ) := 4*(i:ℝ) - (center p:ℝ)*n
def bias (p : Bool) (n : ℕ) (F : ℕ → ℝ) :=
  mass p n (fun i => dev p n i * F i)

theorem bias_step (p : Bool) (n : ℕ) (F : ℕ → ℝ) :
    bias p (n+1) F = pbit p false * bias p n F +
      pbit p true * bias p n (fun i => F (i+1)) +
      3/4 * (mass p n (fun i => F (i+1)) - mass p n F) := by
  have a (i : ℕ) : dev p (n+1) i * F i =
      dev p n i * F i + (-(center p:ℝ)) * F i := by
    unfold dev
    push_cast
    ring
  have b (i : ℕ) : dev p (n+1) (i+1) * F (i+1) =
      dev p n i * F (i+1) + (4-(center p:ℝ)) * F (i+1) := by
    unfold dev
    push_cast
    ring
  rw [bias,mass_step]
  conv_lhs =>
    lhs;rhs;arg 3;ext i;rw [a]
  conv_lhs =>
    rhs;rhs;arg 3;ext i;rw [b]
  rw [mass_linear,mass_linear]
  unfold bias
  cases p <;> norm_num [pbit,center] <;> ring

/-- An exact binomial finite-difference identity, derived from bit recursion. -/
theorem stein (p : Bool) (n : ℕ) (F : ℕ → ℝ) :
    bias p (n+1) F = 3/4*((n:ℝ)+1)*(mass p n (fun i => F (i+1)) - mass p n F) := by
  induction n generalizing F with
  | zero =>
    rw [bias_step]
    simp [bias,mass,avg,heads,dev]
  | succ n ih =>
    rw [bias_step,ih,ih,mass_step p n,mass_step p n]
    push_cast
    ring

theorem variance (p : Bool) (n : ℕ) :
    mass p n (fun i => dev p n i ^ 2) = 3*n := by
  cases n with
  | zero => simp [mass,avg,heads,dev]
  | succ n =>
    have h := stein p n (dev p (n+1))
    have u : (fun i => dev p (n+1) (i+1)) = fun i => dev p (n+1) i + 4 * (1:ℝ) := by
      funext i
      unfold dev
      push_cast
      ring
    rw [u,mass_linear,mass_const] at h
    simp only [sq]
    change bias _ _ _ = _
    rw [h]
    push_cast
    ring

end Needle

#print axioms Needle.mass_linear
#print axioms Needle.mass_const
#print axioms Needle.mass_mono
#print axioms Needle.mass_step
#print axioms Needle.bias_step
#print axioms Needle.stein
#print axioms Needle.variance
