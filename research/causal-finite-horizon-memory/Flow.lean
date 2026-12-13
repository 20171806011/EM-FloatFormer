import Projection
noncomputable section
namespace Marginal
variable {M : Type} [Fintype M] {q : ℝ} {N : ℕ} {y : M → ℝ}
variable (C : Private M)

def hop (g : M → M → ℝ) (n : ℕ) := avg (idleLaw C n) fun i => avg (C.step .idle i) (g i)

def transport (q : ℝ) (y : M → ℝ) := hop C (fun i j => (q*y i-y j)^2)

def bill (q : ℝ) (N : ℕ) (y : M → ℝ) :=
  proxyErr C q y 0 + q*acc q N (transport C 1 y)

theorem split_transition (q : ℝ) (y : M → ℝ) (n : ℕ) :
    proxyErr C q y (n+1) = q^2 * proxyErr C q y n + transport C q y n +
      avg (idleLaw C n) (fun i => (q^n-y i)*
        avg (C.step .idle i) (fun j => 2*q*(q*y i-y j))) := by
  unfold proxyErr transport hop
  rw [markov_step,← avg_mul,← avg_add,← avg_add]
  congr 1
  funext i
  rw [← avg_const (C.step .idle i) (q^2*(q^n-y i)^2),
    ← avg_mul,← avg_add,← avg_add]
  congr 1
  funext j
  rw [pow_succ]
  ring

theorem exact_bill (h : Fit C q N y) :
    proxyErr C q y 0 + q*acc q N (transport C q y) =
      (1-q^3)*acc q N (proxyErr C q y) + q^N * proxyErr C q y N := by
  have z := telescope q N (proxyErr C q y)
  have eq : (fun n => proxyErr C q y (n+1)) = fun n =>
      q^2*proxyErr C q y n + transport C q y n +
        avg (idleLaw C n) (fun i => (q^n-y i)*
          avg (C.step .idle i) (fun j => 2*q*(q*y i-y j))) :=
    funext (split_transition C q y)
  rw [eq,acc_plus,acc_plus,acc_times,h.orth] at z
  linarith

theorem cost_bound (h : Fit C q N y) (n : ℕ) :
    transport C 1 y n ≤ 2 * transport C q y n + 2*(1-q)^2 := by
  unfold transport hop
  rw [← avg_mul,← avg_const (idleLaw C n) (2*(1-q)^2),← avg_add]
  apply avg_mono
  intro i
  rw [← avg_mul,← avg_const (C.step .idle i) (2*(1-q)^2),← avg_add]
  apply avg_mono
  intro j
  have z : y i^2 ≤ 1 := by nlinarith [h.lo i,h.hi i]
  have k := mul_le_mul_of_nonneg_left z (sq_nonneg (1-q))
  linarith [sq_nonneg ((q*y i-y j)-(1-q)*y i)]

theorem error_pos (q : ℝ) (y : M → ℝ) (n : ℕ) : 0 ≤ proxyErr C q y n :=
  avg_lower _ fun _ => sq_nonneg _

theorem bill_upper (h : Fit C q N y) (h0 : 0 ≤ q) (u : q ≤ 1)
    (short : q^N ≤ 1-q) (d : ℝ) (hd : 0 ≤ d) (z : M → ℝ)
    (ok : ∀ n, n < N → proxyErr C q z n ≤ d) :
    bill C q N y ≤ 6*d + 4*(1-q) := by
  have nn := sub_nonneg.mpr u
  have fit := (mul_le_mul_of_nonneg_left (optimal_fit C h h0 z) nn).trans
    (acc_cap h0 u hd ok)
  have w : 1-q^3 ≤ 3*(1-q) := by nlinarith [mul_nonneg (sq_nonneg (1-q)) (show 0 ≤ 2+q by linarith)]
  have rf := mul_le_mul_of_nonneg_right w (acc_nonneg (N:=N) h0 (error_pos C q y))
  have endcap : q^N*proxyErr C q y N ≤ 1-q :=
    (mul_le_of_le_one_right (pow_nonneg h0 _) (bounded_error C h h0 u _)).trans short
  have small : proxyErr C q y 0 + q*acc q N (transport C q y) ≤ 3*d+(1-q) := by
    rw [exact_bill C h]; linarith
  have c := acc_mono (N:=N) h0 (fun i _ => cost_bound C h i)
  rw [acc_plus,acc_times] at c
  have a := acc_constant q N (2*(1-q)^2)
  have g : acc q N (fun _ => 2*(1-q)^2) ≤ 2*(1-q) := by
    rcases eq_or_lt_of_le u with e|e
    · subst q; simp [acc]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
    rw [a]
    nlinarith [mul_nonneg (sq_nonneg (1-q)) (pow_nonneg h0 N)]
  have p := mul_le_mul_of_nonneg_left c h0
  have j := mul_le_mul_of_nonneg_left g h0
  unfold bill
  nlinarith [error_pos C q y 0]

end Marginal
#print axioms Marginal.split_transition
#print axioms Marginal.exact_bill
#print axioms Marginal.cost_bound
#print axioms Marginal.error_pos
#print axioms Marginal.bill_upper
