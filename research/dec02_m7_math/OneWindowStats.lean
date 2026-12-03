import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite experiments for the randomized one-window score

An expectation operator is sufficient for the finite experiments below. Products
are constructed by iterated expectation, so independence enters at the product
construction. No population parameter or tail bound is assumed for that product.
-/
namespace M7.OneWindowStats

noncomputable section

structure Law (A : Type) where
  E : (A → ℝ) → ℝ
  const (a : ℝ) : E (fun _ => a) = a
  add (f g : A → ℝ) : E (fun x => f x + g x) = E f + E g
  scale (a : ℝ) (f : A → ℝ) : E (fun x => a * f x) = a * E f
  mono {f g : A → ℝ} : (∀ x, f x ≤ g x) → E f ≤ E g

variable {A B : Type}

def point (a : A) : Law A where
  E f := f a
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h a

def product (P : Law A) (Q : Law B) : Law (A × B) where
  E f := P.E fun a => Q.E fun b => f (a, b)
  const c := by simp only [Q.const, P.const]
  add f g := by simp only [Q.add, P.add]
  scale c f := by simp only [Q.scale, P.scale]
  mono h := P.mono fun a => Q.mono fun b => h (a,b)

def Path (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => A × Path A n

def iid (P : Law A) : (n : ℕ) → Law (Path A n)
  | 0 => point ()
  | n+1 => product P (iid P n)

def total (f : A → ℝ) : (n : ℕ) → Path A n → ℝ
  | 0, _ => 0
  | n+1, x => f x.1 + total f n x.2

def mult (f : A → ℝ) : (n : ℕ) → Path A n → ℝ
  | 0, _ => 1
  | n+1, x => f x.1 * mult f n x.2

theorem product_moment (P : Law A) (f : A → ℝ) (n : ℕ) :
    (iid P n).E (mult f n) = (P.E f)^n := by
  induction n with
  | zero => simp [iid, point, mult]
  | succ n ih =>
    change P.E (fun a => (iid P n).E (fun b => f a * mult f n b)) = _
    simp only [(iid P n).scale, ih]
    simp only [mul_comm (f _), P.scale, pow_succ]

theorem total_moment (P : Law A) (f : A → ℝ) (n : ℕ) :
    (iid P n).E (total f n) = n * P.E f := by
  induction n with
  | zero => simp [iid, point, total]
  | succ n ih =>
    change P.E (fun a => (iid P n).E (fun b => f a + total f n b)) = _
    simp only [(iid P n).add, (iid P n).const, ih, P.add, P.const, Nat.cast_succ]
    ring

theorem exp_total (f : A → ℝ) (n : ℕ) (x : Path A n) :
    Real.exp (total f n x) = mult (fun a => Real.exp (f a)) n x := by
  induction n with
  | zero => simp [total, mult]
  | succ n ih => simp [total, mult, Real.exp_add, ih]

theorem total_center (f : A → ℝ) (t c : ℝ) (n : ℕ) (x : Path A n) :
    total (fun a => t * f a - c) n x = t * total f n x - n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.cast_succ]; ring

theorem centered_second (P : Law A) (f : A → ℝ) (hf : P.E f = 0) (n : ℕ) :
    (iid P n).E (fun x => (total f n x)^2) = n * P.E (fun a => f a^2) := by
  induction n with
  | zero => simp [iid, point, total]
  | succ n ih =>
    change P.E (fun a => (iid P n).E (fun b => (f a + total f n b)^2)) = _
    simp only [add_sq, (iid P n).add, (iid P n).scale, total_moment, hf,
      mul_zero, add_zero, (iid P n).const, ih, P.add, P.const, Nat.cast_succ]
    ring

/-- Exact variance around the actual sample mean's expectation, for any iid law. -/
theorem variance_mean (P : Law A) (u : A → ℝ) (n : ℕ) (hn : 0 < n) :
    (iid P n).E (fun x => (total u n x / n - P.E u)^2) =
      (P.E (fun a => u a^2) - (P.E u)^2) / n := by
  let G := P.E u
  let f := fun a => u a + (-G)
  have h0 : P.E f = 0 := by simp [f, G, P.add, P.const]
  have h2 : P.E (fun a => f a^2) = P.E (fun a => u a^2) - G^2 := by
    have eq : (fun a => f a^2) = (fun a => u a^2 + ((-2*G)*u a + G^2)) := by
      funext a; dsimp [f]; ring
    rw [eq, P.add, P.add, P.scale, P.const]
    dsimp [G]; ring
  have hreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : (fun x => (total u n x / n - P.E u)^2) =
      fun x => (1/(n:ℝ)^2) * (total f n x)^2 := by
    funext x
    have h := total_center u 1 G n x
    simp only [one_mul, sub_eq_add_neg] at h
    change _ = _ * (total (fun a => u a + -G) n x)^2
    rw [h]; dsimp [G]; field_simp; ring
  rw [eq, (iid P n).scale, centered_second P f h0, h2]
  dsimp [G]; field_simp

/-- D is the logged disagreement indicator. A fair-coin win gives +1 and a
loss gives -1 on every disagreement, even when the two latent scores agree. -/
def score (d w : Bool) : ℝ := if d then (if w then 1 else -1) else 0
def flag (d : Bool) : ℝ := if d then 1 else 0

theorem score_sq (d w : Bool) : score d w ^ 2 = flag d := by
  cases d <;> cases w <;> norm_num [score, flag]

theorem logged_variance (P : Law A) (D W : A → Bool) (n : ℕ) (hn : 0 < n) :
    let u := fun a => score (D a) (W a)
    (iid P n).E (fun x => (total u n x/n - P.E u)^2) =
      (P.E (fun a => flag (D a)) - (P.E u)^2)/n := by
  dsimp only
  rw [variance_mean P _ n hn]; simp only [score_sq]

noncomputable def prob (P : Law A) (e : A → Prop) : ℝ := by
  classical exact P.E fun x => if e x then 1 else 0

private theorem markov_exp (P : Law A) (v : A → ℝ) (L : ℝ) :
    prob P (fun x => L ≤ v x) ≤ Real.exp (-L) * P.E (fun x => Real.exp (v x)) := by
  classical
  rw [← P.scale]
  apply P.mono
  intro a
  split_ifs with h
  · rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr; linarith
  · positivity

private theorem raw_mgf (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    P.E (fun a => Real.exp (t*u a)) ≤ Real.exp (t * P.E u + t^2 * P.E (fun a => u a^2)) := by
  calc
    _ ≤ P.E (fun a => 1 + (t*u a + t^2*u a^2)) := by
      apply P.mono; intro a
      have h := Real.abs_exp_sub_one_sub_id_le (x := t*u a)
        (by rw [abs_mul]; nlinarith [hu a, mul_le_mul ht (hu a) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)])
      have h' := (abs_le.mp h).2
      nlinarith
    _ = 1 + (t * P.E u + t^2 * P.E (fun a => u a^2)) := by rw [P.add, P.add, P.const, P.scale, P.scale]
    _ ≤ _ := by linarith [Real.add_one_le_exp (t * P.E u + t^2 * P.E (fun a => u a^2))]

/-- One-sided Bernstein-type bound. For a ternary score take s = P(D).
Either sign of t is allowed. Choosing t = ±γ/2 gives sign-error probability
at most exp(-n*s*γ²/4), where |G| = s*γ. -/
theorem bernstein (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (s : ℝ) (hs : P.E (fun a => u a^2) ≤ s)
    (n : ℕ) (t L : ℝ) (ht : |t| ≤ 1) :
    prob (iid P n) (fun x => L ≤ t*total u n x - n*(t*P.E u)) ≤
      Real.exp ((n:ℝ)*t^2*s - L) := by
  have m := raw_mgf P u hu t ht
  have hb : P.E (fun a => Real.exp (t*u a)) ≤ Real.exp (t*P.E u + t^2*s) :=
    m.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]))
  have he : 0 ≤ P.E (fun a => Real.exp (t*u a)) := by
    rw [← P.const 0]; exact P.mono fun _ => (Real.exp_pos _).le
  have h := markov_exp (iid P n) (total (fun a => t*u a) n) (L+n*(t*P.E u))
  have eq (x : Path A n) : total (fun a => t*u a) n x = t * total u n x := by
    simpa using total_center u t 0 n x
  have hev : (fun x => L ≤ t*total u n x - n*(t*P.E u)) =
      (fun x => L+n*(t*P.E u) ≤ total (fun a => t*u a) n x) := by
    funext x; rw [eq]; exact propext (by constructor <;> intro h' <;> linarith)
  rw [hev]
  simp only [exp_total, product_moment] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hb n) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr; linarith

theorem total_linear (u v : A → ℝ) (a b : ℝ) (n : ℕ) (x : Path A n) :
    total (fun i => a*u i + b*v i) n x = a*total u n x + b*total v n x := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; ring

private theorem exp_compensated (z : ℝ) (hz : |z| ≤ 1/2) :
    Real.exp (z-2*z^2) ≤ 1+z := by
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := z) (by linarith))).2
  have hz' := (abs_le.mp hz).1
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*z^2))
    (by linarith : 0 ≤ 1+z)
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1+2*z) (sq_nonneg z)]

/-- Empirical Bernstein bound using the *observed* quadratic variation.
For logged one-window scores total (u²) is precisely the disagreement count.
Fix t before sampling or spend error across a prespecified grid of t values. -/
theorem empirical_bernstein (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (n : ℕ) (t L : ℝ) (ht : |t| ≤ 1/2) :
    prob (iid P n) (fun x =>
      L ≤ t*(total u n x - n*P.E u) - 2*t^2*total (fun a => u a^2) n x) ≤ Real.exp (-L) := by
  let v := fun a => t*u a + (-2*t^2)*u a^2
  have hm : P.E (fun a => Real.exp (v a)) ≤ Real.exp (t*P.E u) := by
    calc
      _ ≤ P.E (fun a => 1+t*u a) := by
        apply P.mono; intro a
        have h : |t*u a| ≤ 1/2 := by
          rw [abs_mul]; simpa using mul_le_mul ht (hu a) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
        convert exp_compensated (t*u a) h using 2 <;> dsimp [v] <;> ring
      _ = 1+t*P.E u := by rw [P.add, P.const, P.scale]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t*P.E u)]
  have he : 0 ≤ P.E (fun a => Real.exp (v a)) := by
    rw [← P.const 0]; exact P.mono fun _ => (Real.exp_pos _).le
  have h := markov_exp (iid P n) (total v n) (L+n*(t*P.E u))
  have hev : (fun x => L ≤ t*(total u n x - n*P.E u) - 2*t^2*total (fun a => u a^2) n x) =
      (fun x => L+n*(t*P.E u) ≤ total v n x) := by
    funext x; dsimp [v]; rw [total_linear]; exact propext (by constructor <;> intro h' <;> linarith)
  rw [hev]
  simp only [exp_total, product_moment] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hm n) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

theorem prob_mono (P : Law A) {e f : A → Prop} (h : ∀ x, e x → f x) :
    prob P e ≤ prob P f := by
  classical
  apply P.mono
  intro x; by_cases he : e x
  · simp [he, h x he]
  · simp [he]; split_ifs <;> norm_num

/-- With true positive gain sγ, deciding by the sign of the empirical gain
needs at most 4 log(1/α)/(sγ²) independent episodes (rounded upwards). -/
theorem sign_error (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (s γ : ℝ) (hs : P.E (fun a => u a^2) ≤ s) (hG : P.E u = s*γ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (n : ℕ) :
    prob (iid P n) (fun x => total u n x ≤ 0) ≤ Real.exp (-(n:ℝ)*s*γ^2/4) := by
  have ht : |(-γ/2)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h := bernstein P u hu s hs n (-γ/2) ((n:ℝ)*s*γ^2/2) ht
  refine (prob_mono (iid P n) (fun x hx => ?_)).trans (h.trans ?_)
  · rw [hG]
    nlinarith [mul_nonneg hg (neg_nonneg.mpr hx)]
  · apply Real.exp_le_exp.mpr; linarith

/-- Arbitrary dependence within each pair of equally weighted sub-blocks.
The recursion can aggregate any fixed finite session by convex weights. -/
theorem block_second (P : Law A) (u v : A → ℝ) (w s : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hu : P.E (fun a => u a^2) ≤ s) (hv : P.E (fun a => v a^2) ≤ s) :
    P.E (fun a => (w*u a+(1-w)*v a)^2) ≤ s := by
  calc
    _ ≤ P.E (fun a => w*u a^2 + (1-w)*v a^2) := by
      apply P.mono; intro a
      nlinarith [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) (sq_nonneg (u a-v a))]
    _ = w*P.E (fun a => u a^2) + (1-w)*P.E (fun a => v a^2) := by rw [P.add, P.scale, P.scale]
    _ ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hu hw, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw')]

private theorem block_abs (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) : |w*u+(1-w)*v| ≤ 1 := by
  calc
    _ ≤ |w*u| + |(1-w)*v| := abs_add_le _ _
    _ = w*|u|+(1-w)*|v| := by rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hw')]
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hu hw, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw')]

/-- A finite session tree. All leaves use the *same* arbitrary joint law.
Each internal node averages its two children using a deterministic weight. -/
inductive Session (P : Law A) (s : ℝ) : (A → ℝ) → Prop
  | item (u : A → ℝ) (bounded : ∀ a, |u a| ≤ 1) (moment : P.E (fun a => u a^2) ≤ s) :
      Session P s u
  | pool {u v} (left : Session P s u) (right : Session P s v) (w : ℝ)
      (lo : 0 ≤ w) (hi : w ≤ 1) : Session P s (fun a => w*u a+(1-w)*v a)

theorem session_moments {P : Law A} {s : ℝ} {u : A → ℝ} (h : Session P s u) :
    (∀ a, |u a| ≤ 1) ∧ P.E (fun a => u a^2) ≤ s := by
  induction h with
  | item _ bounded moment => exact ⟨bounded, moment⟩
  | pool _ _ w lo hi ih jh =>
    exact ⟨fun a => block_abs _ _ _ (ih.1 a) (jh.1 a) lo hi,
      block_second _ _ _ _ _ lo hi ih.2 jh.2⟩

/-- B independent sessions, with unrestricted dependence across items in each
session. Equal weighting of b items yields n=B*b nominal observations. -/
theorem block_concentration (P : Law A) (s : ℝ) (u : A → ℝ) (h : Session P s u)
    (B : ℕ) (t L : ℝ) (ht : |t| ≤ 1) :
    prob (iid P B) (fun x => L ≤ t*total u B x-B*(t*P.E u)) ≤
      Real.exp ((B:ℝ)*t^2*s-L) :=
  bernstein P u (session_moments h).1 s (session_moments h).2 B t L ht

end
end M7.OneWindowStats
