import OneWindow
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

/-- The real-valued statistical observation is exactly the original
single-query logged signal, including on a disagreement with tied scores. -/
theorem recorded_score {H : Type} (π f : H → Bool) (r : M7.OneWindow.Episode H) (coin : Bool) :
    score (decide (π r.history ≠ f r.history)) (M7.OneWindow.win π f r coin) =
      (M7.OneWindow.signal π f r coin : ℝ) := by
  by_cases h : π r.history = f r.history
  · simp [score, M7.OneWindow.signal, h]
  · cases hw : M7.OneWindow.win π f r coin <;>
      norm_num [score, M7.OneWindow.signal, M7.OneWindow.asInt, h, hw]

theorem variance_decomposition (s γ : ℝ) :
    s-(s*γ)^2 = s*(1-γ^2) + s*(1-s)*γ^2 := by ring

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
        convert exp_compensated (t*u a) h using 2
        dsimp [v]
        ring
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

/-- The first time accumulated evidence crosses a positive boundary, up to a
finite horizon. The recursive state multiplies one factor per new episode. -/
noncomputable def ever (z : A → ℝ) (b : ℝ) : (n : ℕ) → ℝ → Path A n → Prop
  | 0, a, _ => b ≤ a
  | n+1, a, x => b ≤ a ∨ ever z b n (a*z x.1) x.2

/-- Ville's bound for independent nonnegative betting factors. Valid for
every finite horizon, including an arbitrary data-dependent stopping rule. -/
theorem stopping_bound (P : Law A) (z : A → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hm : P.E z ≤ 1) (b : ℝ) (hb : 0 < b) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    prob (iid P n) (ever z b n a) ≤ a/b := by
  classical
  induction n generalizing a with
  | zero =>
    change (if b ≤ a then (1:ℝ) else 0) ≤ _
    split_ifs with h
    · exact (le_div_iff₀ hb).2 (by linarith)
    · exact div_nonneg ha hb.le
  | succ n ih =>
    by_cases h : b ≤ a
    · have he : (fun x : Path A (n+1) => if ever z b (n+1) a x then (1:ℝ) else 0) = fun _ => 1 := by
        funext x; simp [ever, h]
      rw [prob, he, (iid P (n+1)).const]
      exact (le_div_iff₀ hb).2 (by linarith)
    · simp only [prob, iid, product, ever, h, false_or]
      calc
        _ ≤ P.E (fun x => (a/b)*z x) := by
          apply P.mono; intro x
          have h' := ih (a*z x) (mul_nonneg ha (hz x))
          unfold prob at h'
          convert h' using 1
          ring
        _ = (a/b)*P.E z := P.scale _ _
        _ ≤ a/b := by simpa using mul_le_mul_of_nonneg_left hm (div_nonneg ha hb.le)

/-- A concrete factor for an anytime one-window confidence bound using the
observed number of disagreements. Start at one and stop at 1/α. -/
theorem empirical_betting_factor (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1/2) :
    P.E (fun a => Real.exp (t*u a - 2*(t*u a)^2 - t*P.E u)) ≤ 1 := by
  have h : P.E (fun a => Real.exp (t*u a-2*(t*u a)^2)) ≤ Real.exp (t*P.E u) := by
    calc
      _ ≤ P.E (fun a => 1+t*u a) := by
        apply P.mono; intro a
        apply exp_compensated; rw [abs_mul]
        simpa using mul_le_mul ht (hu a) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
      _ = 1+t*P.E u := by rw [P.add, P.const, P.scale]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t*P.E u)]
  have eq (a : A) : Real.exp (t*u a - 2*(t*u a)^2 - t*P.E u) =
      Real.exp (-(t*P.E u)) * Real.exp (t*u a-2*(t*u a)^2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [eq, P.scale]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem anytime_empirical (P : Law A) (u : A → ℝ) (hu : ∀ a, |u a| ≤ 1)
    (t α : ℝ) (ht : |t| ≤ 1/2) (ha : 0 < α) (n : ℕ) :
    prob (iid P n) (ever (fun a => Real.exp (t*u a-2*(t*u a)^2-t*P.E u)) α⁻¹ n 1) ≤ α := by
  simpa using stopping_bound P _ (fun _ => (Real.exp_pos _).le)
    (empirical_betting_factor P u hu t ht) α⁻¹ (inv_pos.mpr ha) n 1 zero_le_one

/-- Two one-window worlds. Agreement has mass 1-s and each disagreement has
a candidate win or loss with conditional mean g. The fair deployed arm can
be independent ancillary data: choose complementary potential scores. -/
def ternary (s g : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (hg : -1 ≤ g) (hg' : g ≤ 1) :
    Law (Option Bool) where
  E f := (1-s)*f none+s*((1+g)/2*f (some true)+(1-g)/2*f (some false))
  const _ := by ring
  add _ _ := by ring
  scale _ _ := by ring
  mono h := by
    apply add_le_add (mul_le_mul_of_nonneg_left (h none) (sub_nonneg.mpr hs'))
    apply mul_le_mul_of_nonneg_left _ hs
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith))
      (mul_le_mul_of_nonneg_left (h _) (by linarith))

def ternaryScore : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem ternary_moments (s g : ℝ) (hs hs' hg hg') :
    (ternary s g hs hs' hg hg').E ternaryScore = s*g ∧
    (ternary s g hs hs' hg hg').E (fun x => ternaryScore x^2) = s := by
  constructor <;> dsimp [ternary, ternaryScore] <;> ring

/-- The fair arm assignments in the hard pair are independent auxiliary
data with identical law in both worlds. Every full-log decision reduces
to a randomized decision of the ternary history with the very same risks. -/
theorem ancillary_test (P Q : Law A) (coins : Law B) (test : A × B → ℝ)
    (ht : ∀ x, 0 ≤ test x ∧ test x ≤ 1) :
    ∃ f : A → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) ∧
      P.E f = (product P coins).E test ∧ Q.E f = (product Q coins).E test := by
  refine ⟨fun a => coins.E (fun b => test (a,b)), ?_, rfl, rfl⟩
  intro a
  constructor
  · rw [← coins.const 0]; exact coins.mono fun b => (ht (a,b)).1
  · rw [← coins.const 1]; exact coins.mono fun b => (ht (a,b)).2

private def ratio (g : ℝ) : Option Bool → ℝ
  | none => 1
  | some true => (1+g)/(1-g)
  | some false => (1-g)/(1+g)

private theorem tilt_product (P Q : Law A) (l : A → ℝ)
    (tilt : ∀ f, P.E f = Q.E (fun a => l a*f a)) (n : ℕ) (f : Path A n → ℝ) :
    (iid P n).E f = (iid Q n).E (fun x => mult l n x*f x) := by
  induction n with
  | zero => simp [iid, point, mult]
  | succ n ih =>
    change P.E (fun a => (iid P n).E (fun b => f (a,b))) =
      Q.E (fun a => (iid Q n).E (fun b => (l a*mult l n b)*f (a,b)))
    rw [tilt]
    simp only [mul_assoc, (iid Q n).scale]
    congr 1; funext a; rw [ih]

private theorem mult_sq (l : A → ℝ) (n : ℕ) (x : Path A n) :
    (mult l n x)^2 = mult (fun a => l a^2) n x := by
  induction n with
  | zero => simp [mult]
  | succ n ih => simp [mult, mul_pow, ih]

/-- If a randomised decision f accepts with probability μ under the positive
world, weighted Cauchy-Schwarz bounds μ² by its other error times E[L²]. -/
private theorem risk_second (Q : Law A) (l f : A → ℝ) (α : ℝ) (ha : 0 < α)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (he : Q.E f ≤ α) :
    (Q.E (fun x => l x*f x))^2 ≤ α*Q.E (fun x => l x^2) := by
  let μ := Q.E (fun x => l x*f x)
  have hf2 : Q.E (fun x => f x^2) ≤ α := (Q.mono (fun x =>
    by nlinarith [mul_nonneg (hf x).1 (sub_nonneg.mpr (hf x).2)])).trans he
  have h0 : 0 ≤ Q.E (fun x => (α*l x-μ*f x)^2) := by
    rw [← Q.const 0]; apply Q.mono; intro x; exact sq_nonneg _
  have eq (x : A) : (α*l x-μ*f x)^2 =
      α^2*l x^2 + ((-2*α*μ)*(l x*f x)+μ^2*f x^2) := by ring
  simp only [eq, Q.add, Q.scale] at h0
  change 0 ≤ α^2*Q.E (fun x => l x^2)+((-2*α*μ)*μ+μ^2*Q.E (fun x => f x^2)) at h0
  change μ^2 ≤ _
  apply (le_of_mul_le_mul_left (a := α))
  · nlinarith [mul_le_mul_of_nonneg_left hf2 (sq_nonneg μ)]
  · exact ha

/-- Every (possibly randomised) sign decision with both errors ≤α in the
explicit ±sγ worlds requires exp(8Nsγ²) ≥ (1-α)²/α. This yields a matching
log(1/α)/(sγ²) converse on 0<γ≤1/2 and small α. -/
theorem two_point_minimax (s γ : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (n : ℕ) (f : Path (Option Bool) n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (positive_power : 1-α ≤ (iid (ternary s γ hs hs' (by linarith) (by linarith)) n).E f)
    (negative_size : (iid (ternary s (-γ) hs hs' (by linarith) (by linarith)) n).E f ≤ α) :
    (1-α)^2 ≤ α*Real.exp ((n:ℝ)*(8*s*γ^2)) := by
  let P := ternary s γ hs hs' (by linarith) (by linarith)
  let Q := ternary s (-γ) hs hs' (by linarith) (by linarith)
  have h1 : 1-γ ≠ 0 := by linarith
  have h2 : 1+γ ≠ 0 := by linarith
  have tilt (k : Option Bool → ℝ) : P.E k = Q.E (fun x => ratio γ x*k x) := by
    dsimp [P,Q,ternary,ratio]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp
  have hd : 0 < 1-γ^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-γ) (by linarith : 0 ≤ 1/2+γ)]
  have moment : Q.E (fun x => ratio γ x^2) = 1+4*s*γ^2/(1-γ^2) := by
    dsimp [Q,ternary,ratio]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [hd.ne']; ring
  have small : Q.E (fun x => ratio γ x^2) ≤ Real.exp (8*s*γ^2) := by
    rw [moment]
    refine (le_trans ?_ (Real.add_one_le_exp _))
    have hj : 4*s*γ^2/(1-γ^2) ≤ 8*s*γ^2 := by
      apply (div_le_iff₀ hd).2
      have hq : γ^2 ≤ 1/4 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-γ) (by linarith : 0 ≤ 1/2+γ)]
      nlinarith [mul_nonneg (mul_nonneg hs (sq_nonneg γ)) (by linarith : 0 ≤ 1/2-γ^2)]
    linarith
  have hnon : 0 ≤ Q.E (fun x => ratio γ x^2) := by
    rw [← Q.const 0]; exact Q.mono fun _ => sq_nonneg _
  have hr := risk_second (iid Q n) (mult (ratio γ) n) f α ha hf negative_size
  rw [← tilt_product P Q _ tilt] at hr
  simp only [mult_sq, product_moment] at hr
  calc
    _ ≤ ((iid P n).E f)^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr ha') positive_power 2
    _ ≤ α*(Q.E (fun x => ratio γ x^2))^n := hr
    _ ≤ α*Real.exp ((n:ℝ)*(8*s*γ^2)) := by
      rw [Real.exp_nat_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon small n) ha.le

/-- Invert the upper and lower bounds on the same natural-logarithm scale. -/
theorem sign_sample_budget (s γ α : ℝ) (hs : 0 < s) (hg : 0 < γ) (ha : 0 < α)
    (n : ℕ) (hn : 4*Real.log α⁻¹/(s*γ^2) ≤ n) :
    Real.exp (-(n:ℝ)*s*γ^2/4) ≤ α := by
  apply (Real.le_log_iff_exp_le ha).mp
  rw [Real.log_inv] at hn
  have h := (div_le_iff₀ (mul_pos hs (sq_pos_of_pos hg))).mp hn
  linarith

theorem minimax_sample_budget (s γ α : ℝ) (hs : 0 < s) (hg : 0 < γ) (ha : 0 < α)
    (ha' : α < 1) (n : ℕ) (h : (1-α)^2 ≤ α*Real.exp ((n:ℝ)*(8*s*γ^2))) :
    Real.log ((1-α)^2/α)/(8*s*γ^2) ≤ n := by
  have hp := sub_pos.mpr ha'
  apply (div_le_iff₀ (by positivity)).2
  apply (Real.log_le_iff_le_exp (div_pos (sq_pos_of_pos hp) ha)).2
  apply (div_le_iff₀ ha).2
  simpa only [mul_comm α] using h

#print axioms recorded_score
#print axioms variance_decomposition
#print axioms variance_mean
#print axioms logged_variance
#print axioms bernstein
#print axioms empirical_bernstein
#print axioms sign_error
#print axioms block_concentration
#print axioms stopping_bound
#print axioms empirical_betting_factor
#print axioms anytime_empirical
#print axioms ternary_moments
#print axioms ancillary_test
#print axioms two_point_minimax
#print axioms sign_sample_budget
#print axioms minimax_sample_budget

end
end M7.OneWindowStats
