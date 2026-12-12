import Angles
import Rates
import ClockMass

noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Paths PhaseCost.Angles Finset

abbrev Input := {u : ℝ // 0 ≤ u ∧ u ≤ 1}
def zero : Input := ⟨0, by norm_num⟩

def R : ℂ := ⟨3/5, 4/5⟩
def θ := R.arg
def ρ := cis (-θ)
def frame (T t : ℕ) := R^(T-t)

theorem R_unit : ‖R‖ = 1 := by
  rw [Complex.norm_def, R, Complex.normSq_mk]
  norm_num

theorem R_as_angle : R = cis θ := by
  have h := Complex.norm_mul_exp_arg_mul_I R
  rw [R_unit, Complex.ofReal_one, one_mul] at h
  exact h.symm

theorem rho_unit : ‖ρ‖ = 1 := cis_unit _

theorem cancel_pow (n : ℕ) : R^n * ρ^n = 1 := by
  rw [← mul_pow, R_as_angle]
  unfold ρ
  rw [← cis_add, add_neg_cancel, cis_zero, one_pow]

theorem cancel_frame {T t : ℕ} (ht : t ≤ T) : R^T * ρ^t = frame T t := by
  unfold frame
  calc
    _ = R^(T-t+t) * ρ^t := by rw [Nat.sub_add_cancel ht]
    _ = _ := by rw [pow_add, mul_assoc, cancel_pow, mul_one]

theorem unit_frame (T t : ℕ) : ‖frame T t‖ = 1 := by
  rw [frame, norm_pow, R_unit, one_pow]

def proj (q : Bool) (v : ℂ) : ℝ := if q then v.re else v.im

def coord (v : ℂ) : RotatingLower.P := (v.re, v.im)

theorem proj_le (q : Bool) (v : ℂ) : |proj q v| ≤ ‖v‖ := by
  cases q
  · exact Complex.abs_im_le_norm v
  · exact Complex.abs_re_le_norm v

theorem proj_sub (q : Bool) (v w : ℂ) : proj q (v-w) = proj q v - proj q w := by
  cases q <;> rfl

structure Policy where
  probe : Bool → Bool
  reply : Bool → ℝ → ℝ

def Accurate (σ : ℝ) (p : Policy) (z : ℂ) : Prop :=
  ∀ q : Bool, ∀ r : ℝ, |r-proj (p.probe q) z| ≤ σ → |p.reply q r-proj q z| ≤ σ^3

def plant (x : ℕ → Input) : ℕ → ℂ
  | 0 => 0
  | t+1 => R * plant x t + (x t).val

def task (T : ℕ) (σ : ℝ) (x : ℕ → Input) (p : Policy) :=
  Accurate σ p (plant x T / T)

def prefixOf (x : ℕ → Input) (n : ℕ) := (List.range n).map x

theorem prefix_size (x : ℕ → Input) (n : ℕ) : (prefixOf x n).length = n := by
  simp [prefixOf]

theorem prefix_snoc (x : ℕ → Input) (n : ℕ) :
    prefixOf x (n+1) = prefixOf x n ++ [x n] := by
  simp only [prefixOf, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem extend_word (w : List Input) : ∃ x, prefixOf x w.length = w := by
  refine ⟨fun i => w.getD i zero, List.ext_getElem (prefix_size _ _) ?_⟩
  intro i _ hi
  simp only [prefixOf, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

def contribution (T : ℕ) (a : Input) := ρ*(a.val / (T:ℂ))
def sumWord (T : ℕ) := value ρ (contribution T)

theorem sum_word_snoc (T : ℕ) (w : List Input) (u : Input) :
    sumWord T (w++[u]) = sumWord T w + ρ^w.length * contribution T u := by
  simp [sumWord, value_append, value]

theorem real_dynamics (T : ℕ) (x : ℕ → Input) (n : ℕ) :
    plant x n / T = R^n * sumWord T (prefixOf x n) := by
  induction n with
  | zero => simp [plant, prefixOf, sumWord, value]
  | succ n ih =>
    rw [plant, add_div, mul_div_assoc, ih, prefix_snoc, sum_word_snoc, prefix_size]
    unfold contribution
    calc
      _ = R * (R^n * sumWord T (prefixOf x n)) +
          (R^(n+1) * ρ^(n+1)) * ((x n).val / (T:ℂ)) := by rw [cancel_pow, one_mul]
      _ = _ := by rw [pow_succ, pow_succ]; ring

theorem zeros (T n : ℕ) : sumWord T (List.replicate n zero) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change contribution T zero + ρ*sumWord T _ = 0
    rw [ih]
    simp [zero, contribution]

theorem word_bound (T : ℕ) (w : List Input) : ‖sumWord T w‖ ≤ (w.length:ℝ)/T := by
  induction w with
  | nil => simp [sumWord, value]
  | cons a w ih =>
    change ‖contribution T a + ρ * sumWord T w‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [contribution, norm_mul, norm_mul, rho_unit, one_mul, one_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a.property.1, Complex.norm_natCast,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_div, add_comm ((w.length:ℝ) / T)]
    exact add_le_add (div_le_div_of_nonneg_right a.property.2 (Nat.cast_nonneg _)) ih

variable {M : Type} {T i l : ℕ} {σ : ℝ} {m z : M} {v : ℂ}

def graph (T : ℕ) (A : Machine Input Policy M) :=
  fromWords A.start (A.write 0) ρ (contribution T)

theorem stationary (A : Machine Input Policy M) (x : ℕ → Input) (n : ℕ) :
    run A 1 x n = (prefixOf x n).foldl (A.write 0) A.start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, Nat.mod_one, prefix_snoc, List.foldl_append, ih]
    rfl

def Good (T : ℕ) (σ : ℝ) (A : Machine Input Policy M) :=
  ∀ x, task T σ x (A.out (run A 1 x T))

theorem on_word {A : Machine Input Policy M} (ok : Good T σ A) (w : List Input)
    (len : w.length = T) : Accurate σ (A.out (w.foldl (A.write 0) A.start)) (R^T * sumWord T w) := by
  obtain ⟨x, hx⟩ := extend_word w
  rw [len] at hx
  have valid := ok x
  unfold task at valid
  rwa [stationary, real_dynamics, hx] at valid

/-- A single fixed prefix and the zero suffix give a legal policy in this
frame. Other dates need not end in the same terminal name. -/
theorem one_frame {A : Machine Input Policy M} (ok : Good T σ A)
    (pre : (graph T A).path A.start m i v) (budget : i+l ≤ T) (z : M) :
    ∃ p : Policy, ∀ w, (graph T A).path m z l w →
      Accurate σ p (R^T*v + frame T i * w) := by
  obtain ⟨s, hs, endS, hval⟩ := pre
  let pad := List.replicate (T-(i+l)) zero
  refine ⟨A.out (pad.foldl (A.write 0) z), ?_⟩
  rintro w ⟨u, hu, endU, valueU⟩
  have length : (s ++ u ++ pad).length = T := by
    simp only [pad, List.length_append, List.length_replicate, hs, hu]
    omega
  have valid := on_word ok _ length
  rw [List.foldl_append, List.foldl_append, endS, endU] at valid
  have id : sumWord T (s++u++pad) = v + ρ^i*w := by
    have hpad : value ρ (contribution T) pad = 0 := zeros T _
    unfold sumWord
    rw [value_append, hpad, mul_zero, add_zero, value_append, hval, hs, valueU]
  rw [id, mul_add, ← mul_assoc, cancel_frame (by omega : i ≤ T)] at valid
  exact valid

theorem common_receipt {p : Policy} {x y : ℂ}
    (one : Accurate σ p x) (two : Accurate σ p y) (q : Bool)
    (gap : |proj (p.probe q) (x-y)| ≤ 2*σ) :
    |proj q (x-y)| ≤ 2*σ^3 := by
  rw [proj_sub, abs_le] at gap
  let r := (proj (p.probe q) x + proj (p.probe q) y)/2
  have a := one q r (by unfold r; rw [abs_le]; constructor <;> linarith)
  have b := two q r (by unfold r; rw [abs_le]; constructor <;> linarith)
  rw [proj_sub, abs_le]
  rw [abs_le] at a b
  constructor <;> linarith

structure Setup (P : Scale) : Prop where
  dates : ∃ q, P.T = 2*q ∧ Record q θ
  balance : 1 ≤ P.S * P.σ
  delta : P.δ = 2 * Real.sqrt 2 * P.σ^3

theorem make_scale {q : ℕ} (record : Record q θ) (big : 2^18 ≤ 2*q) (W : ℕ) :
    ∃ P : Scale, Setup P ∧ P.T = 2*q ∧ P.W = W ∧ P.σ = 1/Real.sqrt (2*q) := by
  let T := 2*q
  let s := 1/Real.sqrt (T:ℝ)
  let S := ⌈Real.sqrt (T:ℝ)⌉₊
  have ht : 0 < T := by unfold T; omega
  have realT : (2:ℝ)^18 ≤ T := by exact_mod_cast (show 2^18 ≤ T from big)
  have st : 512 ≤ Real.sqrt (T:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by linarith)
  have st' : 0 < Real.sqrt (T:ℝ) := by linarith
  have hs : 0 < s := by unfold s; positivity
  have unit : s^2*T = 1 := by
    unfold s
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have low : 1 ≤ S*s := by
    unfold s S
    rw [← mul_div_assoc, mul_one, le_div_iff₀ st', one_mul]
    exact Nat.le_ceil _
  have sh : s ≤ 1/12 := by
    unfold s
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have sm : S^2 ≤ 4*T := by
    have ceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (T:ℝ))
    have aux : (S:ℝ) ≤ 2*Real.sqrt (T:ℝ) := by unfold S; linarith
    have bound := pow_le_pow_left₀ (Nat.cast_nonneg S) aux 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at bound
    norm_num at bound
    exact_mod_cast bound
  have lt (r : ℕ) (h : r < S) : r^2 ≤ T := by
    have e := (Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg T)).1
      (Nat.lt_ceil.mp h).le
    exact_mod_cast e
  have sq : 2*Real.sqrt 2 * s^3 ≤ 3*s^3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have small : 2*Real.sqrt 2 * s^3 ≤ s := by
    have e := pow_le_pow_left₀ hs.le sh 2
    apply sq.trans
    nlinarith [mul_le_mul_of_nonneg_right e hs.le]
  let P : Scale := ⟨T, S, W, s, 2*Real.sqrt 2*s^3, big, sm, lt,
    Nat.ceil_pos.mpr st', hs, sh, unit, small, sq⟩
  exact ⟨P, ⟨⟨q, rfl, record⟩, low, rfl⟩, rfl, rfl, by simp [P, s, T]⟩

variable {P : Scale} {A : Machine Input Policy M} {r t : ℕ}

theorem scale_error (P : Scale) : P.σ^3 * P.T = P.σ := by
  rw [pow_succ', mul_assoc, P.unit, mul_one]

theorem Setup.sine (H : Setup P) {a b : ℕ} (ha : 2*a < P.T) (hb : 2*b < P.T)
    (ne : a ≠ b) : P.δ < |Real.sin (a*θ-b*θ)| * P.σ := by
  obtain ⟨q, tq, rec⟩ := H.dates
  have big := P.large
  have sep := sine_pair rec (by omega) (a:=a) (b:=b) (by omega) (by omega) ne
  have h : (P.T:ℝ) = 2*q := by exact_mod_cast tq
  rw [← h] at sep
  have ht : 0 < (P.T:ℝ) := by exact_mod_cast P.pos
  rw [H.delta]
  apply (mul_lt_mul_of_pos_right sep P.positive).trans_eq'
  rw [div_mul_eq_mul_div, div_eq_iff ht.ne', mul_assoc (2*Real.sqrt 2) (P.σ^3), scale_error]

theorem Setup.chord (H : Setup P) (a b : ℕ)
    (ha : 2*a < P.T) (hb : 2*b < P.T) (ne : a ≠ b) : P.δ < ‖ρ^a-ρ^b‖ * P.σ := by
  have e := chord_lower (a*(-θ)) (b*(-θ))
  rw [cis_nat, cis_nat, show (a:ℝ)*(-θ)-b*(-θ) = -(a*θ-b*θ) by ring,
    Real.sin_neg, abs_neg] at e
  exact (H.sine ha hb ne).trans_le (mul_le_mul_of_nonneg_right e P.positive.le)

theorem near_angles (s : ℕ) (D : Finset ℕ) (many : 1 < D.card) :
    ∃ l ∈ D, ∃ l' ∈ D, l ≠ l' ∧ ‖ρ^(s+l)-ρ^(s+l')‖*D.card ≤ 7 := by
  obtain ⟨l, hl, k, hk, ne, ok⟩ := chord_near D (fun i => ((s+i:ℕ):ℝ)*(-θ)) many
  rw [cis_nat, cis_nat] at ok
  exact ⟨l, hl, k, hk, ne, ok⟩

theorem short_bound (h : (graph P.T A).path m z l v) (hs : 2*l < P.T) : ‖v‖ ≤ 1/2 := by
  obtain ⟨w, e, _, rfl⟩ := h
  apply (word_bound _ _).trans
  rw [e]
  have ht : 0 < (P.T:ℝ) := by exact_mod_cast P.pos
  rw [div_le_iff₀ ht]
  have b : (2:ℝ)*l < P.T := by exact_mod_cast hs
  linarith

def FrameTest (P : Scale) (A : Machine Input Policy M) (m z : M) (l i : ℕ)
    (probe : Bool → Bool) : Prop :=
  ∀ x y, (graph P.T A).path m z l x → (graph P.T A).path m z l y → ∀ j,
    |proj (probe j) (frame P.T i * (x-y))| ≤ 2*P.σ →
    |proj j (frame P.T i * (x-y))| ≤ 2*P.σ^3

theorem frame_test (ok : Good P.T P.σ A)
    (hist : ∃ b, (graph P.T A).path A.start m i b) (fit : i+l ≤ P.T) (z : M) :
    ∃ probe, FrameTest P A m z l i probe := by
  obtain ⟨b, pre⟩ := hist
  obtain ⟨p, policy⟩ := one_frame ok pre fit z
  refine ⟨p.probe, ?_⟩
  intro x y hx hy j
  have h := common_receipt (policy x hx) (policy y hy) j
  rwa [add_sub_add_left_eq_sub, ← mul_sub] at h

theorem have_frame (ok : Good P.T P.σ A) (src : Dates (graph P.T A) m r t) (hr : 0 < r)
    (fit : 2*(t+l) < P.T) (z : M) : ∃ i ≤ t, ∃ probe, FrameTest P A m z l i probe := by
  obtain ⟨D, size, legal⟩ := src
  obtain ⟨i, hi⟩ := card_pos.mp (hr.trans_le size)
  obtain ⟨le, h⟩ := legal i hi
  exact ⟨i, le, frame_test ok h (by omega) z⟩

theorem two_small (H : Setup P) {x y : ℂ}
    (h : ∀ j, |proj j (frame P.T i * (x-y))| ≤ 2*P.σ^3) : ‖x-y‖ ≤ P.δ := by
  let z := frame P.T i * (x-y)
  have x2 : |z.re| ≤ 2*P.σ^3 := h true
  have y2 : |z.im| ≤ 2*P.σ^3 := h false
  have le : ‖z‖^2 ≤ (2*Real.sqrt 2*P.σ^3)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have u := pow_le_pow_left₀ (abs_nonneg _) x2 2
    have v := pow_le_pow_left₀ (abs_nonneg _) y2 2
    rw [sq_abs] at u v
    nlinarith
  unfold z at le
  rw [norm_mul, unit_frame, one_mul] at le
  rw [H.delta]
  have pos := P.positive
  nlinarith [show 0 < 2*Real.sqrt 2*P.σ^3 by positivity, norm_nonneg (x-y)]

theorem jump (H : Setup P) (ok : Good P.T P.σ A)
    (src : Dates (graph P.T A) m r t) (hr : 0 < r) (fit : 2*(t+l) < P.T)
    {x y : ℂ} (hx : (graph P.T A).path m z l x) (hy : (graph P.T A).path m z l y)
    (close : ‖x-y‖ ≤ 2*P.σ) : ‖x-y‖ ≤ P.δ := by
  obtain ⟨i, _, p, test⟩ := have_frame ok src hr fit z
  apply two_small (i:=i) H
  intro j
  apply test x y hx hy j
  exact (proj_le _ _).trans (by rw [norm_mul, unit_frame, one_mul]; exact close)

#print axioms R_unit
#print axioms R_as_angle
#print axioms rho_unit
#print axioms cancel_pow
#print axioms cancel_frame
#print axioms unit_frame
#print axioms proj_le
#print axioms proj_sub
#print axioms prefix_size
#print axioms prefix_snoc
#print axioms extend_word
#print axioms sum_word_snoc
#print axioms real_dynamics
#print axioms zeros
#print axioms word_bound
#print axioms stationary
#print axioms on_word
#print axioms one_frame
#print axioms common_receipt
#print axioms make_scale
#print axioms scale_error
#print axioms Setup.sine
#print axioms Setup.chord
#print axioms near_angles
#print axioms short_bound
#print axioms frame_test
#print axioms have_frame
#print axioms two_small
#print axioms jump

end PhaseCost.Rotation
