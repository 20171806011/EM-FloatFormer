import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

/-! A budgeted post-experiment audit: signatures of mandatory-anchor blocks,
    a fixed nonlinear sketch, and what a common suffix can force. -/
namespace Pad

abbrev Pair := Bool × Bool
abbrev Word (d : ℕ) := Fin d → Pair

def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sign_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num [sg]

theorem sign_xor (a b : Bool) : sg (a ^^ b) = sg a * sg b := by
  cases a <;> cases b <;> norm_num [sg]

def dot (s x : Pair) : Bool := (s.1 && x.1) ^^ (s.2 && x.2)
def bend (x : Pair) : Bool := x.1 && x.2

theorem pair_ortho (s t : Pair) :
    (∑ x : Pair, sg (dot s x) * sg (dot t x)) = if s = t then 4 else 0 := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, sg, dot]

theorem pair_bent (s : Pair) :
    (∑ x : Pair, sg (dot s x) * sg (bend x)) = 2 * sg (bend s) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, sg, dot, bend]

def chi {d : ℕ} (s x : Word d) : ℝ := ∏ i, sg (dot (s i) (x i))
def bent {d : ℕ} (x : Word d) : ℝ := ∏ i, sg (bend (x i))

theorem word_card (d : ℕ) : Fintype.card (Word d) = 4 ^ d := by simp [Word, Pair]

theorem bent_sq {d : ℕ} (s : Word d) : bent s ^ 2 = 1 := by
  simp [bent, ← Finset.prod_pow, sign_sq]

theorem chi_sq {d : ℕ} (s x : Word d) : chi s x ^ 2 = 1 := by
  simp [chi, ← Finset.prod_pow, sign_sq]

theorem word_ortho {d : ℕ} (s t : Word d) :
    (∑ x : Word d, chi s x * chi t x) = if s = t then (4:ℝ)^d else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Pair) => sg (dot (s i) x) * sg (dot (t i) x))]
  simp_rw [pair_ortho]
  split
  · subst t; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem all_bent {d : ℕ} (s : Word d) :
    (∑ x : Word d, chi s x * bent x) = 2 ^ d * bent s := by
  unfold chi bent
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Pair) => sg (dot (s i) x) * sg (bend x))]
  simp [pair_bent, Finset.prod_mul_distrib]

theorem all_bent_sq {d : ℕ} (s : Word d) :
    (∑ x : Word d, chi s x * bent x) ^ 2 = (4:ℝ) ^ d := by
  rw [all_bent,mul_pow,bent_sq,mul_one,← pow_mul,mul_comm d, pow_mul]
  norm_num

/-- Within a single legal streaming audit, the first p block pairs are
retained, and only one checksum bit is used for every remaining block.
The sign of the xor of the mandatory anchor bits occurs twice and cancels.
The address bit is y and the world bit is g. -/
def score {p q : ℕ} (s u : Word p) (t : Word q) (g h : Bool) (r : ℝ) : ℝ :=
  (∑ y : Bool, sg (g && y) * sg (h && y)) *
  (∑ x : Word p, chi s x * chi u x) *
  (∑ z : Word q, chi t z * bent z) * r / (2 * 4 ^ p * 4 ^ q)

theorem mode_dot (g h : Bool) :
    (∑ y : Bool, sg (g && y) * sg (h && y)) = if g = h then 2 else 0 := by
  cases g <;> cases h <;> norm_num [Fintype.sum_bool,sg]

theorem exact_cube {p q : ℕ} (s u : Word p) (t : Word q) (g h : Bool) (r : ℝ) :
    score s u t g h r =
      if g = h ∧ s = u then r * bent t / 2^q else 0 := by
  rw [score, mode_dot, word_ortho, all_bent]
  by_cases hg : g = h <;> by_cases hs : s = u <;> simp [hg, hs]
  have h4 : (4:ℝ) ^ q = 2^q * 2^q := by rw [←mul_pow]; norm_num
  rw [h4]
  field_simp

theorem exact_energy {p q : ℕ} (s : Word p) (t : Word q) (g : Bool) (r : ℝ) :
    score s s t g g r ^ 2 = r^2 / 4^q := by
  rw [exact_cube, ite_eq_left ⟨rfl,rfl⟩, div_pow, mul_pow, bent_sq, mul_one,
      ←pow_mul, mul_comm q, pow_mul]
  norm_num

theorem signal_iff {p q : ℕ} (s u : Word p) (t : Word q) (g h : Bool) {r : ℝ}
    (hr : r ≠ 0) : score s u t g h r ≠ 0 ↔ (g = h ∧ s = u) := by
  rw [exact_cube]
  have hb : bent t ≠ 0 := by
    intro e
    have a := bent_sq t
    rw [e] at a
    norm_num at a
  split
  · exact iff_of_true (div_ne_zero (mul_ne_zero hr hb) (by positivity)) (by assumption)
  · simp [*]

/-- Strictly noisy cover: marginalising an unobserved anchor erases the
whole truth-label dependence, but a full-record answer has a positive gap. -/
def bsc (r : ℝ) (u f : Bool) : ℝ := if u=f then (1+r)/2 else (1-r)/2

theorem hide_anchor (r : ℝ) (u f : Bool) :
    bsc r u (f ^^ false) + bsc r u (f ^^ true) = 1 := by
  cases u <;> cases f <;> simp [bsc] <;> ring

theorem force_answer (r : ℝ) (u f : Bool) :
    bsc r u u - bsc r u f = if u=f then 0 else r := by
  by_cases h : u=f <;> simp [bsc,h]; ring

theorem same_suffix {J Q : Type} (enc : (J → Bool) → Q) (report : Q → J → Bool)
    (common : J → Bool)
    (fit : ∀ a i, report (enc a) i = (a i ^^ common i)) : Function.Injective enc := by
  intro a b h
  funext i
  have e := fit a i
  rw [h, fit] at e
  exact Bool.xor_left_inj.mp e.symm

theorem hard_names {J Q : Type} [Fintype J] [Fintype Q]
    (enc : (J → Bool) → Q) (report : Q → J → Bool) (common : J → Bool)
    (fit : ∀ a i, report (enc a) i = (a i ^^ common i)) :
    2 ^ Fintype.card J ≤ Fintype.card Q := by
  classical
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc (same_suffix enc report common fit)

end Pad

/-! Conditional-expectation geometry for a finite, deterministic message.
    The Gram contraction depends on output cardinality, not pad length. -/
namespace Frame
open Finset

variable {X S O : Type} [Fintype X] [Fintype S] [Fintype O]

def ip (f g : X → ℝ) : ℝ := ∑ x, f x * g x

def ortho (e : S → X → ℝ) : Prop := ∀ i j, ip (e i) (e j) = by
  classical
  exact if i = j then 1 else 0

theorem swap (f g : X → ℝ) : ip f g = ip g f := by
  unfold ip; simp [mul_comm]

theorem diag (f : X → ℝ) : 0 ≤ ip f f :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem cs (f g : X → ℝ) : ip f g ^ 2 ≤ ip f f * ip g g := by
  simpa only [ip, pow_two] using sum_mul_sq_le_sq_mul_sq univ f g

theorem cross (f g : X → ℝ) : 2 * |ip f g| ≤ ip f f + ip g g := by
  have h := cs f g
  have a := diag f
  have b := diag g
  have d := sq_abs (ip f g)
  by_contra! h'
  have k := sq_pos_of_pos (sub_pos.mpr h')
  nlinarith [sq_nonneg (ip f f - ip g g), mul_nonneg
    (show 0 ≤ ip f f + ip g g by linarith) (show 0 ≤ 2*|ip f g|-(ip f f+ip g g) by linarith)]

def proj (e : S → X → ℝ) (f : X → ℝ) : X → ℝ :=
  fun x => ∑ i, ip f (e i) * e i x

theorem ip_proj (e : S → X → ℝ) (f g : X → ℝ) :
    ip (proj e f) g = ∑ i, ip f (e i) * ip (e i) g := by
  simp only [ip, proj, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem coeff {e : S → X → ℝ} (he : ortho e) (f : X → ℝ) (j : S) :
    ip (proj e f) (e j) = ip f (e j) := by
  classical
  rw [ip_proj, sum_eq_single j]
  · simp [he j j]
  · intro i _ hij; simp [he i j,hij]
  · simp

theorem projected {e : S → X → ℝ} (he : ortho e) (f g : X → ℝ) :
    ip (proj e f) (proj e g) = ip (proj e f) g := by
  rw [swap,ip_proj]
  simp_rw [fun i => swap (e i) (proj e f), coeff he]
  rw [ip_proj]
  exact sum_congr rfl (fun i _ => by rw [swap g (e i), mul_comm])

theorem norm_proj {e : S → X → ℝ} (he : ortho e) (f : X → ℝ) :
    ip (proj e f) (proj e f) = ∑ i, ip f (e i)^2 := by
  rw [projected he, ip_proj]
  exact sum_congr rfl (fun i _ => by rw [swap (e i) f,pow_two])

theorem bessel {e : S → X → ℝ} (he : ortho e) (f : X → ℝ) :
    (∑ i, ip f (e i)^2) ≤ ip f f := by
  rw [←norm_proj he]
  have h := cs (proj e f) f
  rw [←projected he, pow_two] at h
  rcases (diag (proj e f)).eq_or_lt with h' | h'
  · exact h'.symm.le.trans (diag f)
  · exact le_of_mul_le_mul_left h h'

def gram (f : S → X → ℝ) (e : O → X → ℝ) (i j : S) : ℝ :=
  ip (proj e (f i)) (proj e (f j))

theorem trace_le {f : S → X → ℝ} {e : O → X → ℝ} (hf : ortho f) (he : ortho e) :
    (∑ i, gram f e i i) ≤ (Fintype.card O : ℝ) := by
  classical
  simp only [gram,norm_proj he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : O, (1:ℝ) := sum_le_sum (fun a _ => by
      simp_rw [fun i => swap (f i) (e a)]
      simpa [he a a] using bessel hf (e a))
    _ = _ := by simp

theorem frobenius_le {f : S → X → ℝ} {e : O → X → ℝ} (hf : ortho f) (he : ortho e) :
    (∑ i, ∑ j, gram f e i j ^ 2) ≤ (Fintype.card O : ℝ) := by
  refine le_trans ?_ (trace_le hf he)
  apply sum_le_sum
  intro i _
  unfold gram
  conv_lhs => simp only [projected he]
  exact bessel hf _

omit [Fintype S] in
theorem self_le {f : S → X → ℝ} {e : O → X → ℝ} (hf : ortho f) (he : ortho e) (i : S) :
    gram f e i i ≤ 1 := by
  classical
  rw [gram, norm_proj he]
  simpa [hf i i] using bessel he (f i)

omit [Fintype S] in
theorem cross_le {f : S → X → ℝ} {e : O → X → ℝ} (hf : ortho f) (he : ortho e) (i j : S) :
    |gram f e i j| ≤ 1 := by
  have h : 2 * |gram f e i j| ≤ gram f e i i + gram f e j j := cross _ _
  linarith [self_le hf he i, self_le hf he j]

open Pad

def raw {d : ℕ} (s : Word d) (x : Bool × Word d) : ℝ := sg x.1 * chi s x.2

theorem raw_ip {d : ℕ} (s t : Word d) :
    ip (raw s) (raw t) = if s=t then (2:ℝ) * 4^d else 0 := by
  unfold ip raw
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sg, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, neg_mul_neg,one_mul]
  rw [word_ortho]
  split <;> ring

def normalized {d : ℕ} (s : Word d) (x : Bool × Word d) : ℝ :=
  raw s x / Real.sqrt (2 * 4 ^ d)

theorem raw_frame (d : ℕ) : ortho (@normalized d) := by
  intro s t
  unfold ip normalized
  simp_rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity : 0 ≤ (2:ℝ)*4^d),← sum_div]
  change ip (raw s) (raw t) / _ = _
  rw [raw_ip]
  by_cases h : s=t <;> simp [h]

variable [DecidableEq O]

def mass (T : X → O) (a : O) : ℝ := ∑ x, if T x = a then (1 : ℝ) else 0

def cell (T : X → O) (a : O) (x : X) : ℝ :=
  if T x = a then 1 / Real.sqrt (mass T a) else 0

omit [Fintype O] in
theorem mass_pos {T : X → O} (onto : Function.Surjective T) (a : O) : 0 < mass T a := by
  obtain ⟨x,h⟩ := onto a
  exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨x,mem_univ x,by simp [h]⟩

omit [Fintype O] in
theorem cell_frame {T : X → O} (onto : Function.Surjective T) : ortho (cell T) := by
  intro i j
  by_cases eq : i=j
  · subst j
    rw [ite_eq_left rfl]
    calc
      _ = (∑ x, if T x = i then (1:ℝ) else 0) / mass T i := by
        rw [ip,sum_div]
        refine sum_congr rfl (fun x _ => ?_)
        by_cases h : T x=i
        · rw [cell,ite_eq_left h,ite_eq_left h,div_mul_div_comm,Real.mul_self_sqrt (mass_pos onto i).le,
            one_mul]
        · simp [cell,h]
      _ = 1 := div_self (mass_pos onto i).ne'
  · rw [ite_eq_right eq,ip]
    refine sum_eq_zero (fun x _ => ?_)
    by_cases h : T x=i <;> simp [cell,h,eq]

def avg (T : X → O) (f : X → ℝ) (o : O) : ℝ :=
  (∑ x, if T x = o then f x else 0) / mass T o

omit [Fintype O] in
theorem cell_coeff (T : X → O) (f : X → ℝ) (o : O) :
    ip f (cell T o) =
      (∑ x, if T x = o then f x else 0) / Real.sqrt (mass T o) := by
  rw [ip, sum_div]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : T x = o <;> simp [cell,h,div_eq_mul_inv]

theorem conditional {T : X → O} (onto : Function.Surjective T) (f : X → ℝ) (x : X) :
    proj (cell T) f x = avg T f (T x) := by
  rw [proj, sum_eq_single (T x)]
  · rw [cell_coeff, cell,ite_eq_left rfl, div_mul_div_comm, mul_one,
        Real.mul_self_sqrt (mass_pos onto _).le,avg]
  · intro a _ ha
    simp [cell,Ne.symm ha]
  · simp

omit [Fintype O] in
theorem scaled_avg (T : X → O) (f : X → ℝ) (o : O) (c : ℝ) :
    avg T (fun x => f x / c) o = avg T f o / c := by
  unfold avg
  rw [div_right_comm (∑ x, if T x=o then f x else 0)]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem expected_gram {d : ℕ} {T : Bool × Word d → O} (onto : Function.Surjective T)
    (s t : Word d) :
    gram normalized (cell T) s t =
      (∑ x, avg T (raw s) (T x) * avg T (raw t) (T x)) / (2 * 4^d) := by
  unfold gram ip normalized
  simp only [conditional onto, scaled_avg, div_mul_div_comm,
    Real.mul_self_sqrt (by positivity : 0 ≤ (2:ℝ) * 4^d),sum_div]

theorem truth_coin (a b c : ℝ) :
    ((∑ u : Bool, (1 + c * sg u * a) * (1 + c * sg u * b)) / 2) =
      1 + c^2 * a * b := by
  simp [sg]; ring

theorem pair_likelihood {d : ℕ} {T : Bool × Word d → O} (onto : Function.Surjective T)
    (s t : Word d) (c : ℝ) :
    ((∑ x, (∑ u : Bool,
        (1 + c * sg u * avg T (raw s) (T x)) *
        (1 + c * sg u * avg T (raw t) (T x))) / 2) / (2 * 4^d)) =
      1 + c^2 * gram normalized (cell T) s t := by
  simp_rw [truth_coin, mul_assoc (c^2)]
  rw [sum_add_distrib, ←mul_sum,expected_gram onto]
  simp only [sum_const,card_univ, Fintype.card_prod, Fintype.card_bool, word_card,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_one]
  field_simp

end Frame

/-! The mandatory anchor halves the projection budget. A checksum can
    spend this entire budget; there is no need for a power-of-four alphabet. -/
namespace Half
open Frame Pad Finset

variable {X S O : Type} [Fintype X] [Fintype S] [Fintype O]

def odd (f : Bool × X → ℝ) (x : Bool × X) : ℝ :=
  (f x - f (!x.1, x.2)) / 2

theorem keep_odd (f g : Bool × X → ℝ)
    (hg : ∀ x, g (true,x) = -g (false,x)) : ip f g = ip (odd f) g := by
  unfold ip
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl (fun x _ => ?_)
  simp [hg,odd]
  ring

theorem odd_half (f : Bool × X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ip (odd f) (odd f) ≤ ip f f / 2 := by
  unfold ip
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, sum_div]
  refine sum_le_sum (fun x _ => ?_)
  simp [odd]
  nlinarith [mul_nonneg (hf (false,x)) (hf (true,x))]

theorem half_trace {f : S → Bool × X → ℝ} {e : O → Bool × X → ℝ}
    (hf : ortho f) (he : ortho e)
    (antisym : ∀ i x, f i (true,x) = -f i (false,x))
    (pos : ∀ a x, 0 ≤ e a x) :
    (∑ i, gram f e i i) ≤ (Fintype.card O : ℝ)/2 := by
  classical
  simp only [gram,norm_proj he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : O, (1:ℝ)/2 := sum_le_sum (fun a _ => by
      simp_rw [fun i => swap (f i) (e a), fun i => keep_odd (e a) (f i) (antisym i)]
      refine le_trans (bessel hf _) ?_
      simpa [he a a] using odd_half (e a) (pos a))
    _ = _ := by simp [div_eq_mul_inv]

theorem half_frob {f : S → Bool × X → ℝ} {e : O → Bool × X → ℝ}
    (hf : ortho f) (he : ortho e)
    (antisym : ∀ i x, f i (true,x) = -f i (false,x))
    (pos : ∀ a x, 0 ≤ e a x) :
    (∑ i, ∑ j, gram f e i j ^ 2) ≤ (Fintype.card O : ℝ)/2 := by
  refine le_trans ?_ (half_trace hf he antisym pos)
  apply sum_le_sum
  intro i _
  unfold gram
  conv_lhs => simp only [projected he]
  exact bessel hf _

theorem antisym_norm {d : ℕ} (i x : Word d) :
    normalized i (true,x) = - normalized i (false,x) := by
  simp [normalized,raw,sg,neg_div]

omit [Fintype O] in
theorem cell_nonneg {d : ℕ} [DecidableEq O] {T : Bool × Word d → O}
    (onto : Function.Surjective T) (a : O) (x : Bool × Word d) :
    0 ≤ cell T a x := by
  have := mass_pos onto a
  rw [cell]
  split <;> positivity

theorem pad_budget {d : ℕ} [DecidableEq O] {T : Bool × Word d → O}
    (onto : Function.Surjective T) :
    (∑ i, gram normalized (cell T) i i) ≤ (Fintype.card O:ℝ)/2 ∧
    (∑ i, ∑ j, gram normalized (cell T) i j ^ 2) ≤ (Fintype.card O:ℝ)/2 :=
  ⟨half_trace (raw_frame d) (cell_frame onto) antisym_norm (cell_nonneg onto),
   half_frob (raw_frame d) (cell_frame onto) antisym_norm (cell_nonneg onto)⟩

/-- One arbitrary mask bit on the unfinished pair; the probe keeps x,
    including it in the nonlinear checksum x AND y. -/
def splitMoment (s : Pair) (x : Bool) : ℝ :=
  (∑ y : Bool, sg (dot s (x,y)) * sg (bend (x,y))) / 2

theorem split_formula (s : Pair) (x : Bool) :
    splitMoment s x = if x = s.2 then sg (s.1 && x) else 0 := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases x <;> norm_num [splitMoment,Fintype.sum_bool,dot,bend,sg]

theorem split_energy (s : Pair) :
    (∑ x : Bool, splitMoment s x ^ 2) / 2 = 1/2 := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [split_formula,Fintype.sum_bool,sg]

theorem whole_energy {p q : ℕ} (s x : Word p) (t : Word q) :
    (chi s x * bent t / 2 ^ q)^2 = (4:ℝ)^p / 4^(p+q) := by
  rw [div_pow,mul_pow,chi_sq,bent_sq,←pow_mul,mul_comm q,pow_mul,pow_add]
  norm_num
  field_simp

theorem partial_energy {p q : ℕ} (s x : Word p) (t : Word q) (u : Pair) :
    (∑ a : Bool, (chi s x * bent t / 2 ^ q * splitMoment u a)^2) / 2 =
      2*(4:ℝ)^p / 4^(p+1+q) := by
  simp_rw [mul_pow,whole_energy]
  rw [←mul_sum, mul_div_assoc,split_energy, pow_add,pow_add,pow_succ]
  field_simp
  norm_num

end Half

/-! Cumulative finite-sample bounds, with a light subset of the mask prior.
    No independence is required between candidate scores in one trial. -/
namespace Mix
open Finset

variable {S T : Type} [Fintype S] [Fintype T]

def H (G : T → S → S → ℝ) (i j : S) : ℝ := ∑ t, G t i j

theorem sum_sq_card {I : Type} (a : Finset I) (f : I → ℝ) :
    (∑ i ∈ a, f i)^2 ≤ (a.card:ℝ) * ∑ i ∈ a, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq a (fun _ => (1:ℝ)) f

theorem trace_bound (G : T → S → S → ℝ) (q : ℝ)
    (trace : ∀ t, (∑ i, G t i i) ≤ q) :
    (∑ i, H G i i) ≤ (Fintype.card T : ℝ) * q := by
  unfold H; rw [sum_comm]
  simpa using sum_le_sum (s:=univ) (fun t _ => trace t)

theorem frob_bound (G : T → S → S → ℝ) (q : ℝ)
    (frob : ∀ t, (∑ i, ∑ j, (G t i j)^2) ≤ q) :
    (∑ i, ∑ j, (H G i j)^2) ≤ (Fintype.card T : ℝ)^2 * q := by
  calc
    _ ≤ ∑ i, ∑ j, (Fintype.card T:ℝ) * ∑ t, (G t i j)^2 := by
      exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => by
        simpa only [card_univ,H] using sum_sq_card univ (fun t => G t i j)))
    _ = (Fintype.card T:ℝ) * ∑ t, ∑ i, ∑ j, (G t i j)^2 := by
      simp_rw [←mul_sum]
      congr 1
      rw [sum_comm (f:=fun (t:T) (i:S) => ∑ j, (G t i j)^2)]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ (Fintype.card T:ℝ) * ((Fintype.card T:ℝ) * q) := by
      exact mul_le_mul_of_nonneg_left (by simpa using sum_le_sum (s:=univ) (fun t _ => frob t))
        (Nat.cast_nonneg _)
    _ = _ := by ring

omit [Fintype S] in
theorem cumulative_cap (G : T → S → S → ℝ) (i j : S)
    (cross : ∀ t, 2 * G t i j ≤ G t i i + G t j j)
    {a : ℝ} (hi : H G i i ≤ a) (hj : H G j j ≤ a) : H G i j ≤ a := by
  unfold H at *
  have h := sum_le_sum (s:=univ) (fun t _ => cross t)
  rw [←mul_sum, sum_add_distrib] at h
  linarith

def light (D : S → ℝ) (a : ℝ) : Finset S := univ.filter (fun i => D i ≤ a)

theorem trim (D : S → ℝ) (a : ℝ) (hD : ∀ i, 0 ≤ D i) :
    ((Fintype.card S:ℝ) - (light D a).card) * a ≤ ∑ i, D i := by
  classical
  have h := sum_le_sum (s:=univ) (f:=fun i => a - if D i ≤ a then a else 0)
    (g:=D) (fun i _ => by split <;> linarith [hD i])
  rw [sum_sub_distrib,←sum_filter] at h
  simpa [light,sub_mul] using h

theorem most_light (D : S → ℝ) {a : ℝ} (pos : 0 < a) (hD : ∀ i, 0 ≤ D i)
    (tol : 16 * (∑ i, D i) ≤ (Fintype.card S:ℝ)*a) :
    15 * (Fintype.card S:ℝ) ≤ 16 * (light D a).card := by
  apply le_of_mul_le_mul_right _ pos
  linarith [trim D a hD]

theorem small_exp (x a : ℝ) (h : x ≤ a) : Real.exp x - 1 ≤ Real.exp a * |x| := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  calc
    _ ≤ Real.exp x * x := by linarith
    _ ≤ Real.exp a * |x| :=
      mul_le_mul_of_nonneg (Real.exp_le_exp.mpr h) (le_abs_self x) (Real.exp_pos x).le (abs_nonneg _)

theorem prod_bound (z : T → ℝ) (a : ℝ) (nonneg : ∀ t, 0 ≤ 1 + z t) (cap : ∑ t, z t ≤ a) :
    (∏ t, (1 + z t)) - 1 ≤ Real.exp a * |∑ t, z t| := by
  have h : (∏ t, (1 + z t)) ≤ Real.exp (∑ t, z t) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun t _ => nonneg t)
      (fun t _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  exact (sub_le_sub h (le_refl 1)).trans (small_exp _ _ cap)

omit [Fintype S] in
theorem one_pair (G : T → S → S → ℝ) (i j : S) {a r : ℝ}
    (hr : 0 ≤ r) (h : ∀ t, 0 ≤ 1 + r * G t i j) (cap : H G i j ≤ a) :
    (∏ t, (1 + r * G t i j)) - 1 ≤ Real.exp (r*a) * r * |H G i j| := by
  have aux := prod_bound (fun t => r * G t i j) (r*a) h
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left cap hr)
  rw [←mul_sum, abs_mul, abs_of_nonneg hr,←mul_assoc] at aux
  exact aux

def mass (G : T → S → S → ℝ) (I : Finset S) (r : ℝ) : ℝ :=
  ∑ p ∈ I ×ˢ I, ((∏ t, (1 + r * G t p.1 p.2)) - 1)

theorem l1_bound (M : S → S → ℝ) (I : Finset S) {L : ℝ} (hL : 0 ≤ L)
    (hM : (∑ i, ∑ j, (M i j)^2) ≤ L^2) :
    (∑ p ∈ I ×ˢ I, |M p.1 p.2|) ≤ (I.card:ℝ)*L := by
  have h1 := sum_sq_card (I ×ˢ I) (fun p => |M p.1 p.2|)
  simp only [sq_abs, card_product, Nat.cast_mul] at h1
  have h2 : (∑ p ∈ I ×ˢ I, (M p.1 p.2)^2) ≤ L^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) ?_
    rwa [Fintype.sum_prod_type]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [←pow_two, ←mul_pow] at h3
  exact le_of_sq_le_sq h3 (by positivity)

theorem mass_bound (G : T → S → S → ℝ) (I : Finset S) {a r L : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L)
    (nonneg : ∀ t i j, 0 ≤ 1 + r * G t i j)
    (cap : ∀ i ∈ I, ∀ j ∈ I, H G i j ≤ a)
    (fr : (∑ i, ∑ j, H G i j ^ 2) ≤ L^2) :
    mass G I r ≤ Real.exp (r*a)*r*((I.card:ℝ)*L) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l1_bound _ I hL fr)
    (show 0 ≤ Real.exp (r*a) * r by positivity))
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  exact one_pair G _ _ hr (fun t => nonneg t _ _) (cap _ hi _ hj)

/- Affine rows are diagonal in the character basis, hence there is no
    full off-diagonal Frobenius cost. -/
omit [Fintype S] in
theorem affine_bound (G : T → S → S → ℝ) (I : Finset S) {a r : ℝ}
    (hr : 0 ≤ r) (nonneg : ∀ t i, 0 ≤ 1 + r * G t i i)
    (cap : ∀ i ∈ I, H G i i ≤ a)
    (off : ∀ t i j, i ≠ j → G t i j = 0) :
    mass G I r ≤ (I.card:ℝ) * (Real.exp (r*a) - 1) := by
  classical
  rw [mass, sum_product]
  calc
    _ ≤ ∑ _ ∈ I, (Real.exp (r*a) - 1) := by
      apply sum_le_sum
      intro i hi
      rw [sum_eq_single_of_mem i hi]
      · have h0 : (∏ t, (1 + r * G t i i)) ≤ Real.exp (∑ t, r * G t i i) := by
          rw [Real.exp_sum]
          exact prod_le_prod₀ (fun t _ => nonneg t i)
            (fun t _ => by rw [add_comm]; exact Real.add_one_le_exp _)
        rw [←mul_sum] at h0
        exact sub_le_sub
          (h0.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cap i hi) hr))) (le_refl 1)
      · intro j _ hji; simp [fun t => off t i j (Ne.symm hji)]
    _ = _ := by simp [mul_sub]

end Mix

/-! Likelihood products, exact mixture mass, and the testing converse.
    Uniform null samples are lifted to raw atoms; the likelihood depends only
    on retained outputs. Side information is held fixed throughout. -/
namespace Trials
open Frame Pad Mix Finset

variable {S T X : Type} [Fintype S] [Fintype T] [Fintype X]

def mean (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem product_mean [DecidableEq T] (f : T → X → ℝ) :
    mean (fun x : T → X => ∏ t, f t (x t)) = ∏ t, mean (f t) := by
  classical
  unfold mean
  rw [←Fintype.prod_sum,prod_div_distrib]
  simp

theorem product_cross [DecidableEq T] (f g : T → X → ℝ) :
    mean (fun x : T → X => (∏ t, f t (x t)) * ∏ t, g t (x t)) =
      ∏ t, mean (fun z => f t z * g t z) := by
  simp_rw [← prod_mul_distrib]
  exact product_mean (fun t z => f t z * g t z)

abbrev Sample (d : ℕ) := (Bool × Word d) × Bool

def single {O : Type} [DecidableEq O] {d : ℕ}
    (A : Bool × Word d → O) (s : Word d) (c : ℝ) (x : Sample d) : ℝ :=
  1 + c * sg x.2 * avg A (raw s) (A x.1)

theorem single_mean {O : Type} [DecidableEq O] {d : ℕ}
    (A : Bool × Word d → O) (s : Word d) (c : ℝ) : mean (single A s c) = 1 := by
  rw [mean,Fintype.sum_prod_type]
  simp only [single, Fintype.sum_bool,sg,Bool.false_eq_true,ite_false,ite_true]
  simp_rw [show ∀ x : ℝ, 1 + c * -1 * x + (1 + c * 1 * x) = 2 from fun x => by ring]
  simp

theorem single_cross {O : Type} [Fintype O] [DecidableEq O] {d : ℕ}
    {A : Bool × Word d → O} (onto : Function.Surjective A)
    (s t : Word d) (c : ℝ) :
    mean (fun x => single A s c x * single A t c x) =
      1 + c^2 * gram normalized (cell A) s t := by
  rw [mean, Fintype.sum_prod_type, ←pair_likelihood onto]
  simp only [single, Fintype.card_prod, Fintype.card_bool, word_card,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← sum_div]
  ring

omit [Fintype S] in
theorem centred [Nonempty X] (I : Finset S) (f : S → X → ℝ) (G : T → S → S → ℝ)
    (r : ℝ) (h1 : ∀ i, mean (f i) = 1)
    (h2 : ∀ i j, mean (fun x => f i x * f j x) = ∏ t, (1 + r * G t i j)) :
    mean (fun x => (∑ i ∈ I, (f i x - 1))^2) = mass G I r := by
  have one : ((∑ _ : X, (1:ℝ)) / Fintype.card X) = 1 := by
    simp
  have cross (i j : S) :
      mean (fun x => (f i x - 1) * (f j x - 1)) = (∏ t, (1 + r * G t i j)) - 1 := by
    rw [←h2,mean,mean]
    simp only [sub_mul,mul_sub,mul_one,one_mul,sum_sub_distrib,sub_div,one]
    unfold mean at h1
    rw [h1,h1]
    ring
  rw [Mix.mass]
  simp_rw [fun p : S × S => (cross p.1 p.2).symm]
  simp only [mean,pow_two,sum_product, sum_mul,mul_sum,← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun x _ => mul_comm _ _))

theorem square_decision (a z : X → ℝ) (ha : ∀ x, a x ^ 2 ≤ 1) :
    (mean (fun x => a x * z x))^2 ≤ mean (fun x => z x ^ 2) := by
  have h : (∑ x, (a x)^2) ≤ (Fintype.card X:ℝ) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => ha i)
  have hc := (sum_mul_sq_le_sq_mul_sq univ a z).trans
    (mul_le_mul_of_nonneg_right h (sum_nonneg (fun i _ => sq_nonneg _)))
  rw [mean,mean,div_pow]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card X)).eq_or_lt with h'|h'
  · simp [←h']
  · rw [div_le_div_iff₀ (pow_pos h' _) h']
    convert mul_le_mul_of_nonneg_right hc h'.le using 1
    ring

omit [Fintype S] in
theorem centred_score (I : Finset S) (a : X → ℝ) (f : S → X → ℝ) :
    mean (fun x => a x * ∑ i ∈ I, (f i x - 1)) =
      ∑ i ∈ I, (mean (fun x => a x * f i x) - mean a) := by
  simp only [mean,mul_sum,mul_sub,mul_one, sum_sub_distrib,sub_div, sum_div]
  rw [sum_comm]
  congr 1
  exact sum_comm

omit [Fintype S] in
theorem light_score [Nonempty X] (I : Finset S) (a : X → ℝ) (f : S → X → ℝ)
    (G : T → S → S → ℝ) (r : ℝ) (ha : ∀ x, a x ^ 2 ≤ 1)
    (h1 : ∀ i, mean (f i) = 1)
    (h2 : ∀ i j, mean (fun x => f i x * f j x) = ∏ t, (1 + r * G t i j))
    (small : mass G I r ≤ ((I.card:ℝ)/8)^2) :
    |∑ i ∈ I, (mean (fun x => a x * f i x) - mean a)| ≤ (I.card:ℝ)/8 := by
  have h := square_decision a (fun x => ∑ i ∈ I, (f i x - 1)) ha
  rw [centred I f G r h1 h2, centred_score] at h
  exact le_of_sq_le_sq (by rw [sq_abs]; exact h.trans small) (by positivity)

theorem trim_decision (I : Finset S) (x y : S → ℝ) (c : ℝ)
    (hx : |∑ i ∈ I, (x i - c)| ≤ (I.card:ℝ)/8)
    (hy : |∑ i ∈ I, (y i - c)| ≤ (I.card:ℝ)/8)
    (outside : ∀ i, x i - y i ≤ 1)
    (most : 15 * (Fintype.card S:ℝ) ≤ 16 * (I.card:ℝ)) :
    (∑ i, (x i - y i)) ≤ 19 * (Fintype.card S:ℝ) / 64 := by
  classical
  have rem : (∑ i ∈ Iᶜ, (x i - y i)) ≤ (Fintype.card S:ℝ) - I.card := by
    refine le_trans (sum_le_sum (s:=Iᶜ) (fun i _ => outside i)) ?_
    simp [card_compl,Nat.cast_sub (card_le_univ I)]
  rw [←sum_add_sum_compl I]
  simp only [sum_sub_distrib] at hx hy ⊢
  rw [sum_sub_distrib] at rem
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

end Trials

/-! A finite-sample converse including numerical constants. -/
namespace Budget
open Mix Trials Finset

theorem damp {B z : ℝ} (hB : 1 ≤ B) (hz : 512*z ≤ Real.log (2*B)) :
    Real.exp z * z ≤ Real.sqrt B / 64 := by
  have bp : 0 < B := by linarith
  let u := Real.log (2*B) / 4
  have up : 0 ≤ u := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have h : z ≤ u / 128 := by unfold u; linarith
  have h' : z ≤ Real.exp u / 128 := by linarith [Real.add_one_le_exp u]
  have hs : Real.exp u * Real.exp u ≤ 2 * Real.sqrt B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_two,←Real.exp_add, ←Real.exp_add,
        show u+u+(u+u) = Real.log (2*B) from by unfold u; ring,
        Real.exp_log (by positivity),mul_pow,Real.sq_sqrt bp.le]
    linarith
  have aux := mul_le_mul_of_nonneg (Real.exp_le_exp.mpr (by linarith : z ≤ u)) h'
    (Real.exp_pos _).le (by positivity)
  linarith

theorem reduced {B N M T r : ℝ} (hB : 1 ≤ B) (hN : 0 < N)
    (hM : N ≤ 2*M)
    (h : 8192*r*T*B ≤ N * Real.log (2*B)) :
    Real.exp (r*(16*T*B/N))*r*(M*(T*Real.sqrt B)) ≤ (M/8)^2 := by
  have bp : 0 < B := by linarith
  have mp : 0 < M := by linarith
  have h1 : 512*(r*(16*T*B/N)) ≤ Real.log (2*B) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hN]
    linarith
  have h2 := damp hB h1
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ N*M*Real.sqrt B by positivity)
  rw [show Real.sqrt B / 64 * (N*M*Real.sqrt B) = N*M*B/64 from by
        rw [←Real.sq_sqrt bp.le] -- avoid expanding the radicand below
        simp [Real.sqrt_sq (Real.sqrt_nonneg B)]
        ring] at h3
  have h4 : 16*B*(Real.exp (r*(16*T*B/N))*r*(M*(T*Real.sqrt B))) ≤ N*M*B/64 := by
    convert h3 using 1
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 16*B by positivity)
  linarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ M*B by positivity),
    show 0 ≤ M^2*B by positivity]

theorem reduced_linear {N M T B r : ℝ} (hN : 4 ≤ N) (hM : N ≤ 2*M)
    (h : 8192*r*T*B ≤ N * Real.log (2*N)) (hr : 0 ≤ r*(16*T*B/N)) :
    M * (Real.exp (r*(16*T*B/N)) - 1) ≤ (M/8)^2 := by
  have np : 0 < N := by linarith
  have mp : 0 < M := by linarith
  have h1 : 512*(r*(16*T*B/N)) ≤ Real.log (2*N) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ np]
    linarith
  have h2 := damp (by linarith : 1 ≤ N) h1
  have h3 := small_exp _ _ (le_refl (r*(16*T*B/N)))
  rw [abs_of_nonneg hr] at h3
  have h4 : Real.sqrt N ≤ N/2 := le_of_sq_le_sq
    (by rw [Real.sq_sqrt np.le]; nlinarith) (by positivity)
  have h5 : Real.exp (r*(16*T*B/N)) - 1 ≤ M / 64 := by linarith
  linarith [mul_le_mul_of_nonneg_left h5 mp.le]

variable {S T X : Type} [Fintype S] [Fintype T] [Fintype X]

theorem indistinguishable [Nonempty X] (G : T → S → S → ℝ) (L : Bool → S → X → ℝ)
    (a : X → ℝ) (r B : ℝ)
    (hS : 4 ≤ (Fintype.card S:ℝ)) (hT : 0 < (Fintype.card T:ℝ))
    (hB : 1 ≤ B) (hr : 0 ≤ r)
    (prob : ∀ i, mean (fun x => a x * L false i x) - mean (fun x => a x * L true i x) ≤ 1)
    (test : ∀ x, a x ^ 2 ≤ 1)
    (diag : ∀ t i, 0 ≤ G t i i)
    (tr : ∀ t, (∑ i, G t i i) ≤ B)
    (fr : ∀ t, (∑ i, ∑ j, G t i j^2) ≤ B)
    (cross : ∀ t i j, 2 * G t i j ≤ G t i i + G t j j)
    (valid : ∀ t i j, 0 ≤ 1 + r * G t i j)
    (norm : ∀ g i, mean (L g i) = 1)
    (law : ∀ g i j, mean (fun x => L g i x * L g j x) = ∏ t, (1 + r * G t i j))
    (few : 8192*r*(Fintype.card T:ℝ)*B ≤ (Fintype.card S:ℝ) * Real.log (2*B) ∨
      ((∀ t i j, i ≠ j → G t i j = 0) ∧
       8192*r*(Fintype.card T:ℝ)*B ≤ (Fintype.card S:ℝ) * Real.log (2*Fintype.card S))) :
    (∑ i, (mean (fun x => a x * L false i x) - mean (fun x => a x * L true i x))) ≤
      19 * (Fintype.card S:ℝ) / 64 := by
  have sp : 0 < (Fintype.card S:ℝ) := by linarith
  have bp : 0 < B := by linarith
  let tau := 16*(Fintype.card T:ℝ)*B / Fintype.card S
  let I := light (fun i => H G i i) tau
  have ht : 0 < tau := by unfold tau; positivity
  have hp : ∀ i, 0 ≤ H G i i := fun i => sum_nonneg (fun t _ => diag t i)
  have hm : 15 * (Fintype.card S:ℝ) ≤ 16 * (I.card:ℝ) := by
    apply most_light _ ht hp
    unfold tau
    rw [mul_div_cancel₀ _ sp.ne']
    linarith [trace_bound G B tr]
  have cover : (Fintype.card S:ℝ) ≤ 2 * (I.card:ℝ) := by linarith
  have hi : ∀ i ∈ I, H G i i ≤ tau := fun i hx => (mem_filter.mp hx).2
  have small : Mix.mass G I r ≤ ((I.card:ℝ)/8)^2 := by
    rcases few with general | ⟨off,linear⟩
    · have hc : ∀ i ∈ I, ∀ j ∈ I, H G i j ≤ tau := fun i ei j ej =>
        cumulative_cap G i j (fun t => cross t i j) (hi i ei) (hi j ej)
      have hsq : (∑ i, ∑ j, H G i j ^ 2) ≤ ((Fintype.card T:ℝ) * Real.sqrt B)^2 := by
        rw [mul_pow, Real.sq_sqrt bp.le]
        exact frob_bound G B fr
      exact (mass_bound G I hr (by positivity) valid hc hsq).trans (reduced hB sp cover general)
    · exact (affine_bound G I hr (fun t i => valid t i i) hi off).trans
        (reduced_linear hS cover linear (mul_nonneg hr ht.le))
  exact trim_decision I _ _ (mean a)
    (light_score I a (L false) G r test (norm false) (law false) small)
    (light_score I a (L true) G r test (norm true) (law true) small) prob hm

end Budget

/-! Instantiation at all dimensions for arbitrary finite pad encoders,
    conditioned on fixed, pattern-independent side information. -/
namespace Probes
open Pad Frame Half Mix Trials Budget Finset

theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]

theorem raw_abs {d : ℕ} (s : Word d) (x : Bool × Word d) : |raw s x| = 1 := by
  have : |chi s x.2| = 1 := by
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,chi_sq,one_pow])
  rw [raw,abs_mul,this,sg_abs,mul_one]

theorem avg_bound {O : Type} [DecidableEq O] {d : ℕ}
    {A : Bool × Word d → O} (onto : Function.Surjective A)
    (s : Word d) (o : O) : |avg A (raw s) o| ≤ 1 := by
  have hp := mass_pos onto o
  rw [avg,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  unfold Frame.mass
  apply sum_le_sum
  intro x _
  split <;> simp [raw_abs]

theorem single_nonneg {O : Type} [DecidableEq O] {d : ℕ}
    {A : Bool × Word d → O} (onto : Function.Surjective A) (s : Word d)
    (c : ℝ) (hc : |c| ≤ 1) (x : Sample d) : 0 ≤ single A s c x := by
  have h : |c * sg x.2 * avg A (raw s) (A x.1)| ≤ 1 := by
    rw [abs_mul,abs_mul,sg_abs,mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (avg_bound onto _ _)).trans hc
  unfold single
  linarith [(abs_le.mp h).1]

variable {d : ℕ} {T : Type} [Fintype T] [DecidableEq T] {O : T → Type}
  [∀ t, Fintype (O t)] [∀ t, DecidableEq (O t)]

def G (A : ∀ t, Bool × Word d → O t) (t : T) (i j : Word d) : ℝ :=
  gram normalized (cell (A t)) i j

def L (A : ∀ t, Bool × Word d → O t) (c : Bool → T → ℝ)
    (g : Bool) (s : Word d) (x : T → Sample d) : ℝ :=
  ∏ t, single (A t) s (c g t) (x t)

omit [∀ t, Fintype (O t)] in
theorem normalized_L (A : ∀ t, Bool × Word d → O t) (c : Bool → T → ℝ)
    (g : Bool) (s : Word d) : mean (L A c g s) = 1 := by
  unfold L
  rw [product_mean (fun t x => single (A t) s (c g t) x)]
  simp [single_mean]

theorem pair_L {A : ∀ t, Bool × Word d → O t} (onto : ∀ t, Function.Surjective (A t))
    (c : Bool → T → ℝ) (r : ℝ) (hr : ∀ g t, c g t ^ 2 = r)
    (g : Bool) (s v : Word d) :
    mean (fun x => L A c g s x * L A c g v x) = ∏ t, (1 + r * G A t s v) := by
  unfold L
  rw [product_cross (fun t x => single (A t) s (c g t) x)
    (fun t x => single (A t) v (c g t) x)]
  apply prod_congr rfl
  intro t _
  rw [single_cross (onto t),hr,G]

omit [∀ t, Fintype (O t)] in
theorem acceptance {A : ∀ t, Bool × Word d → O t} (onto : ∀ t, Function.Surjective (A t))
    (c : Bool → T → ℝ) (hc : ∀ g t, |c g t| ≤ 1)
    (a : (T → Sample d) → ℝ) (test : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (g : Bool) (s : Word d) :
    0 ≤ mean (fun x => a x * L A c g s x) ∧ mean (fun x => a x * L A c g s x) ≤ 1 := by
  have p : ∀ x, 0 ≤ L A c g s x := fun x =>
    prod_nonneg (fun t _ => single_nonneg (onto t) s _ (hc g t) (x t))
  constructor
  · exact div_nonneg (sum_nonneg (fun x _ => mul_nonneg (test x).1 (p x))) (Nat.cast_nonneg _)
  · refine le_trans ?_ (normalized_L A c g s).le
    exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => mul_le_of_le_one_left
     (p x) (test x).2)) (Nat.cast_nonneg _)

/-- Conditional on every seed/side-information record, no b-bit channel schedule can
  uniformly distinguish the two worlds this early. For diagonal channels the second,
  stronger threshold applies. The functions need not be identical across trials. -/
theorem audit_converse {A : ∀ t, Bool × Word d → O t} (onto : ∀ t, Function.Surjective (A t))
    (c : Bool → T → ℝ) (r B : ℝ)
    (hd : 4 ≤ (4:ℝ)^d) (hT : 0 < (Fintype.card T:ℝ))
    (hB : 1 ≤ B) (cap : ∀ t, (Fintype.card (O t):ℝ)/2 ≤ B)
    (hr : 0 ≤ r) (rr : r ≤ 1) (hc : ∀ g t, c g t ^ 2 = r)
    (a : (T → Sample d) → ℝ) (test : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (few : 8192*r*(Fintype.card T:ℝ)*B ≤ (4:ℝ)^d * Real.log (2*B) ∨
      ((∀ t i j, i ≠ j → G A t i j = 0) ∧
       8192*r*(Fintype.card T:ℝ)*B ≤ (4:ℝ)^d * Real.log (2*4^d))) :
    (∑ i, (mean (fun x => a x * L A c false i x) - mean (fun x => a x * L A c true i x))) ≤
      19 * (4:ℝ)^d / 64 := by
  have hb : ∀ g t, |c g t| ≤ 1 := fun g t => le_of_sq_le_sq
    (by rw [sq_abs,hc,one_pow]; exact rr) zero_le_one
  have N : (Fintype.card (Word d):ℝ) = (4:ℝ)^d := by rw [word_card]; norm_num
  rw [←N]
  refine indistinguishable (G A) (L A c) a r B (N.symm ▸ hd) hT hB hr ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (normalized_L A c) (pair_L onto c r hc) ?_
  · intro i
    exact (sub_le_self _ (acceptance onto c hb a test true i).1).trans
      (acceptance onto c hb a test false i).2
  · intro x
    nlinarith [(test x).1,(test x).2]
  · exact fun _ _ => diag _
  · exact fun t => (pad_budget (onto t)).1.trans (cap t)
  · exact fun t => (pad_budget (onto t)).2.trans (cap t)
  · intro t i j
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) ?_
    exact cross _ _
  · intro t i j
    have h : |G A t i j| ≤ 1 := cross_le (raw_frame d) (cell_frame (onto t)) _ _
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hr]
  · rwa [N]

end Probes

/-! Point identification and the affine-channel dichotomy:
    either a character is reconstructible or its conditional mean vanishes. -/
namespace Columns
open Pad Frame Probes Finset

theorem contrast {I X : Type} (m : I → X → ℝ) :
    (∀ s t, ∃ x y, m s x ≠ sg y * m t x) ↔ ∀ s, ∃ x, m s x ≠ 0 := by
  constructor
  · intro h s
    obtain ⟨x,y,e⟩ := h s s
    refine ⟨x,fun k => ?_⟩
    simp [k] at e
  · intro h s t
    obtain ⟨x,hx⟩ := h s
    by_cases e : m s x = m t x
    · exact ⟨x,true,by simp [sg,←e]; intro h0; exact hx (by linarith)⟩
    · exact ⟨x,false,by simp [sg,e]⟩

abbrev X (d : ℕ) := Bool × Word d

variable {d : ℕ} {O : Type}

def add (x y : X d) : X d :=
  (x.1 ^^ y.1,fun i => ((x.2 i).1 ^^ (y.2 i).1,(x.2 i).2 ^^ (y.2 i).2))

theorem cancel (x y : X d) : add (add x y) y = x := by
  ext i <;> simp [add]

def translate (x y : X d) : X d ≃ X d :=
  ⟨fun a => add (add a x) y, fun a => add (add a y) x,
    fun a => by simp [cancel], fun a => by simp [cancel]⟩

theorem pair_add (s x y : Pair) :
    dot s (x.1 ^^ y.1,x.2 ^^ y.2) = (dot s x ^^ dot s y) := by
  rcases s with ⟨a,b⟩
  rcases x with ⟨c,d⟩
  rcases y with ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem raw_add (s : Word d) (x y : X d) :
    raw s (add x y) = raw s x * raw s y := by
  simp only [raw,add,chi,pair_add,sign_xor,prod_mul_distrib]
  ring

/-- Translation-invariant fibres; in particular the fibres of any affine map. -/
def linearCells (A : X d → O) : Prop :=
  ∀ x y, A x = A y → ∀ z, A (add z x) = A (add z y)

def seen (A : X d → O) (s : Word d) : Prop :=
  ∀ x y, A x = A y → raw s x = raw s y

theorem invisible {A : X d → O} {s : Word d} (lin : linearCells A) (miss : ¬seen A s) :
    ∃ e : X d ≃ X d, ∀ x, A (e x) = A x ∧ raw s (e x) = -raw s x := by
  unfold seen at miss
  push Not at miss
  obtain ⟨x,y,ha,hd⟩ := miss
  have dx : (raw s x)^2 = 1 := by rw [←sq_abs,raw_abs,one_pow]
  have dy : (raw s y)^2 = 1 := by rw [←sq_abs,raw_abs,one_pow]
  have e : raw s x = -raw s y := (sq_eq_sq_iff_eq_or_eq_neg.mp (dx.trans dy.symm)).resolve_left hd
  refine ⟨translate x y,fun z => ?_⟩
  change A (add (add z x) y) = A z ∧ raw s (add (add z x) y) = -raw s z
  constructor
  · rw [←lin x y ha,cancel]
  · rw [raw_add,raw_add,e,mul_assoc,neg_mul,←pow_two,dy]
    ring

variable [DecidableEq O]

theorem vanish {A : X d → O} {s : Word d} (lin : linearCells A) (miss : ¬seen A s) (o : O) :
    avg A (raw s) o = 0 := by
  obtain ⟨e,he⟩ := invisible lin miss
  let f := fun x => if A x=o then raw s x else 0
  have hh : ∑ x, f x = -(∑ x, f x) := by
    calc
      _ = ∑ x, f (e x) := (Equiv.sum_comp e f).symm
      _ = _ := by
        rw [←sum_neg_distrib]
        refine sum_congr rfl (fun x _ => ?_)
        simp only [f,(he x).1,(he x).2]
        split <;> simp
  have hz : ∑ x, f x = 0 := by linarith
  change (∑ x, f x) / _ = _
  rw [hz,zero_div]

theorem recover {A : X d → O} {s : Word d} (onto : Function.Surjective A) (yes : seen A s)
    (z : X d) : avg A (raw s) (A z) = raw s z := by
  rw [avg,div_eq_iff (mass_pos onto _).ne',Frame.mass, mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : A x = A z
  · simp [h,yes x z h]
  · simp [h]

variable [Fintype O]

theorem affine_diag {A : X d → O} (onto : Function.Surjective A) (lin : linearCells A)
    (s t : Word d) (ne : s ≠ t) : gram normalized (cell A) s t = 0 := by
  rw [expected_gram onto]
  by_cases hs : seen A s
  · by_cases ht : seen A t
    · simp_rw [recover onto hs,recover onto ht]
      change ip (raw s) (raw t) / _ = _
      rw [raw_ip,ite_eq_right ne,zero_div]
    · simp [vanish lin ht]
  · simp [vanish lin hs]

theorem affine_visible {A : X d → O} (onto : Function.Surjective A) (lin : linearCells A)
    (s : Word d) : gram normalized (cell A) s s = 1 ↔ seen A s := by
  rw [expected_gram onto]
  by_cases hs : seen A s
  · simp_rw [recover onto hs]
    change ip (raw s) (raw s) / _ = 1 ↔ _
    rw [raw_ip,ite_eq_left rfl,div_self (by positivity)]
    exact iff_of_true rfl hs
  · simp [hs,vanish lin hs]

end Columns

/-! Learning a successful answer rule under a nonadaptive design costs
    more than detecting which old-information obstruction is present. -/
namespace Learn
open Pad Frame Half Mix Trials Budget Probes Finset
variable {S T X : Type} [Fintype S] [Fintype T] [Fintype X]

theorem quadratic (N p z : ℝ) (hN : 0 < N) (hp : p^2 ≤ p) :
    p*z ≤ N/4 * p + z*z/N := by
  rw [←sub_le_iff_le_add',le_div_iff₀ hN]
  nlinarith [sq_nonneg (N*p-2*z),mul_le_mul_of_nonneg_left hp (sq_nonneg N)]

theorem score (N : ℝ) (p z : X → ℝ) (hN : 0 < N) (hp : ∀ x, p x ^ 2 ≤ p x) :
    mean (fun x => p x * z x) ≤ N/4 * mean p + mean (fun x => z x * z x)/N := by
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) (fun x _ => quadratic N (p x) (z x) hN (hp x))) (Nat.cast_nonneg _)) ?_
  rw [sum_add_distrib, ←mul_sum, ←sum_div, add_div]
  unfold mean
  exact le_of_eq (by ring)

theorem second {N B T r : ℝ} (hN : 4 ≤ N)
    (h : 8192*r*T*B ≤ N * Real.log (2*N)) (hr : 0 ≤ r*(16*T*B/N)) :
    Real.exp (r*(16*T*B/N)) ≤ N/3 := by
  have np : 0 < N := by linarith
  have h1 : 512*(r*(16*T*B/N)) ≤ Real.log (2*N) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ np]
    linarith
  have h2 := damp (by linarith : 1 ≤ N) h1
  have h3 := small_exp _ _ (le_refl (r*(16*T*B/N)))
  rw [abs_of_nonneg hr] at h3
  have h4 : Real.sqrt N ≤ N := le_of_sq_le_sq
    (by rw [Real.sq_sqrt np.le]; nlinarith) np.le
  linarith

omit [Fintype S] in
theorem diagonal_moment (G : T → S → S → ℝ) (i : S) {r tau : ℝ}
    (valid : ∀ t, 0 ≤ 1 + r * G t i i)
    (hr : 0 ≤ r) (cap : H G i i ≤ tau) :
    (∏ t, (1 + r * G t i i)) ≤ Real.exp (r*tau) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cap hr))
  rw [H,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun t _ => valid t)
    (fun t _ => by rw [add_comm]; exact Real.add_one_le_exp _)

theorem mask_converse (G : T → S → S → ℝ) (L p : S → X → ℝ)
    (r B : ℝ) (hS : 4 ≤ (Fintype.card S:ℝ)) (hT : 0 < (Fintype.card T:ℝ))
    (hB : 1 ≤ B) (hr : 0 ≤ r)
    (prob : ∀ i, mean (fun x => p i x * L i x) ≤ 1)
    (test : ∀ i x, p i x ^ 2 ≤ p i x)
    (disjoint : ∀ I : Finset S, (∑ i ∈ I, mean (p i)) ≤ 1)
    (diag : ∀ t i, 0 ≤ G t i i)
    (tr : ∀ t, (∑ i, G t i i) ≤ B)
    (law : ∀ i, mean (fun x => L i x * L i x) = ∏ t, (1 + r * G t i i))
    (few : 8192*r*(Fintype.card T:ℝ)*B ≤ (Fintype.card S:ℝ) * Real.log (2*Fintype.card S)) :
    (∑ i, mean (fun x => p i x * L i x)) ≤ 31 * (Fintype.card S:ℝ) / 48 := by
  classical
  have sp : 0 < (Fintype.card S:ℝ) := by linarith
  have bp : 0 < B := by linarith
  let tau := 16*(Fintype.card T:ℝ)*B / Fintype.card S
  let I := light (fun i => H G i i) tau
  have ht : 0 < tau := by unfold tau; positivity
  have hp : ∀ i, 0 ≤ H G i i := fun i => sum_nonneg (fun t _ => diag t i)
  have hm : 15 * (Fintype.card S:ℝ) ≤ 16 * (I.card:ℝ) := by
    apply most_light _ ht hp
    unfold tau
    rw [mul_div_cancel₀ _ sp.ne']
    linarith [trace_bound G B tr]
  have hi : ∀ i ∈ I, H G i i ≤ tau := fun i hx => (mem_filter.mp hx).2
  have hs (i : S) (ei : i ∈ I) :
      mean (fun x => p i x * L i x) ≤ (Fintype.card S:ℝ)/4*mean (p i) + 1/3 := by
    have bound : mean (fun x => L i x * L i x) ≤ (Fintype.card S:ℝ) / 3 := by
      rw [law]
      exact (diagonal_moment G i (fun t => add_nonneg zero_le_one (mul_nonneg hr (diag t i))) hr
        (hi i ei)).trans (second hS few (mul_nonneg hr ht.le))
    refine (score _ _ _ sp (test i)).trans ?_
    have := (div_le_iff₀ sp).mpr (show mean (fun x => L i x * L i x) ≤ 1/3*(Fintype.card S:ℝ)
      by linarith)
    linarith
  have good := sum_le_sum hs
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at good
  have rem : (∑ i ∈ Iᶜ, mean (fun x => p i x * L i x)) ≤ (Fintype.card S:ℝ)-I.card := by
    refine le_trans (sum_le_sum (s:=Iᶜ) (fun i _ => prob i)) ?_
    simp [card_compl,Nat.cast_sub (card_le_univ I)]
  rw [←sum_add_sum_compl I]
  linarith [mul_le_mul_of_nonneg_left (disjoint I) sp.le]

/-- The two tasks indexed by any two different masks have canonical signed
    answers separated in squared L2, even at a known, fixed world mode. -/
theorem separation {d : ℕ} (s v : Word d) (h : s ≠ v) :
    (∑ x, (chi s x - chi v x)^2) = 2*(4:ℝ)^d := by
  simp_rw [sub_sq, chi_sq, mul_assoc (2:ℝ), sum_add_distrib, sum_sub_distrib, ←mul_sum]
  rw [word_ortho s v,ite_eq_right h]
  simp; ring

theorem decode_gap (a b w : Bool) :
    (sg a - sg b)^2 ≤ 4 * ((if a=w then (0:ℝ) else 1) + (if b=w then (0:ℝ) else 1)) := by
  cases a <;> cases b <;> cases w <;> norm_num [sg]

end Learn

/-! Independent trials with finite support. A one-sided tail bound
    for any score centred at its signed mean. -/
namespace Tail
open Finset
variable {T X : Type} [Fintype T] [Fintype X]

theorem score_exp (x t : ℝ) (hx : |x| ≤ 2) (ht : 0 ≤ t) (h : t ≤ 1/2) :
    Real.exp (t*x) ≤ 1+t*x+4*t^2 := by
  have h1 : |t*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left hx ht]
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
  rw [mul_pow] at h2
  have hx2 : x^2 ≤ 4 := by nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  linarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg t)]

theorem factor (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x) (wt : ∑ x, p x = 1)
    (zero : ∑ x, p x * f x = 0) (h : ∀ x, |f x| ≤ 2)
    {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1/2) :
    (∑ x, p x * Real.exp (t*f x)) ≤ Real.exp (4*t^2) := by
  calc
    _ ≤ ∑ x, (p x + t * (p x * f x) + 4*t^2*p x) := by
      refine sum_le_sum (fun x _ => ?_)
      refine (mul_le_mul_of_nonneg_left (score_exp (f x) t (h x) ht lt) (hp x)).trans ?_
      exact le_of_eq (by ring)
    _ = 4*t^2 + 1 := by rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,wt,zero]; ring
    _ ≤ _ := Real.add_one_le_exp _

theorem moment [DecidableEq T] (p f : T → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (wt : ∀ i, ∑ x, p i x = 1) (zero : ∀ i, ∑ x, p i x * f i x = 0)
    (h : ∀ i x, |f i x| ≤ 2) {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1/2) :
    (∑ w : T → X, (∏ i, p i (w i)) * Real.exp (t * ∑ i, f i (w i))) ≤
       Real.exp ((Fintype.card T:ℝ)*(4*t^2)) := by
  have bound := prod_le_prod₀ (s:=univ)
    (f:=fun i => ∑ x, p i x * Real.exp (t * f i x))
    (fun i _ => sum_nonneg (fun x _ => mul_nonneg (hp i x) (Real.exp_pos _).le))
    (fun i _ => factor (p i) (f i) (hp i) (wt i) (zero i) (h i) ht lt)
  rw [Fintype.prod_sum] at bound
  simp only [mul_sum,Real.exp_sum,← prod_mul_distrib]
  refine bound.trans (le_of_eq ?_)
  rw [←Real.exp_sum]
  simp

theorem tail [DecidableEq T] (p f : T → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (wt : ∀ i, ∑ x, p i x = 1) (zero : ∀ i, ∑ x, p i x * f i x = 0)
    (h : ∀ i x, |f i x| ≤ 2) {v : ℝ} (hv : 0 < v) (lt : v ≤ 1) :
    (∑ w : T → X, if (Fintype.card T:ℝ)*v ≤ ∑ i, f i (w i)
       then ∏ i, p i (w i) else 0) ≤ Real.exp (- (Fintype.card T:ℝ) * v^2 / 16) := by
  let t := v/8
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by unfold t; linarith
  have hmg := moment p f hp wt zero h ht ht'
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * ((Fintype.card T:ℝ)*v)))
  rw [sum_mul,←Real.exp_add]
  have hh : -(Fintype.card T:ℝ)*v^2/16 + t*((Fintype.card T:ℝ)*v) =
      (Fintype.card T:ℝ)*(4*t^2) := by unfold t; ring
  rw [hh]
  refine le_trans ?_ hmg
  refine sum_le_sum (fun w _ => ?_)
  have hpw := prod_nonneg (s:=univ) (fun i _ => hp i (w i))
  split
  · rename_i hw
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hw ht)) hpw
  · rw [zero_mul]
    exact mul_nonneg hpw (Real.exp_pos _).le

theorem union_budget {m T A e : ℝ} (hm : 0 < m) (he : 0 < e)
    (hc : 64 * Real.log (4*m/e) ≤ T * A^2) :
    4*m*Real.exp (-T*(A/2)^2/16) ≤ e := by
  rw [←le_div_iff₀' (by positivity : 0 < 4*m), ←Real.le_log_iff_exp_le (by positivity)]
  rw [show e/(4*m) = (4*m/e)⁻¹ by simp, Real.log_inv]
  linarith

end Tail
