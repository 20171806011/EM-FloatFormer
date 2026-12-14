import Frontier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
A reduction from strict PFA emptiness. The external undecidability
result is not assumed or formalized here. We prove
the equivalence for arbitrary positive doubly stochastic inputs.
-/
noncomputable section
namespace Twin
variable {I : Type}

abbrev Site := Fin 7
abbrev Law := Site → ℝ

def validLaw (p : Law) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def uniform : Law := fun _ => 1/7

theorem valid_uniform : validLaw uniform := by
  constructor
  · intro i; norm_num [uniform]
  norm_num [uniform, Site]

variable {p : Law}

theorem law_bounds (hp : validLaw p) (j : Site) : 0 ≤ p j ∧ p j ≤ 1 :=
  ⟨hp.1 _, (Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)).trans_eq hp.2⟩

structure Chain (I : Type) where
  M : I → Site → Site → ℝ
  pos : ∀ a i j, 0 < M a i j
  rows : ∀ a i, ∑ j, M a i j = 1
  cols : ∀ a j, ∑ i, M a i j = 1

namespace Chain
variable (P : Chain I)

def move (a : I) (p : Law) : Law := fun j => ∑ i, p i * P.M a i j

theorem move_law (a : I) (hp : validLaw p) : validLaw (P.move a p) := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (P.pos a i j).le)
  unfold move
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, P.rows, mul_one, hp.2]

theorem move_uniform (a : I) : P.move a uniform = uniform := by
  funext j
  simp only [move, uniform, ← Finset.mul_sum,P.cols,mul_one]

def orbit (p : Law) : List I → Law
  | [] => p
  | a::w => P.move a ( orbit p w)

theorem orbit_law (hp : validLaw p) (w : List I) : validLaw (P.orbit p w) := by
  induction w with
  | nil => exact hp
  | cons a w ih => exact P.move_law a ih

/-- A marker forgets the hidden state. Ordinary moves halve deviations from uniform. -/
def step : Option I → Law → Law
  | none, _ => uniform
  | some a, p => fun j => (uniform j + P.move a p j) / 2

def run (p : Law) : Hist I → Law
  | [] => p
  | a::w => P.step a ( run p w)

theorem step_law (a : Option I) (hp : validLaw p) : validLaw (P.step a p) := by
  cases a with
  | none => exact valid_uniform
  | some a =>
    obtain ⟨h,g⟩ := P.move_law a hp
    constructor
    · intro j
      change 0 ≤ (uniform j + P.move a p j)/2
      exact div_nonneg (add_nonneg (valid_uniform.1 _) (h _)) (by norm_num)
    simp only [step, ←Finset.sum_div,Finset.sum_add_distrib,valid_uniform.2,g]
    norm_num

theorem run_law (hp : validLaw p) (w : Hist I) : validLaw (P.run p w) := by
  induction w with
  | nil => exact hp
  | cons a w ih => exact P.step_law a ih

def l1 (p q : Law) := ∑ i, |p i - q i|

theorem move_contraction (a : I) (p q : Law) : l1 (P.move a p) (P.move a q) ≤ l1 p q := by
  unfold l1 move
  calc
    _ ≤ ∑ j, ∑ i, |p i-q i| * P.M a i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [←Finset.sum_sub_distrib]
      simp only [←sub_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_pos (P.pos _ _ _)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [←Finset.mul_sum,P.rows,mul_one]

theorem step_contraction (a : Option I) (p q : Law) :
    l1 (P.step a p) (P.step a q) ≤ l1 p q / 2 := by
  cases a with
  | none =>
    have hn : 0 ≤ l1 p q := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    simp [l1,step] at *
    exact div_nonneg hn (by norm_num)
  | some a =>
    refine le_trans (b := l1 (P.move a p) (P.move a q) / 2) ?_
      (div_le_div_of_nonneg_right (P.move_contraction a p q) (by norm_num))
    unfold l1
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    simp only [step,←sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_rfl

theorem move_difference (a : I) (j : Site) (p q : Law) (c : ℝ)
    (h : ∀ i, p i - 1/7 = c * (q i - 1/7)) :
    P.move a p j - 1/7 = c * (P.move a q j - 1/7) := by
  have he (u : Law) : P.move a u j - 1/7 = ∑ i, (u i - 1/7) * P.M a i j := by
    simp only [move,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,P.cols,mul_one]
  rw [he,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,mul_assoc]

theorem discount (p : Law) (w : List I) (j : Site) :
    P.run p (w.map some) j - 1/7 =
    (1/2:ℝ)^w.length * (P.orbit p w j - 1/7) := by
  induction w generalizing j with
  | nil => simp [run,orbit]
  | cons a w ih =>
    simp only [List.map_cons, run, step, uniform, List.length_cons, pow_succ, orbit]
    linarith only [P.move_difference a j _ _ _ ih]

theorem classify (p : Law) (w : Hist I) :
    P.run p w = uniform ∨ ∃ v : List I, w = v.map some := by
  induction w with
  | nil => exact Or.inr ⟨[],rfl⟩
  | cons a w ih =>
    cases a with
    | none => exact Or.inl rfl
    | some a =>
      rcases ih with h|⟨v,rfl⟩
      · left
        funext j
        rw [run,h,step,P.move_uniform]
        ring
      exact Or.inr ⟨a::v,rfl⟩

def shift (p : Law) (w : Hist I) : ℝ :=
  1/8 + (P.run p w 0 - 1/7)/16 + (if usual w then 3/4 else 1/4) - 3/4

def dial (hp : validLaw p) : Dial I where
  val := P.shift p
  on := by
    intro w h
    simp only [shift,h,ite_true]
    obtain ⟨h₀,h₁⟩ := law_bounds (P.run_law hp w) 0
    constructor <;> linarith only [h₀,h₁]
  off := by
    intro w h
    cases w with
    | nil => contradiction
    | cons a w =>
      cases a with
      | none => norm_num [shift,usual,run,step,uniform]
      | some => contradiction

theorem ordinary (w : List I) : usual (w.map some) = true := by cases w <;> rfl

theorem signal_exact (p : Law) (w : List I) :
    P.shift p (w.map some) =
    1/8 + (1/2:ℝ)^w.length * (P.orbit p w 0 - 1/7)/16 := by
  rw [shift,ordinary,ite_eq_left rfl,P.discount]
  ring

def cutoff : ℝ := 3/1024

def emptyAbove (p : Law) := ∀ w : List I, P.orbit p w 0 ≤ 1/7

theorem hard_equivalence (hp : validLaw p) :
    Fits (P.dial hp) Unit Bool Pair cutoff ↔ P.emptyAbove p := by
  rw [capacity (by norm_num [cutoff])]
  constructor
  · rintro ⟨_,_,_,_,h⟩ w
    have h₀ := (h (w.map some) (ordinary w)).1 (Or.inl (by simp))
    change 3/128 * P.shift p (w.map some) ≤ 3/1024 at h₀
    rw [P.signal_exact] at h₀
    by_contra! hh
    have hs := mul_pos (by positivity : 0 < (1/2:ℝ)^w.length) (sub_pos.mpr hh)
    linarith only [h₀,hs]
  intro h
  refine ⟨by simp,by simp,by simp [Pair],by norm_num [cutoff],?_⟩
  intro w hw
  have ht : P.shift p w ≤ 1/8 := by
    rcases P.classify p w with hr|⟨v,rfl⟩
    · simp only [shift,hr,uniform,hw,ite_true]
      norm_num
    rw [P.signal_exact]
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ (1/2:ℝ)^v.length) (sub_nonpos.mpr (h v))
    linarith only [hn]
  change tariff _ _ (P.shift p w) (3/1024)
  constructor <;> intro <;> linarith only [ht]

/-- At the same positive tolerance, even with four simultaneous
    commands and four answer labels, requiring an old bit or not is
    equivalent to the complementary strict-cutpoint problem. -/
theorem old_bit_equivalence (hp : validLaw p) :
    Fits (P.dial hp) Unit Cmd Pair cutoff ↔ P.emptyAbove p := by
  rw [← P.hard_equivalence hp]
  constructor
  · intro h
    obtain ⟨_,_,_,_,ht⟩ := (capacity (by norm_num [cutoff])).mp h
    exact kit_safe (by norm_num [cutoff]) (fun w hw => (ht w hw).1 (Or.inl (by simp)))
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card Cmd by simp [Cmd])
  exact fits_extend (Function.Embedding.refl _) i (Function.Embedding.refl _)

theorem strict_margin (hp : validLaw p) :
    Fits (P.dial hp) Bool (Option Bool) Pair (5/7*cutoff) := by
  apply kit_half (by norm_num [cutoff])
  intro w hw
  unfold cutoff
  linarith only [((P.dial hp).on w hw).2]

theorem known_zero (hp : validLaw p) : Fits (P.dial hp) Bool Cmd Pair 0 :=
  kit_perfect le_rfl

theorem discount_error (hp : validLaw p) (w : List I) :
    |P.shift p (w.map some) - 1/8| ≤ (1/2:ℝ)^w.length * (6/7) / 16 := by
  rw [P.signal_exact,add_sub_cancel_left,abs_div,abs_mul,
      abs_of_pos (by positivity : 0 < (1/2:ℝ)^w.length),abs_of_pos (by norm_num : (0:ℝ)<16)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨h₀,h₁⟩ := law_bounds (P.orbit_law hp w) 0
  exact abs_le.mpr ⟨by linarith only [h₀], by linarith only [h₁]⟩

end Chain
end Twin
