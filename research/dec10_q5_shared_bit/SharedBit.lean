import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Q5: compressed terminal binary codebooks for answering one of two
late questions. Lean checks codeword reduction, the exact finite-panel
posterior utility identity, symmetry and strict reliability-routing gap,
and the independent-balanced truth cardinality cap on both-correct rows.
-/

noncomputable section
open scoped BigOperators
namespace Q5

def sgn (x : Bool) : ℝ := if x then 1 else -1
def val (g : Bool × Bool) (x y : ℝ) : ℝ := sgn g.1*x+sgn g.2*y

def direction (g h : Bool × Bool) : Nat :=
  if g.1=h.1 then
    if g.2=h.2 then 0 else 2
  else if g.2=h.2 then 1
  else if g.1=g.2 then 3 else 4

def mag (d : Nat) (x y : ℝ) : ℝ :=
  if d=0 then 0
  else if d=1 then |x|
  else if d=2 then |y|
  else if d=3 then |x+y| else |x-y|

theorem gap_form (g h : Bool × Bool) (x y : ℝ) :
    |val g x y-val h x y|=2*mag (direction g h) x y := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [direction,sgn,val,mag] <;>
    first
    | rw [show -x-x = -(2*x) by ring,abs_neg,abs_mul]
      norm_num
    | rw [show -y-y = -(2*y) by ring,abs_neg,abs_mul]
      norm_num
    | rw [show x+x = 2*x by ring,abs_mul]
      norm_num
    | rw [show y+y = 2*y by ring,abs_mul]
      norm_num
    | rw [show -x + -y - (x+y) = -(2*(x+y)) by ring,abs_neg,abs_mul]
      norm_num
    | rw [show -x + y - (x + -y) = -(2*(x-y)) by ring,abs_neg,abs_mul]
      norm_num
    | rw [show x + -y - (-x + y) = 2*(x-y) by ring,abs_mul]
      norm_num
    | rw [show x+y-(-x + -y) = 2*(x+y) by ring,abs_mul]
      norm_num

theorem max_abs (u v : ℝ) : max u v=(u+v+|u-v|)/2 := by
  by_cases h : u≤v
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hp := le_of_not_ge h
    rw [max_eq_left hp,abs_of_nonneg (sub_nonneg.mpr hp)]
    ring

theorem two_question_reward (p q : ℝ) (g : Bool × Bool) :
    ((1+sgn g.1*p)/2 + (1+sgn g.2*q)/2)/2 = 1/2 + val g p q/4 := by
  unfold val
  ring

def mix {ι : Type*} (r : Finset ι) (w f : ι→ℝ) : ℝ := ∑ i ∈ r, w i*f i

theorem mix_add {ι : Type*} (r : Finset ι) (w f g : ι→ℝ) :
    mix r w (fun i => f i+g i)=mix r w f+mix r w g := by
  simp [mix,mul_add,Finset.sum_add_distrib]

theorem mix_scale {ι : Type*} (r : Finset ι) (w f : ι→ℝ) (c : ℝ) :
    mix r w (fun i => c*f i)=c*mix r w f := by
  unfold mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem centered_guess {ι : Type*} (r : Finset ι) (w x y : ι→ℝ) (g : Bool×Bool)
    (hx : mix r w x=0) (hy : mix r w y=0) :
    mix r w (fun i => val g (x i) (y i))=0 := by
  simp [val,mix_add,mix_scale,hx,hy]

theorem exact_pair_support_score {ι : Type*} (r : Finset ι) (w x y : ι→ℝ)
    (g h : Bool×Bool) (hx : mix r w x=0) (hy : mix r w y=0) :
    mix r w (fun i => max (val g (x i) (y i)) (val h (x i) (y i))) =
    mix r w (fun i => mag (direction g h) (x i) (y i)) := by
  have h1 (i : ι) :
      max (val g (x i) (y i)) (val h (x i) (y i)) =
        (1/2)*(val g (x i) (y i)+val h (x i) (y i))+
           mag (direction g h) (x i) (y i) := by
    rw [max_abs,gap_form]
    ring
  simp only [h1,mix_add,mix_scale,centered_guess r w x y g hx hy,
    centered_guess r w x y h hx hy,add_zero,mul_zero,zero_add]

theorem diagonal_cell_average (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (|a+b|+|a-b|+|-a+b|+|-a-b|)/4=max a b := by
  rw [show -a + b = -(a-b) by ring,show -a-b=-(a+b) by ring,abs_neg,abs_neg]
  rw [max_abs,abs_of_nonneg (add_nonneg ha hb)]
  ring

theorem opposite_diagonal_cell_average (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (|a-b|+|a-(-b)|+|-a-b|+|-a-(-b)|)/4=max a b := by
  rw [show a-(-b)=a+b by ring,show -a-(-b)=-a+b by ring]
  calc
    _ = (|a+b|+|a-b|+|-a+b|+|-a-b|)/4 := by ring
    _ = _ := diagonal_cell_average a b ha hb

theorem diag_opt_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (g h : Bool×Bool) :
    (mag (direction g h) a b + mag (direction g h) a (-b) +
      mag (direction g h) (-a) b + mag (direction g h) (-a) (-b))/4 ≤ max a b := by
  let D := direction g h
  change (mag D a b+mag D a (-b)+mag D (-a) b+mag D (-a) (-b))/4 ≤ max a b
  by_cases hz : D=0
  · simpa [mag,hz] using ha.trans (le_max_left a b)
  by_cases ho : D=1
  · have hh : (mag D a b+mag D a (-b)+mag D (-a) b+mag D (-a) (-b))/4=a := by
      rw [ho]
      simp [mag,abs_of_nonneg ha]
      ring
    rw [hh]
    exact le_max_left a b
  by_cases ht : D=2
  · have hh : (mag D a b+mag D a (-b)+mag D (-a) b+mag D (-a) (-b))/4=b := by
      rw [ht]
      simp [mag,abs_of_nonneg hb]
      ring
    rw [hh]
    exact le_max_right a b
  by_cases hr : D=3
  · have hh : (mag D a b+mag D a (-b)+mag D (-a) b+mag D (-a) (-b))/4=max a b := by
      rw [hr]
      norm_num [mag]
      rw [show a+ -b=a-b by ring]
      exact diagonal_cell_average a b ha hb
    exact hh.le
  · simp only [mag,hz,ho,ht,hr,ite_false]
    exact le_of_eq (opposite_diagonal_cell_average a b ha hb)

def bestPair (g h : Bool×Bool) (x y : ℝ) : ℝ :=
  max (val g x y) (val h x y)

def symBest (g h : Bool×Bool) (x y : ℝ) : ℝ :=
  (bestPair g h x y+bestPair g h x (-y)+
    bestPair g h (-x) y+bestPair g h (-x) (-y))/4

theorem bestPair_formula (g h : Bool×Bool) (x y : ℝ) :
    bestPair g h x y=(val g x y+val h x y+2*mag (direction g h) x y)/2 := by
  unfold bestPair
  rw [max_abs,gap_form]

theorem symBest_as_magnitude (a b : ℝ) (g h : Bool×Bool) :
    symBest g h a b =
      (mag (direction g h) a b + mag (direction g h) a (-b) +
        mag (direction g h) (-a) b + mag (direction g h) (-a) (-b))/4 := by
  unfold symBest
  simp only [bestPair_formula,val]
  ring

theorem finite_symmetric_optimum {ι : Type*} (rows : Finset ι) (w A B : ι→ℝ)
    (g h : Bool×Bool)
    (hw : ∀ i ∈ rows, 0≤w i) (ha : ∀ i ∈ rows, 0≤A i) (hb : ∀ i ∈ rows, 0≤B i) :
    mix rows w (fun i => symBest g h (A i) (B i)) ≤
      mix rows w (fun i => max (A i) (B i)) := by
  unfold mix
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  change symBest g h (A i) (B i) ≤ max (A i) (B i)
  rw [symBest_as_magnitude]
  exact diag_opt_bound _ _ (ha i hi) (hb i hi) g h

theorem diagonal_attains (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    symBest (true,true) (false,false) a b = max a b := by
  rw [symBest_as_magnitude]
  norm_num [direction,mag]
  rw [show a+ -b=a-b by ring]
  exact diagonal_cell_average a b ha hb

theorem max_positive_part (a b : ℝ) :
    max a b=a+max 0 (b-a) ∧ max a b=b+max 0 (a-b) := by
  by_cases h : a≤b
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    constructor <;> ring
  · have h' := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (sub_nonpos.mpr h'),max_eq_right (sub_nonneg.mpr h')]
    constructor <;> ring

theorem dominance_gap {ι : Type*} (r : Finset ι) (w a b : ι→ℝ) :
    mix r w (fun i => max (a i) (b i)) - max (mix r w a) (mix r w b) =
      min (mix r w (fun i => max 0 (a i-b i)))
          (mix r w (fun i => max 0 (b i-a i))) := by
  have hA := mix_add r w a (fun i => max 0 (b i-a i))
  have hB := mix_add r w b (fun i => max 0 (a i-b i))
  rw [show (fun i => a i+max 0 (b i-a i))=(fun i => max (a i) (b i)) by
        funext i; exact (max_positive_part (a i) (b i)).1.symm] at hA
  rw [show (fun i => b i+max 0 (a i-b i))=(fun i => max (a i) (b i)) by
        funext i; exact (max_positive_part (a i) (b i)).2.symm] at hB
  by_cases h : mix r w a ≤ mix r w b
  · rw [max_eq_right h,min_eq_left (by linarith)]
    linarith
  · have h' := le_of_not_ge h
    rw [max_eq_left h',min_eq_right (by linarith)]
    linarith

theorem both_correct_support_cap (g h : Bool×Bool) (codes : Bool×Bool → Bool)
    (accepted : Finset (Bool×Bool))
    (hr : ∀ y ∈ accepted, (if codes y then g else h)=y) :
    accepted.card≤2 := by
  have hm : accepted ⊆ {g,h} := by
    intro y hy
    have he := hr y hy
    by_cases ht : codes y
    · simp [ht] at he
      simp [he]
    · simp [ht] at he
      simp [he]
  exact (Finset.card_le_card hm).trans (by
    calc
      ({g,h} : Finset (Bool×Bool)).card ≤ ({h} : Finset (Bool×Bool)).card+1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp)

def two_correct (guess truth : Bool×Bool) : Nat :=
  (if guess.1=truth.1 then 1 else 0) + (if guess.2=truth.2 then 1 else 0)

theorem avg_correct_per_record_cap (g t : Bool×Bool) :
    two_correct g t ≤ 1 + (if g=t then 1 else 0) := by
  rcases g with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem example_switch (a b : ℝ) (h : a = 3/4) (h' : b=1/4) :
    1/2+(a+b)/8 = 5/8 ∧ 1/2+a/4 = 11/16 ∧
      ((1+a)/2)*((1+b)/2) = 35/64 := by
  rw [h,h']
  norm_num

#print axioms gap_form
#print axioms max_abs
#print axioms two_question_reward
#print axioms mix_add
#print axioms mix_scale
#print axioms centered_guess
#print axioms exact_pair_support_score
#print axioms diagonal_cell_average
#print axioms opposite_diagonal_cell_average
#print axioms diag_opt_bound
#print axioms bestPair_formula
#print axioms symBest_as_magnitude
#print axioms finite_symmetric_optimum
#print axioms diagonal_attains
#print axioms max_positive_part
#print axioms dominance_gap
#print axioms both_correct_support_cap
#print axioms avg_correct_per_record_cap
#print axioms example_switch
end Q5
