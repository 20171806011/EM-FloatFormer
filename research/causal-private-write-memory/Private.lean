import Frontier
noncomputable section
namespace Marginal
variable {M : Type} [Fintype M]

structure Dist (M : Type) [Fintype M] where
  wt : M → ℝ
  nn : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

def avg (μ : Dist M) (f : M → ℝ) := ∑ i, μ.wt i * f i

theorem avg_mono (μ : Dist M) {f g : M → ℝ} (h : ∀ i, f i ≤ g i) :
    avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i)

theorem avg_const (μ : Dist M) (c : ℝ) : avg μ (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul,μ.total,one_mul]

theorem avg_add (μ : Dist M) (f g : M → ℝ) :
    avg μ (fun i => f i+g i) = avg μ f + avg μ g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (μ : Dist M) (f g : M → ℝ) :
    avg μ (fun i => f i-g i) = avg μ f - avg μ g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (μ : Dist M) (c : ℝ) (f : M → ℝ) :
    avg μ (fun i => c*f i) = c*avg μ f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avg_upper (μ : Dist M) {f : M → ℝ} {v : ℝ} (h : ∀ i, f i ≤ v) :
    avg μ f ≤ v :=
  (avg_mono μ (g:=fun _ => v) h).trans_eq (avg_const μ v)

theorem avg_lower (μ : Dist M) {f : M → ℝ} {v : ℝ} (h : ∀ i, v ≤ f i) :
    v ≤ avg μ f :=
  (avg_const μ v).symm.trans_le (avg_mono μ (f:=fun _ => v) h)

def atom (x : M) : Dist M := by
  classical
  exact ⟨fun i => if i=x then 1 else 0,by intro i; split <;> norm_num,by simp⟩

theorem at_atom (x : M) (f : M → ℝ) : avg (atom x) f = f x := by
  classical
  simp [avg,atom]

def mix (x y : M) (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) : Dist M where
  wt i := (1-a)*(atom x).wt i + a*(atom y).wt i
  nn i := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ((atom x).nn i))
    (mul_nonneg ha ((atom y).nn i))
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,(atom x).total,(atom y).total]
    ring

theorem at_mix (x y : M) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (f : M → ℝ) :
    avg (mix x y a ha hu) f = (1-a)*f x + a*f y := by
  calc
    _ = (1-a)*avg (atom x) f + a*avg (atom y) f := by
      simp only [avg, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [at_atom,at_atom]

def evolve (μ : Dist M) (k : M → Dist M) : Dist M where
  wt j := ∑ i, μ.wt i * (k i).wt j
  nn j := Finset.sum_nonneg fun i _ => mul_nonneg (μ.nn i) ((k i).nn j)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Dist.total,mul_one]

theorem at_evolve (μ : Dist M) (k : M → Dist M) (f : M → ℝ) :
    avg (evolve μ k) f = avg μ (fun i => avg (k i) f) := by
  simp only [avg,evolve,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

structure Private (M : Type) [Fintype M] where
  root : Dist M
  step : Input → M → Dist M
  stop : M → Plan

def runLaw (C : Private M) : Word → Dist M
  | [] => C.root
  | i::w => evolve (runLaw C w) (C.step i)

def world (p : ℕ) (w : Word) := phi p (age 0 w)

def admissibleRisk (p : ℕ) (δ : ℝ) (C : Private M) :=
  ∀ w, avg (runLaw C w) (fun j => actualLoss (C.stop j) (world p w)) ≤ 31/32+δ^2/32

def sameAnswers (C : Private M) := ∀ j, signedTable (C.stop j)

def bare (p : ℕ) (n : ℕ) := phi p (1+n)
def idleLaw (C : Private M) (n : ℕ) := runLaw C (wait n [])

def neutralRisk (p : ℕ) (δ : ℝ) (C : Private M) :=
  ∀ n, avg (idleLaw C n) (fun j => excess (C.stop j) (bare p n)) ≤ δ^2

theorem mean_raw (μ : Dist M) (f : M → Plan) (x : ℝ) :
    avg μ (fun j => excess (f j) x) =
    32*(avg μ (fun j => actualLoss (f j) x)-31/32) := by
  simp_rw [← raw_identity]
  rw [avg_mul,avg_sub,avg_const]

theorem neutral_only {p : ℕ} {δ : ℝ} {C : Private M} (h : admissibleRisk p δ C) :
    neutralRisk p δ C := by
  intro n
  have v := h (wait n [])
  unfold world at v
  rw [wait_age,age] at v
  rw [mean_raw]
  unfold idleLaw bare
  linarith

theorem markov_step (C : Private M) (n : ℕ) (f : M → ℝ) :
    avg (idleLaw C (n+1)) f =
    avg (idleLaw C n) (fun i => avg (C.step .idle i) f) := by
  have q : wait (n+1) [] = Input.idle::wait n [] := by simp [wait,List.replicate_succ]
  rw [idleLaw,q,runLaw,at_evolve]
  rfl

theorem positive_names (D : Dist M) : (1:ℝ) ≤ Fintype.card M := by
  have h : Nonempty M := by
    by_contra! bad
    exact one_ne_zero (D.total.symm.trans (by simp))
  exact_mod_cast (show 1 ≤ Fintype.card M from Fintype.card_pos)

end Marginal
#print axioms Marginal.avg_mono
#print axioms Marginal.avg_const
#print axioms Marginal.avg_add
#print axioms Marginal.avg_sub
#print axioms Marginal.avg_mul
#print axioms Marginal.avg_upper
#print axioms Marginal.avg_lower
#print axioms Marginal.at_atom
#print axioms Marginal.at_mix
#print axioms Marginal.at_evolve
#print axioms Marginal.mean_raw
#print axioms Marginal.neutral_only
#print axioms Marginal.markov_step
#print axioms Marginal.positive_names
