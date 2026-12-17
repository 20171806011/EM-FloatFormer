import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace ProbeBacktracking

/-- True path is an infinite bit sequence; legal verification chains append false. -/
def common (theta : ℕ → Bool) : List Bool → ℕ
  | [] => 0
  | b :: w => if b = theta 0 then 1 + common (fun i => theta (i+1)) w else 0

def pathPrefix (theta : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => theta 0 :: pathPrefix (fun i => theta (i+1)) n

def progress (theta : ℕ → Bool) (w : List Bool) : ℤ :=
  2 * (common theta w : ℤ) - w.length

theorem common_le_length (theta : ℕ → Bool) (w : List Bool) : common theta w ≤ w.length := by
  induction w generalizing theta with
  | nil => simp [common]
  | cons b w ih =>
    have hh := ih (fun i => theta (i+1))
    simp only [common, List.length_cons]
    split_ifs <;> omega

/-- Appending an edge either extends the true prefix or leaves its common ancestor fixed. -/
theorem common_append (theta : ℕ → Bool) (w : List Bool) (b : Bool) :
    common theta (w ++ [b]) =
      if common theta w = w.length ∧ b = theta w.length then w.length+1 else common theta w := by
  induction w generalizing theta with
  | nil => simp [common]
  | cons a w ih =>
    by_cases ha : a = theta 0
    · simp only [List.cons_append, common, ha, if_true, List.length_cons]
      rw [ih]
      split_ifs <;> simp_all <;> omega
    · simp [common, ha]

theorem edge_progress (theta : ℕ → Bool) (w : List Bool) (b : Bool) :
    progress theta (w ++ [b]) = progress theta w +
      if common theta w = w.length ∧ b = theta w.length then 1 else -1 := by
  unfold progress
  rw [common_append]
  split_ifs with h
  · rcases h with ⟨h,_⟩
    simp [h]
    omega
  · simp
    omega

/-- Every edge changes the actual common-ancestor potential by exactly one. -/
theorem edge_unit (theta : ℕ → Bool) (w : List Bool) (b : Bool) :
    progress theta (w ++ [b]) = progress theta w+1 ∨
    progress theta (w ++ [b]) = progress theta w-1 := by
  rw [edge_progress]
  split_ifs <;> omega

/-- From ANY wrong subtree, taking the parent is the good direction. -/
theorem wrong_parent_gain (theta : ℕ → Bool) (w : List Bool) (b : Bool)
    (hoff : common theta (w++[b]) < (w++[b]).length) :
    progress theta w = progress theta (w++[b])+1 := by
  have hnot : ¬ (common theta w = w.length ∧ b = theta w.length) := by
    intro h
    rw [common_append, if_pos h] at hoff
    simp at hoff
  rw [edge_progress, if_neg hnot]
  omega

theorem common_prefix (theta : ℕ → Bool) (w : List Bool) (m : ℕ)
    (hm : m ≤ common theta w) : w.take m = pathPrefix theta m := by
  induction m generalizing theta w with
  | zero => simp [pathPrefix]
  | succ m ih =>
    cases w with
    | nil => simp [common] at hm
    | cons b w =>
      by_cases h : b = theta 0
      · simp only [common,h,if_true] at hm
        have hh : m ≤ common (fun i => theta (i+1)) w := by omega
        simp [List.take_succ_cons, pathPrefix, h, ih _ _ hh]
      · simp [common,h] at hm

/-- An already mismatching branch never regains a common prefix by moving down. -/
theorem common_append_off (theta : ℕ → Bool) (w v : List Bool)
    (hoff : common theta w < w.length) : common theta (w++v)=common theta w := by
  induction w generalizing theta with
  | nil => simp [common] at hoff
  | cons b w ih =>
    by_cases h : b=theta 0
    · have ht : common (fun i => theta (i+1)) w < w.length := by
        simp only [common,h,if_true,List.length_cons] at hoff
        omega
      simp [common,h,ih (fun i => theta (i+1)) ht]
    · simp [common,h]

/-- Every depth on a wrong leaf's virtual chain remains strictly below the certificate. -/
theorem wrong_chain_progress (theta : ℕ → Bool) (leaf : List Bool) (k : ℕ)
    (hoff : common theta leaf < leaf.length) :
    progress theta (leaf++List.replicate k false) ≤ (leaf.length:ℤ)-2-k := by
  unfold progress
  rw [common_append_off theta leaf _ hoff]
  simp only [List.length_append,List.length_replicate,Nat.cast_add]
  omega

/-- A correct leaf's chain extends the actual common prefix indefinitely. -/
theorem true_chain_common (theta : ℕ → Bool) (leaf : List Bool) (k : ℕ)
    (hon : common theta leaf=leaf.length)
    (htail : ∀ i : ℕ, leaf.length ≤ i → theta i = false) :
    common theta (leaf++List.replicate k false)=leaf.length+k := by
  induction k with
  | zero => simpa using hon
  | succ k ih =>
    rw [List.replicate_succ',←List.append_assoc,common_append]
    have hh : common theta (leaf++List.replicate k false)=(leaf++List.replicate k false).length := by simpa using ih
    have hb : false=theta (leaf++List.replicate k false).length := by
      symm
      apply htail
      simp
    rw [if_pos ⟨hh,hb⟩]
    simp
    omega

/-- A large potential certifies the correct full leaf, including chain states. -/
theorem progress_certifies_leaf (theta : ℕ → Bool) (w : List Bool) (m : ℕ)
    (hp : (m:ℤ) ≤ progress theta w) :
    m ≤ w.length ∧ w.take m = pathPrefix theta m := by
  have hl := common_le_length theta w
  have hc : m ≤ common theta w := by unfold progress at hp; omega
  exact ⟨hc.trans hl, common_prefix theta w m hc⟩

def sign (b : Bool) : ℝ := if b then 1 else -1

def signal (theta : ℕ → Bool) (node : List Bool) : ℝ :=
  if common theta node = node.length then sign (theta node.length) else 0

/-- Physical parent/sign validator has mean one exactly on the selected child path. -/
theorem signed_validator (theta : ℕ → Bool) (node : List Bool) (b : Bool) :
    sign b * signal theta node =
      if common theta node = node.length ∧ b = theta node.length then 1
      else if common theta node = node.length then -1 else 0 := by
  unfold signal sign
  by_cases h : common theta node = node.length
  · simp only [h,if_true,true_and]
    cases b <;> cases hh : theta node.length <;> norm_num
  · simp [h]

/-- Uniform conditional good-step probability, including the two one-sided tails at an off-path node. -/
theorem two_tail_budget {ev ed good : ℝ} (hv : ev ≤ 1/16) (hd : ed ≤ 1/16)
    (hg : 1-ev-ed ≤ good) : 7/8 ≤ good := by linarith

/-- Finite-history conditional law: no independence of good moves is assumed. -/
def avg (p : List Bool → ℝ) (h : List Bool) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => p h * avg p (true::h) n (fun w => f (true::w)) +
      (1-p h) * avg p (false::h) n (fun w => f (false::w))

theorem avg_mono (p : List Bool → ℝ) (hp : ∀h,0≤p h ∧ p h≤1)
    (h : List Bool) (n : ℕ) {f g : List Bool → ℝ} (hfg : ∀w,f w≤g w) :
    avg p h n f ≤ avg p h n g := by
  induction n generalizing h f g with
  | zero => exact hfg []
  | succ n ih =>
    simp only [avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ (fun w => hfg (true::w))) (hp h).1)
      (mul_le_mul_of_nonneg_left (ih _ (fun w => hfg (false::w))) (by linarith [(hp h).2]))

theorem avg_const (p : List Bool → ℝ) (h : List Bool) (n : ℕ) (c : ℝ) :
    avg p h n (fun _ => c) = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

theorem avg_scale (p : List Bool → ℝ) (h : List Bool) (n : ℕ)
    (c : ℝ) (f : List Bool → ℝ) :
    avg p h n (fun w => c*f w) = c*avg p h n f := by
  induction n generalizing h f with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

def score : List Bool → ℤ
  | [] => 0
  | b::w => (if b then 1 else -1) + score w

def tilt (w : List Bool) : ℝ := (2:ℝ)^(-score w)

theorem tilt_cons (b : Bool) (w : List Bool) :
    tilt (b::w) = (if b then (1/2:ℝ) else 2) * tilt w := by
  cases b
  · change (2:ℝ)^(-((-1:ℤ)+score w)) = 2*(2:ℝ)^(-score w)
    rw [neg_add,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    norm_num
  · change (2:ℝ)^(-((1:ℤ)+score w)) = (1/2)*(2:ℝ)^(-score w)
    rw [neg_add,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    norm_num

/-- Actual finite conditional expectation bound, not an iid binomial assumption. -/
theorem conditional_mgf (p : List Bool → ℝ) (hp : ∀h,7/8≤p h ∧ p h≤1)
    (h : List Bool) (n : ℕ) : avg p h n tilt ≤ (11/16:ℝ)^n := by
  induction n generalizing h with
  | zero => norm_num [avg,tilt,score]
  | succ n ih =>
    have hp0 : 0≤p h := by linarith [(hp h).1]
    have hq0 : 0≤1-p h := by linarith [(hp h).2]
    rw [avg]
    simp only [tilt_cons,ite_true]
    rw [avg_scale,avg_scale]
    calc
      _ ≤ p h*((1/2)*(11/16)^n)+(1-p h)*(2*(11/16)^n) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih _) (by norm_num)) hp0
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih _) (by norm_num)) hq0
      _ = (2-3*p h/2)*(11/16)^n := by ring
      _ ≤ (11/16)*(11/16)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [(hp h).1]
      _ = _ := by rw [pow_succ]; ring

/-- Pointwise exponential Markov domination for the true integer progress. -/
theorem failure_dominated (m : ℕ) (w : List Bool) :
    (if score w < (m:ℤ) then (1:ℝ) else 0) ≤ (2:ℝ)^m * tilt w := by
  split_ifs with h
  · have hpow : (2:ℝ)^score w ≤ (2:ℝ)^(m:ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (le_of_lt h)
    have he : (2:ℝ)^score w * (2:ℝ)^(-score w) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2:ℝ)≠0)]
      simp
    calc
      1 = (2:ℝ)^score w * (2:ℝ)^(-score w) := he.symm
      _ ≤ (2:ℝ)^(m:ℤ)*(2:ℝ)^(-score w) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by simp [tilt]
  · unfold tilt; positivity

/-- Uniform all-history fixed-time failure bound. -/
theorem fixed_time_error (p : List Bool → ℝ) (hp : ∀h,7/8≤p h ∧ p h≤1)
    (m T : ℕ) :
    avg p [] T (fun w => if score w < (m:ℤ) then 1 else 0) ≤
      (2:ℝ)^m*(11/16:ℝ)^T := by
  have hh : ∀h,0≤p h ∧ p h≤1 := by intro h; constructor <;> linarith [(hp h).1,(hp h).2]
  calc
    _ ≤ avg p [] T (fun w => (2:ℝ)^m*tilt w) := avg_mono p hh [] T (failure_dominated m)
    _ = (2:ℝ)^m*avg p [] T tilt := avg_scale p [] T _ tilt
    _ ≤ _ := mul_le_mul_of_nonneg_left (conditional_mgf p hp [] T) (by positivity)

/-- A completely explicit horizon: k accuracy bits need at most 4(m+k) rounds. -/
theorem dyadic_horizon (m k : ℕ) :
    (2:ℝ)^m*(11/16:ℝ)^(4*(m+k)) ≤ (1/2:ℝ)^k := by
  have hp : (11/16:ℝ)^4≤1/4 := by norm_num
  have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(11/16)^4) hp (m+k)
  rw [←pow_mul] at hh
  calc
    _ ≤ (2:ℝ)^m*(1/4:ℝ)^(m+k) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (1/2:ℝ)^m*(1/4:ℝ)^k := by rw [pow_add,←mul_assoc,←mul_pow];norm_num
    _ ≤ (1:ℝ)*(1/2:ℝ)^k := by
      apply mul_le_mul
      · exact pow_le_one₀ (by norm_num) (by norm_num)
      · exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      · positivity
      · norm_num
    _ = _ := one_mul _

/-- Root rejection may stay in place. It still dominates a minus-one bad step. -/
theorem accumulated_progress (phi : ℕ → ℤ) (good : ℕ → Bool)
    (h0 : phi 0=0)
    (hstep : ∀i,phi i+(if good i then 1 else -1)≤phi (i+1)) (T : ℕ) :
    (∑i∈Finset.range T,(if good i then (1:ℤ) else -1))≤phi T := by
  induction T with
  | zero => simpa using h0.ge
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hs := hstep T
    omega

end ProbeBacktracking
#print axioms ProbeBacktracking.common_le_length
#print axioms ProbeBacktracking.common_append
#print axioms ProbeBacktracking.edge_progress
#print axioms ProbeBacktracking.edge_unit
#print axioms ProbeBacktracking.wrong_parent_gain
#print axioms ProbeBacktracking.common_prefix
#print axioms ProbeBacktracking.progress_certifies_leaf
#print axioms ProbeBacktracking.signed_validator
#print axioms ProbeBacktracking.two_tail_budget
#print axioms ProbeBacktracking.avg_mono
#print axioms ProbeBacktracking.avg_const
#print axioms ProbeBacktracking.avg_scale
#print axioms ProbeBacktracking.tilt_cons
#print axioms ProbeBacktracking.conditional_mgf
#print axioms ProbeBacktracking.failure_dominated
#print axioms ProbeBacktracking.fixed_time_error

#print axioms ProbeBacktracking.common_append_off
#print axioms ProbeBacktracking.wrong_chain_progress
#print axioms ProbeBacktracking.true_chain_common
#print axioms ProbeBacktracking.dyadic_horizon

#print axioms ProbeBacktracking.accumulated_progress
