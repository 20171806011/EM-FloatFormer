import Quantizer

/-! The horizon-786 quantifier counterexample for the stated machine.
Coin entries are indexed by rotation age (a reversal of arrival order).
This file does not optimize over controllers. -/
noncomputable section
open Finset
namespace RandomClock.Exposure

def scan : ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, x,y,d => decide (d ≤ 7860*x.natAbs) && scan n (3*x-4*y) (4*x+3*y) (5*d)

def orbit : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, a,b => (a,b)
  | n+1, a,b => orbit n (3*a-4*b) (4*a+3*b)

def earlier (num den : ℕ) : ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, x,y,d => decide (num*d < den*y.natAbs) &&
      earlier num den n (3*x-4*y) (4*x+3*y) (5*d)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem check_786 : scan 786 1 0 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem check_record_393 :
    earlier (orbit 393 1 0).2.natAbs (5^393) 392 3 4 5 = true := by decide +kernel

theorem scan_spec {n d : ℕ} {x y : ℤ}
    (all : scan n x y d = true) (i : ℕ) (hi : i < n) :
    5^i*d ≤ 7860*(orbit i x y).1.natAbs := by
  induction n generalizing d x y i with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at all
    cases i with
    | zero => simpa [orbit] using all.1
    | succ i =>
      have h := ih all.2 i (by omega)
      rw [orbit,pow_succ,mul_assoc]
      exact h

theorem earlier_spec {num den n d : ℕ} {x y : ℤ}
    (all : earlier num den n x y d = true) (i : ℕ) (hi : i < n) :
    num*(5^i*d) < den*(orbit i x y).2.natAbs := by
  induction n generalizing d x y i with
  | zero => omega
  | succ n ih =>
    simp only [earlier,Bool.and_eq_true,decide_eq_true_eq] at all
    cases i with
    | zero => simpa [orbit] using all.1
    | succ i =>
      have h := ih all.2 i (by omega)
      rw [orbit,pow_succ,mul_assoc (5^i)]
      exact h

theorem strict_record (i : ℕ) (lo : 0 < i) (hi : i < 393) :
    (orbit 393 1 0).2.natAbs * 5^i < 5^393 * (orbit i 1 0).2.natAbs := by
  cases i with
  | zero => omega
  | succ i =>
    have h := earlier_spec check_record_393 i (by omega)
    rw [orbit,pow_succ]
    exact h

def coefficient (i : ℕ) : ℝ := ((orbit i 1 0).1 : ℝ) / 5^i

theorem eligible (i : ℕ) (hi : i < 786) :
    1 ≤ |7860*coefficient i| := by
  have h : (5:ℝ)^i ≤ 7860 * |((orbit i 1 0).1:ℝ)| := by
    have t := scan_spec check_786 i hi
    rw [mul_one] at t
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast t
  rw [coefficient,← mul_div_assoc,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7860),
    abs_of_pos (by positivity : (0:ℝ)<5^i),le_div_iff₀ (by positivity),one_mul]
  exact h

def round (r : ℕ) (v : ℝ) : ℤ :=
  ⌊v⌋ + if (r : ℤ) < ⌊786*(v-⌊v⌋)⌋ then 1 else 0

theorem mesh_frac (r k : ℕ) (h : k < 786) (j : ℤ) :
    (round r ((j:ℝ)+(k:ℝ)/786) : ℝ) - ((j:ℝ)+(k:ℝ)/786) =
      (if r < k then 1 else 0) - (k:ℝ)/786 := by
  have hi : (k:ℝ) < 786 := by exact_mod_cast h
  have base : ⌊(j:ℝ)+(k:ℝ)/786⌋ = j := Int.floor_eq_iff.mpr
    ⟨by linarith [(Nat.cast_nonneg (α := ℝ) k)],by linarith⟩
  unfold round
  rw [base, show 786*((j:ℝ)+(k:ℝ)/786-j) = k by ring]
  rw [Int.floor_natCast]
  split <;> split <;> first | omega | (push_cast; ring)

theorem input_for (c : ℝ) (eligible : 1 ≤ |c|) (k : ℕ) (h : k < 786) :
    ∃ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ ∃ j : ℤ, c*u = (j:ℝ)+(k:ℝ)/786 := by
  have hi : (k:ℝ) < 786 := by exact_mod_cast h
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc] at eligible
    refine ⟨((k:ℝ)/786)/c, ⟨by positivity,?_⟩,0,?_⟩
    · exact (div_le_iff₀ (by linarith : 0<c)).mpr (by linarith)
    · rw [mul_div_cancel₀ _ (show c ≠ 0 by linarith)]
      simp
  · rw [abs_of_nonpos hc] at eligible
    refine ⟨((-1:ℝ)+(k:ℝ)/786)/c, ⟨?_,?_⟩,-1,?_⟩
    · exact div_nonneg_of_nonpos (by linarith) hc
    · exact (div_le_iff_of_neg (by linarith : c<0)).mpr (by linarith)
    · rw [mul_div_cancel₀ _ (show c ≠ 0 by linarith)]
      norm_num

theorem down_up {r : ℕ} (h : r < 786) (c : ℝ) (can : 1 ≤ |c|) :
    (∃ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧
      (round r (c*u):ℝ) - c*u = -(r:ℝ)/786) ∧
    (∃ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧
      (round r (c*u):ℝ) - c*u = (785-(r:ℝ))/786) := by
  constructor
  · obtain ⟨u,hu,j,eq⟩ := input_for c can r h
    refine ⟨u,hu,?_⟩
    rw [eq,mesh_frac r r h j, ite_eq_right (lt_irrefl r)]
    ring
  · by_cases t : r = 785
    · subst r
      exact ⟨0, ⟨le_rfl,zero_le_one⟩, by norm_num [round]⟩
    · have h' : r+1 < 786 := by omega
      obtain ⟨u,hu,j,eq⟩ := input_for c can (r+1) h'
      refine ⟨u,hu,?_⟩
      rw [eq,mesh_frac r (r+1) h' j, ite_eq_left (Nat.lt_succ_self r)]
      push_cast
      ring

abbrev Age := Fin 786
def v (u : Age → ℝ) (i : Age) := 7860 * coefficient i * u i
def targetUnits (u : Age → ℝ) : ℝ := ∑ i, v u i
def sumUnits (r : Age → Age) (u : Age → ℝ) : ℤ := ∑ i, round (r i) (v u i)

theorem seed_drift (r : Age → Age) :
    ∃ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
       785/2 ≤ |(sumUnits r u : ℝ) - targetUnits u| ∧
       |(sumUnits r u : ℝ) - targetUnits u| ≤ 785 := by
  have both := fun (i : Age) => down_up (r i).isLt _ (eligible i i.isLt)
  let lo := fun i => Classical.choose (both i).1
  let hi := fun i => Classical.choose (both i).2
  have a : ∀ i, lo i ∈ Set.Icc (0:ℝ) 1 ∧
      (round (r i) (v lo i):ℝ) - v lo i = -((r i).val:ℝ)/786 :=
    fun i => Classical.choose_spec (both i).1
  have b : ∀ i, hi i ∈ Set.Icc (0:ℝ) 1 ∧
      (round (r i) (v hi i):ℝ) - v hi i = (785-((r i).val:ℝ))/786 :=
    fun i => Classical.choose_spec (both i).2
  let err := fun u => (sumUnits r u : ℝ) - targetUnits u
  have expand : ∀ u, err u = ∑ i, ((round (r i) (v u i):ℝ) - v u i) := by
    intro u
    unfold err sumUnits targetUnits
    rw [Int.cast_sum,sum_sub_distrib]
  have neg : err lo ≤ 0 := by
    rw [expand]
    apply sum_nonpos
    intro i _
    rw [(a i).2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have pos : 0 ≤ err hi := by
    rw [expand]
    apply sum_nonneg
    intro i _
    rw [(b i).2]
    have h : ((r i).val:ℝ) ≤ 785 := by exact_mod_cast Nat.le_of_lt_succ (r i).isLt
    exact div_nonneg (by linarith) (by norm_num)
  have total : err hi - err lo = 785 := by
    rw [expand,expand,← sum_sub_distrib]
    calc
      _ = ∑ _ : Age, (785:ℝ)/786 := by
        apply sum_congr rfl
        intro i _
        rw [(a i).2,(b i).2]
        ring
      _ = _ := by norm_num [Age]
  by_cases big : 785/2 ≤ err hi
  · refine ⟨hi,fun i => (b i).1,?_⟩
    change 785/2 ≤ |err hi| ∧ |err hi| ≤ 785
    rw [abs_of_nonneg pos]
    constructor <;> linarith
  · refine ⟨lo,fun i => (a i).1,?_⟩
    change 785/2 ≤ |err lo| ∧ |err lo| ≤ 785
    rw [abs_of_nonpos neg]
    constructor <;> linarith

def mesh : ℝ := 1/(10*786^2)
def actual (u : Age → ℝ) : ℝ := mesh * targetUnits u
def answer (r : Age → Age) (u : Age → ℝ) : ℝ :=
  Quantizer.lift mesh 441282 (sumUnits r u % 441282) (actual u)

theorem exact_period :
    (441282 - 1:ℕ)^2 ≤ 400*786*(786+1)^2 ∧
    400*786*(786+1)^2 < (441282:ℕ)^2 := by decide +kernel

/-- For every possible first-axis seed vector there is a legal word
that fails at the zero-noise receipt, using the actual modulo rule. -/
theorem exposed_seed (r : Age → Age) :
    ∃ u : Age → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      1 < 786^3 * (answer r u - actual u)^2 := by
  obtain ⟨u,good,lo,hi⟩ := seed_drift r
  have hm : 0 < mesh := by norm_num [mesh]
  have h : |mesh*(sumUnits r u:ℝ)-actual u| =
      mesh * |(sumUnits r u:ℝ)-targetUnits u| := by
    rw [actual,← mul_sub,abs_mul,abs_of_pos hm]
  have bound : |mesh*(sumUnits r u:ℝ)-actual u| ≤ mesh*785 := by
    rw [h]
    exact mul_le_mul_of_nonneg_left hi hm.le
  have eq : answer r u = mesh*(sumUnits r u:ℝ) := by
    have t := Quantizer.decode (h := mesh) (σ := 0) (ε := mesh*785)
      (z := actual u) (ξ := 0) 441282 (sumUnits r u)
      (by norm_num [mesh]) (by norm_num [mesh]) (by norm_num) bound
    rw [add_zero] at t
    exact t
  refine ⟨u,good,?_⟩
  rw [eq,← sq_abs,h]
  have t := pow_le_pow_left₀ (show (0:ℝ) ≤ mesh*(785/2) by positivity)
    (mul_le_mul_of_nonneg_left lo hm.le) 2
  calc
    (1:ℝ) < 786^3*(mesh*(785/2))^2 := by norm_num [mesh]
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by norm_num)

end RandomClock.Exposure

#print axioms RandomClock.Exposure.check_786
#print axioms RandomClock.Exposure.check_record_393
#print axioms RandomClock.Exposure.scan_spec
#print axioms RandomClock.Exposure.earlier_spec
#print axioms RandomClock.Exposure.strict_record
#print axioms RandomClock.Exposure.eligible
#print axioms RandomClock.Exposure.mesh_frac
#print axioms RandomClock.Exposure.input_for
#print axioms RandomClock.Exposure.down_up
#print axioms RandomClock.Exposure.seed_drift
#print axioms RandomClock.Exposure.exact_period
#print axioms RandomClock.Exposure.exposed_seed
