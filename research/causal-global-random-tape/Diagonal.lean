import Extremes
import Mathlib.Analysis.MeanInequalities

/-! The independent digits lower bound, the incompatibility of different
    one-digit profiles, and a product bound for the iid table law. -/
noncomputable section
namespace TapeCube.Diagonal
open Finset
variable {D I J M G : Type} [Fintype D] [Fintype I] [Fintype G]

theorem fan [DecidableEq I] (write : (I → G) → M) (post : Finset M)
    (live : ∀ x, write x ∈ post)
    (can : ∀ x y, write x = write y → ∀ i, x i = y i) :
    Fintype.card G ^ Fintype.card I ≤ post.card := by
  let f := fun x => (⟨write x,live x⟩ : ↥post)
  have one : Function.Injective f := by
    intro x y e
    exact funext (can _ _ (congrArg Subtype.val e))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f one

def profile (t : (I → G) → M) (i : I) :=
  ∀ x y, t x = t y ↔ x i = y i

omit [Fintype I] [Fintype G] in
theorem conflict [Nontrivial G] {t : (I → G) → M} {i j : I}
    (x : profile t i) (y : profile t j) : i = j := by
  classical
  obtain ⟨a,b,ne⟩ := exists_pair_ne G
  by_contra diff
  let first : I → G := fun _ => a
  let last : I → G := fun u => if u = i then b else a
  have g := (x first last).mp ((y first last).mpr (by simp [first,last,Ne.symm diff]))
  exact ne (by simpa [first,last] using g)

theorem arithmetic {T : ℕ} (ht : 0 < T) (z : ℕ → ℝ)
    (hz : ∀ i, 0 ≤ z i) (total : ∑ i ∈ Finset.range T,z i ≤ 1) :
    ∏ i ∈ Finset.range T,z i ≤ (1/T:ℝ)^T := by
  have p : (0:ℝ) < T := by exact_mod_cast ht
  have a := Real.geom_mean_le_arith_mean (Finset.range T) (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using p) (fun i _ => hz i)
  simp only [Real.rpow_one, sum_const,card_range,nsmul_eq_mul,mul_one,one_mul] at a
  have h := a.trans (div_le_div_of_nonneg_right total p.le)
  have nz : 0 ≤ ∏ i ∈ Finset.range T,z i := prod_nonneg fun i _ => hz i
  have b := pow_le_pow_left₀ (Real.rpow_nonneg nz _) h T
  rwa [Real.rpow_inv_natCast_pow nz ht.ne'] at b

def role (μ : Law D) (R : ℕ → D → Prop) (t : ℕ) :=
  ∑ d, μ.p d*bit (R t d)

def covers (R : ℕ → D → Prop) (t : ℕ) : List D → Prop
  | [] => True
  | d::ds => R t d ∧ covers R (t+1) ds

theorem law_factor (μ : Law D) (R : ℕ → D → Prop) (n t : ℕ) :
    mass μ n (covers R t) = ∏ i ∈ Finset.range n,role μ R (t+i) := by
  induction n generalizing t with
  | zero => simp [mass,bit,covers]
  | succ n ih =>
    rw [mass,prod_range_succ']
    simp only [Nat.add_zero,← Nat.add_assoc,Nat.add_right_comm t _ 1]
    rw [← ih,role,mul_comm, sum_mul]
    apply sum_congr rfl
    intro d _
    by_cases h : R t d
    · simp [covers,h,bit]
    · have b : mass μ n (fun ds => covers R t (d::ds)) ≤ 0 := by
        by_contra! pos
        obtain ⟨ds,_,win⟩ := success_of_positive pos
        exact h win.1
      have eq := le_antisymm b (range μ _ _).1
      rw [eq,bit_no h,mul_zero,zero_mul]

theorem iid_ceiling (μ : Law D) (R : ℕ → D → Prop) {T : ℕ} (ht : 0 < T)
    (single : ∀ d i j, i < T → j < T → R i d → R j d → i=j)
    (ok : List D → Prop)
    (req : ∀ ds, ds.length = T → ok ds → covers R 0 ds) :
    mass μ T ok ≤ (1/T:ℝ)^T := by
  apply (monotone req).trans
  rw [law_factor]
  simp only [Nat.zero_add]
  apply arithmetic ht
  · exact fun i => sum_nonneg fun d _ => mul_nonneg (μ.ok _) (by unfold bit; split <;> norm_num)
  unfold role
  rw [sum_comm,← μ.norm]
  apply sum_le_sum
  intro d _
  by_cases h : ∃ i, i<T ∧ R i d
  · obtain ⟨i,hi,g⟩ := h
    rw [sum_eq_single i]
    · rw [bit_yes g,mul_one]
    · intro j jT ne
      rw [bit_no (fun h' => ne (single d j i (mem_range.mp jT) hi h' g)),mul_zero]
    · exact fun no => (no (mem_range.mpr hi)).elim
  · push Not at h
    rw [sum_eq_zero (fun i hi => by rw [bit_no (h i (mem_range.mp hi)),mul_zero])]
    exact μ.ok _

#print axioms fan
#print axioms conflict
#print axioms arithmetic
#print axioms law_factor
#print axioms iid_ceiling
end TapeCube.Diagonal
