import KernelBridge
import FixedScore

open Finset
noncomputable section
namespace Active
open scoped Classical

section Integrated
variable {I S A O Q Y D : Type} [Fintype S] [Fintype O] [Fintype Q] [Fintype Y]
  (P : Plant I S A O Q Y) (loss : Q → Y → D → ℝ)
  (n : ℕ) (x : I → S → ℝ)

/-- r maps a receipt tape to its selected action word. A pure plan induces
    r by routing its sensing tree. A constant r is an open-loop experiment. -/
def scored (i : I) (r : Word O n → Word A n) (d : Word O n × Q → D) : ℝ :=
  let _o := wordFin O n
  ∑ u : Word O n × Q, ∑ y, joint P n x i (r u.1) u.1 u.2 y * loss u.2 y (d u)

def targetAt (i : I) (r : Word O n → Word A n) (q : Q) (y : Y) : ℝ :=
  let _o := wordFin O n
  ∑ u, joint P n x i (r u) u q y

theorem scored_plan (i : I) (f : Plan A O Q D n) :
    risk (compile P loss) n x f i =
      scored P loss n x i (route n (skeleton n f))
        (fun u => answer n f u.1 u.2) := by
  let _o := wordFin O n
  rw [risk_trace]
  simp only [scored,Fintype.sum_prod_type,traces,price]

theorem scored_default (i : I) (r : Word O n → Word A n) (d₀ : Q → D) :
    scored P loss n x i r (fun u => d₀ u.2) =
      ∑ q, ∑ y, targetAt P n x i r q y * loss q y (d₀ q) := by
  let _o := wordFin O n
  simp only [scored,targetAt,Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun q _ => sum_comm)

theorem controlled_default (i j : I)
    (fixed : ∀ (w : Word A n) d, scored P loss n x i (fun _ => w) d =
      scored P loss n x j (fun _ => w) d)
    (r : Word O n → Word A n) (d d₀ : Word O n × Q → D) :
    scored P loss n x i r d - scored P loss n x j r d =
      scored P loss n x i r d₀ - scored P loss n x j r d₀ := by
  let _o := wordFin O n
  let g (k : I) (w : Word A n) (u : Word O n × Q) (a : D) :=
    ∑ y, joint P n x k w u.1 u.2 y * loss u.2 y a
  let G (w : Word A n) (u : Word O n × Q) (a : D) := g i w u a - g j w u a
  have hg (w : Word A n) (z : Word O n × Q → D) : (∑ u, G w u (z u)) = 0 := by
    unfold G
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (fixed w z)
  have h := default_identity G (fun u => r u.1) d d₀ hg
  simp only [G,sum_sub_distrib] at h
  exact h

theorem fixed_feedback_iff (i j : I) (d₀ : Q → D)
    (fixed : ∀ (w : Word A n) d, scored P loss n x i (fun _ => w) d =
      scored P loss n x j (fun _ => w) d) :
    (∀ (t : Tree A O n) d, scored P loss n x i (route n t) d =
      scored P loss n x j (route n t) d) ↔
    (∀ t : Tree A O n, scored P loss n x i (route n t) (fun u => d₀ u.2) =
      scored P loss n x j (route n t) (fun u => d₀ u.2)) := by
  constructor
  · exact fun h t => h t _
  · intro h t d
    apply sub_eq_zero.mp
    rw [controlled_default P loss n x i j fixed (route n t) d (fun u => d₀ u.2)]
    exact sub_eq_zero.mpr (h t)

theorem immutable_equal (i j : I) (w₀ : Word A n)
    (fixed : ∀ (w : Word A n) d, scored P loss n x i (fun _ => w) d =
      scored P loss n x j (fun _ => w) d)
    (r : Word O n → Word A n) (d : Word O n × Q → D) (d₀ : Q → D)
    (hi : ∀ q y, targetAt P n x i r q y = targetAt P n x i (fun _ => w₀) q y)
    (hj : ∀ q y, targetAt P n x j r q y = targetAt P n x j (fun _ => w₀) q y) :
    scored P loss n x i r d = scored P loss n x j r d := by
  apply sub_eq_zero.mp
  rw [controlled_default P loss n x i j fixed r d (fun u => d₀ u.2)]
  have h := fixed w₀ (fun u => d₀ u.2)
  simp only [scored_default] at h
  rw [scored_default,scored_default]
  simp_rw [hi,hj]
  exact sub_eq_zero.mpr h

variable [Fintype I] [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]

/-- No assumed risk levels. Use one Bellman query per index plus the sum. -/
theorem bellman_common_iff :
    (∃ f : Plan A O Q D n, ∀ i g,
      risk (compile P loss) n x f i ≤ risk (compile P loss) n x g i) ↔
    value (compile P loss) (fun _ => 1) n x =
      ∑ i, value (compile P loss) (Pi.single i 1) n x := by
  let M := compile P loss
  let v (i : I) := value M (Pi.single i 1) n x
  have lb (f : Plan A O Q D n) (i : I) : v i ≤ risk M n x f i := by
    simpa [Pi.single_apply] using (value_spec M (Pi.single i 1) n x).1 f
  have ht : ∀ i, ∃ f : Plan A O Q D n, v i = risk M n x f i := by
    intro i
    obtain ⟨f,hf⟩ := (value_spec M (Pi.single i 1) n x).2
    exact ⟨f,by simpa [Pi.single_apply] using hf⟩
  rw [← shared_exact_iff M n x v lb]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,fun i => le_antisymm ?_ (lb f i)⟩
    obtain ⟨g,hg⟩ := ht i
    exact le_trans (h i g) hg.ge
  · rintro ⟨f,h⟩
    exact ⟨f,fun i g => le_trans (h i).le (lb g i)⟩

theorem equal_shared (i₀ : I)
    (equal : ∀ (f : Plan A O Q D n) i, risk (compile P loss) n x f i =
                                         risk (compile P loss) n x f i₀) :
    ∃ f : Plan A O Q D n, ∀ i g,
      risk (compile P loss) n x f i ≤ risk (compile P loss) n x g i := by
  obtain ⟨low,f,hf⟩ := value_spec (compile P loss) (Pi.single i₀ 1) n x
  refine ⟨f,fun i g => ?_⟩
  rw [equal f i,equal g i]
  have h := low g
  rw [hf] at h
  simpa [Pi.single_apply] using h

/-- End-to-end joint prediction implication on the physical plant. -/
theorem joint_shared_optimum (i₀ : I)
    (same : ∀ i w u q y, joint P n x i w u q y = joint P n x i₀ w u q y) :
    ∃ f : Plan A O Q D n, ∀ i g,
      risk (compile P loss) n x f i ≤ risk (compile P loss) n x g i := by
  apply equal_shared P loss n x i₀
  intro f i
  rw [scored_plan,scored_plan]
  simp only [scored,same i]

/-- All fixed decoder risks suffice with an invariant query-truth law.
    No agreement of receipt marginals across indices is assumed here. -/
theorem immutable_shared_optimum (i₀ : I) (w₀ : Word A n) (d₀ : Q → D)
    (fixed : ∀ i (w : Word A n) d, scored P loss n x i (fun _ => w) d =
      scored P loss n x i₀ (fun _ => w) d)
    (constant : ∀ i (t : Tree A O n) q y,
      targetAt P n x i (route n t) q y = targetAt P n x i (fun _ => w₀) q y) :
    ∃ f : Plan A O Q D n, ∀ i g,
      risk (compile P loss) n x f i ≤ risk (compile P loss) n x g i := by
  apply equal_shared P loss n x i₀
  intro f i
  rw [scored_plan,scored_plan]
  exact immutable_equal P loss n x i i₀ w₀ (fixed i) _ _ d₀ (constant i _) (constant i₀ _)

end Integrated
end Active

#print axioms Active.scored_plan
#print axioms Active.scored_default
#print axioms Active.controlled_default
#print axioms Active.fixed_feedback_iff
#print axioms Active.immutable_equal
#print axioms Active.bellman_common_iff
#print axioms Active.equal_shared
#print axioms Active.joint_shared_optimum
#print axioms Active.immutable_shared_optimum
