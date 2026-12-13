import Certificate
noncomputable section
namespace Revision

variable {A X M : Type} {n r : ℕ} {T : A → Square n} {p : X → Vec n} {E : X → M}

/-- The continuation is replayable; only information crossing the
    named cut is charged here. Questions are supplied last. -/
def Interfaces (g : X → List A → Ix n → ℝ) (r : ℕ) (E : X → M) :=
  ∃ d : M → List A → Ix n → ℝ, ∀ x v (i : Ix n), i.val ≤ r →
    brier (g x v i) (d (E x) v i) = brier (g x v i) (g x v i)

theorem common_interface (g : X → List A → Ix n → ℝ) :
    Interfaces g r E ↔
    ∀ x y, E x=E y → ∀ v (i : Ix n), i.val ≤ r → g x v i = g y v i := by
  classical
  constructor
  · rintro ⟨d,t⟩ x y z v i p
    have u := (exact_score _ _).mp (t x v i p)
    rw [z] at u
    exact u.symm.trans ((exact_score _ _).mp (t y v i p))
  intro h
  let pick (m : M) (v : List A) (i : Ix n) :=
    if b : ∃ x, E x=m then g (Classical.choose b) v i else 0
  refine ⟨pick,?_⟩
  intro x v i p
  rw [exact_score]
  unfold pick
  split
  next b => exact h _ _ (Classical.choose_spec b) v i p
  next b => exact False.elim (b ⟨x,rfl⟩)

def posterior (T : A → Square n) (p : X → Vec n) (x : X) (v : List A) (i : Ix n) :=
  1/2+(path T (p x) v i/path T (p x) v 0)/4

theorem posterior_agreement (T : A → Square n) (p : X → Vec n) (x y : X) (v : List A) :
    (∀ i : Ix n, i.val ≤ r → posterior T p x v i = posterior T p y v i)
    ↔ EqualAlong T r (p x) (p y) v := by
  unfold EqualAlong EqualReport posterior
  constructor <;> intro t i u <;> linarith [t i u]

def audit (T : A → Square n) (p : X → Vec n) (r : ℕ) (E : X → M) :=
  ∀ x y, E x=E y → ∀ v : List A, v.length ≤ depth n r →
    ∀ i : Ix n, i.val ≤ r → posterior T p x v i = posterior T p y v i

theorem finite_audit (h : ∀ x, Supported T (p x)) :
    Interfaces (posterior T p) r E ↔ audit T p r E := by
  rw [common_interface]
  refine ⟨fun q x y u v _ => q x y u v,?_⟩
  intro b x y u v
  apply (posterior_agreement _ _ _ _ _).mpr
  exact (all_words (h x) (h y)).mpr
    (fun a k => (posterior_agreement _ _ _ _ _).mp (b x y u a k)) v

theorem weighted_zero {X : Type} [Fintype X] (weight p : X → ℝ) (t : ℝ)
    (pos : ∀ x, 0 < weight x) :
    (∑ x, weight x*(brier (p x) t-brier (p x) (p x)))=0 ↔ ∀ x, t=p x := by
  simp only [charge]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))]
  simp only [Finset.mem_univ,true_implies,mul_eq_zero,(pos _).ne',false_or,sq_eq_zero_iff,sub_eq_zero]

end Revision

#print axioms Revision.common_interface
#print axioms Revision.posterior_agreement
#print axioms Revision.finite_audit
#print axioms Revision.weighted_zero
