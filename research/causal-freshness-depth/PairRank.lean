import Layer
noncomputable section
namespace Revision
open Module

abbrev Ix (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := Ix n → ℝ
abbrev Square (n : ℕ) := Ix n → Ix n → ℝ
abbrev Slot (n r : ℕ) := {p : Ix n × Ix n // r < p.1.val ∧ p.2 < p.1}
def depth (n r : ℕ) := Fintype.card (Slot n r)

variable {n r k : ℕ} {A : Type}

def pair (x y : Vec n) : Square n := fun i j => x i*y j - y i*x j

def mul (T : Square n) (x : Vec n) : Vec n := fun i => ∑ j, T i j*x j

def lift (T : Square n) : Square n →ₗ[ℝ] Square n where
  toFun W i j := ∑ b, ∑ a, (T i a*T j b)*W a b
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c y := by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem pair_update (T : Square n) (x y : Vec n) :
    pair (mul T x) (mul T y) = lift T (pair x y) := by
  funext i j
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,pair,mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def safe (r : ℕ) (W : Square n) :=
  (∀ i j, W i j = -W j i) ∧ (∀ i j : Ix n, i.val ≤ r → j.val ≤ r → W i j=0)

theorem safe_span {F : List A → Square n}
    (h : ∀ a, a.length ≤ k → safe r (F a)) {x : Square n} (b : x ∈ layer F k) :
    safe r x := by
  induction b using Submodule.span_induction with
  | mem z p =>
    obtain ⟨a,t,rfl⟩ := p
    exact h a t
  | zero => exact ⟨by simp,by simp⟩
  | add x y _ _ v u =>
    constructor
    · intro i j
      simp only [Pi.add_apply]
      linarith only [v.1 i j,u.1 i j]
    intro i j p q
    simp [v.2 i j p q,u.2 i j p q]
  | smul a x _ v =>
    constructor
    · intro i j
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [v.1 i j,mul_neg]
    intro i j p q
    simp [v.2 i j p q]

theorem safe_restrict {x y : Square n} (a : safe r x) (b : safe r y)
    (e : ∀ i : Slot n r, x i.val.1 i.val.2=y i.val.1 i.val.2) : x=y := by
  have lower (i j : Ix n) (z : j < i) : x i j=y i j := by
    by_cases p : r < i.val
    · exact e ⟨(i,j),p,z⟩
    have q : i.val ≤ r := le_of_not_gt p
    have t : j.val ≤ r := (show j.val ≤ i.val from z.le).trans q
    rw [a.2 i j q t,b.2 i j q t]
  funext i j
  rcases lt_trichotomy i j with p|p|p
  · rw [a.1 i j,b.1 i j,lower j i p]
  · subst j; linarith only [a.1 i i,b.1 i i]
  exact lower i j p

theorem depth_bound {F : List A → Square n} (h : ∀ a, a.length ≤ k → safe r (F a)) :
    finrank ℝ (layer F k) ≤ depth n r := by
  let f : layer F k →ₗ[ℝ] (Slot n r → ℝ) :=
    { toFun := fun x i => x.val i.val.1 i.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : Function.Injective f := by
    intro x y p
    exact Subtype.ext (safe_restrict (safe_span h x.property) (safe_span h y.property)
      (fun i => congrFun p i))
  simpa only [depth,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective e

end Revision

#print axioms Revision.pair_update
#print axioms Revision.safe_span
#print axioms Revision.safe_restrict
#print axioms Revision.depth_bound
