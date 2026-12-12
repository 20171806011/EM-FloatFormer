import Spacer
import Collision

/-! Finite synthesis. The first two estimates keep the powers of k.
The final theorem represents both evaluations of the *same* collision
experiment on a single product of branches and spacers. -/
noncomputable section
open Finset
namespace RandomClock.Assembly

theorem atom_scale {q T k W N A B U r b : ℝ}
    (ht : 0 < T) (hk : 0 < k) (hw : 0 ≤ W) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : 0 < U) (hr : 0 < r) (normal : U^2*k^2 = T)
    (micro : q*T^5 ≤ A*W*k^3*N) (pack : N * min r U ≤ B*U^2)
    (width : W*k^2 ≤ b*T^4) : q*k*min r U ≤ A*B*b := by
  apply le_of_mul_le_mul_right _ (show 0 < T^5 by positivity)
  calc
    _ = (q*T^5)*(k*min r U) := by ring
    _ ≤ (A*W*k^3*N)*(k*min r U) :=
      mul_le_mul_of_nonneg_right micro (by positivity)
    _ = (A*W*k^4)*(N*min r U) := by ring
    _ ≤ (A*W*k^4)*(B*U^2) :=
      mul_le_mul_of_nonneg_left pack (by positivity)
    _ = (A*B*T)*(W*k^2) := by rw [← normal]; ring
    _ ≤ (A*B*T)*(b*T^4) :=
      mul_le_mul_of_nonneg_left width (by positivity)
    _ = _ := by ring

theorem branch_scale {q T k W N A b : ℝ}
    (ht : 0 < T) (hk : 0 < k) (hw : 0 ≤ W) (ha : 0 ≤ A)
    (micro : q*T^5 ≤ A*W*k^3*N) (range : N*k ≤ T)
    (width : W*k^2 ≤ b*T^4) : q ≤ A*b := by
  apply le_of_mul_le_mul_right _ (show 0 < T^5 by positivity)
  calc
    _ ≤ A*W*k^3*N := micro
    _ = A*(W*k^2)*(N*k) := by ring
    _ ≤ A*(W*k^2)*T := mul_le_mul_of_nonneg_left range (by positivity)
    _ ≤ A*(b*T^4)*T := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left width ha) ht.le
    _ = _ := by ring

theorem climb (r : ℕ → ℝ) {k U c : ℝ} (hk : 2*c ≤ k)
    (hu : 0 < U) (hc : 0 < c) (start : 1 ≤ r 0)
    (next : ∀ i, k * min (r i) U ≤ c * r (i+1)) (n : ℕ) :
    min (2^n) U ≤ r n := by
  induction n with
  | zero => simpa only [pow_zero] using (min_le_left 1 U).trans start
  | succ i ih =>
    have h : min (2^i) U ≤ min (r i) U := le_min ih (min_le_right _ _)
    have d : 2 * min (2^i) U ≤ r (i+1) := by
      apply le_of_mul_le_mul_left _ hc
      calc
        _ = (2*c) * min (2^i) U := by ring
        _ ≤ k * min (2^i) U := mul_le_mul_of_nonneg_right hk (by positivity)
        _ ≤ k * min (r i) U := mul_le_mul_of_nonneg_left h (by linarith)
        _ ≤ _ := next i
    rw [pow_succ]
    rcases le_total (2^i:ℝ) U with h1|h2
    · rw [min_eq_left h1] at d
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h2] at d
      exact (min_le_right _ _).trans (by linarith)

theorem saturated (r : ℕ → ℝ) {k U c : ℝ} (hk : 2*c ≤ k)
    (hu : 0 < U) (hc : 0 < c) (start : 1 ≤ r 0)
    (next : ∀ i, k * min (r i) U ≤ c * r (i+1)) (n : ℕ)
    (enough : U ≤ 2^n) : k*U ≤ c*r (n+1) := by
  have a := climb r hk hu hc start next n
  rw [min_eq_right enough] at a
  simpa only [min_eq_right a] using next n

open Spacer Collision
variable {A B D I C : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]

/-- d is the vector of shared branch lengths. a,b are independent
branches at those lengths. s is the vector of common spacer outcomes. -/
abbrev Trip (D A : Type) := D × A × A
abbrev Env (D I B : Type) := D × (I → B)

def pairWeight (q : D → ℝ) (v : D → A → ℝ) (t : Trip D A) :=
  q t.1 * v t.1 t.2.1 * v t.1 t.2.2

def envWeight (q : D → ℝ) (p : I → B → ℝ) (u : Env D I B) :=
  q u.1 * weight p u.2

theorem pair_law (q : D → ℝ) (v : D → A → ℝ) (hd : ∑ d, q d = 1)
    (hv : ∀ d, ∑ a, v d a = 1) :
    ∑ t, pairWeight q v t = 1 := by
  simp only [Fintype.sum_prod_type,pairWeight,← mul_sum,hv,mul_one,hd]

theorem env_law (q : D → ℝ) (p : I → B → ℝ) (hd : ∑ d, q d = 1)
    (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ u, envWeight q p u = 1 := by
  have t : ∑ s, weight p s = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (κ := fun _ => B) p]
    simp [hp]
  simp only [Fintype.sum_prod_type,envWeight,← mul_sum,t,mul_one,hd]

section Event
variable (e : ℝ) (out : Trip D A → (I → B) → Point)
variable [dec : ∀ t s, Decidable (Near e (out t s))]

def partners (u : Env D I B) (a : A) : Finset A :=
  univ.filter (fun b => Near e (out (u.1,a,b) u.2))

def chance (p : I → B → ℝ) (t : Trip D A) :=
  ∑ s, weight p s * (if Near e (out t s) then 1 else 0)

omit [Fintype A] [Fintype D] in
theorem chance_le_one (p : I → B → ℝ) (t : Trip D A)
    (hp : ∀ i, ∑ a, p i a = 1) (pos : ∀ i a, 0 ≤ p i a) :
    chance e out p t ≤ 1 := by
  have w : ∑ s, weight p s = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (κ := fun _ => B) p]
    simp [hp]
  apply le_trans _ w.le
  apply sum_le_sum
  intro s _
  have pw : 0 ≤ weight p s := prod_nonneg (fun i _ => pos _ _)
  split
  · rw [mul_one]
  · simpa using pw

/-- The frame comparison (left) and the resampling comparison (right)
use a single joint law. This is a finite Fubini identity. -/
theorem same_experiment (q : D → ℝ) (v : D → A → ℝ) (p : I → B → ℝ) :
    (∑ u, envWeight q p u * pairs (v u.1) (partners e out u)) =
    (∑ t, pairWeight q v t * chance e out p t) := by
  simp only [envWeight, pairs, partners, pairWeight, chance, sum_filter,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro s _
  split <;> ring

/-- A finite obstruction after geometric grouping and time dispersion.
No assertion about how a controller might materialize the groups is made. -/
theorem incompatible [DecidableEq C]
    (q : D → ℝ) (v : D → A → ℝ) (p : I → B → ℝ)
    (len : B → ℕ) (good : Env D I B → Finset A)
    (code : Env D I B → A → C) (bins : Env D I B → Finset C)
    (rare : Finset (Trip D A))
    {cap u b : ℝ} (he : 0 < e) (hc : 0 ≤ cap) (hb : 0 ≤ b)
    (posD : ∀ d, 0 ≤ q d) (posA : ∀ d a, 0 ≤ v d a) (posB : ∀ i s, 0 ≤ p i s)
    (lawD : ∑ d, q d = 1) (lawA : ∀ d, ∑ a, v d a = 1) (lawB : ∀ i, ∑ s, p i s = 1)
    (land : ∀ z a, a ∈ good z → code z a ∈ bins z)
    (close : ∀ z a, a ∈ good z → ∀ a' ∈ good z, code z a' = code z a →
        Near e (out (z.1,a,a') z.2))
    (size : ∀ z, ((bins z).card:ℝ) ≤ cap)
    (mass : 1/5 ≤ ∑ z, envWeight q p z * ∑ a ∈ good z, v z.1 a)
    (small : ∑ t ∈ rare, pairWeight q v t ≤ u)
    (atoms : ∀ i d, (∑ a with len a = d, p i a) ≤ b)
    (spacers : ∀ t, t ∉ rare → ∃ j k : I, ∃ G H : (I → B) → Prop,
      (∀ s, G s ∨ H s) ∧ Separated len (out t) j G e ∧ Separated len (out t) k H e)
    (budget : cap * (u + 98*b) < 1/25) : False := by
  have ep : ∀ z, 0 ≤ envWeight q p z := fun z =>
    mul_nonneg (posD _) (prod_nonneg (fun _ _ => posB _ _))
  have pp : ∀ t, 0 ≤ pairWeight q v t := fun _ =>
    mul_nonneg (mul_nonneg (posD _) (posA _ _)) (posA _ _)
  have low := shared (envWeight q p) (fun z a => v z.1 a)
    (partners e out) code good bins ep (env_law q p lawD lawB)
    (fun z a => posA z.1 a) land
    (fun z a ha a' ha' eq => mem_filter.mpr ⟨mem_univ _, close z a ha a' ha' eq⟩)
    size mass
  rw [same_experiment e out q v p] at low
  have high : (∑ t, pairWeight q v t * chance e out p t) ≤ u + 98*b := by
    apply split_mass (pairWeight q v) (chance e out p) rare pp (pair_law q v lawD lawA)
      (by positivity) small (fun t => chance_le_one e out p t lawB posB)
    intro t ht
    obtain ⟨j,k,G,H,tails,ga,ha⟩ := spacers t ht
    exact two_candidates p len (out t) j k G H he hb posB lawB atoms tails ga ha
  exact (not_lt_of_ge (low.trans (mul_le_mul_of_nonneg_left high hc))) budget

end Event

theorem obstruction_budget {S C D b : ℝ} (hs : 0 < S) (hc : 0 < C)
    (small : 98*D*b < 1/(50*C)) (large : 50*C < S) :
    (C*S)*(1/S^2 + 98*(D*b/S)) < 1/25 := by
  have h : 98*D*b*(50*C) < 1 := (lt_div_iff₀ (by positivity)).mp small
  have m : C/S < 1/50 := (div_lt_iff₀ hs).mpr (by linarith)
  calc
    _ = C/S + 98*D*b*C := by field_simp
    _ < _ := by linarith

theorem public_budget {T W cells labels n C : ℝ}
    (ht : 0 < T) (hn : 0 < n) (hw : 0 ≤ W) (hc : 0 ≤ C)
    (count : cells ≤ C*T) (scale : T ≤ 16*n)
    (bound : labels * n^3 * T^2 ≤ C) (mass : 35/100 ≤ W*n*cells*labels)
    (pos : 0 ≤ labels) : 35/100*T^3 ≤ 16^2*C^2*W := by
  have a := mul_le_mul_of_nonneg_left count (mul_nonneg (mul_nonneg hw hn.le) pos)
  have h : 35/100 ≤ W*n*(C*T)*labels :=
    mass.trans (by nlinarith only [a])
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  calc
    _ ≤ (W*n*(C*T)*labels)*T^3*n^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = (W*C)*(labels*n^3*T^2)*T^2 := by ring
    _ ≤ (W*C)*C*(16*n)^2 := mul_le_mul
      (mul_le_mul_of_nonneg_left bound (by positivity)) (pow_le_pow_left₀ ht.le scale 2)
      (by positivity) (by positivity)
    _ = _ := by ring

end RandomClock.Assembly

#print axioms RandomClock.Assembly.atom_scale
#print axioms RandomClock.Assembly.branch_scale
#print axioms RandomClock.Assembly.climb
#print axioms RandomClock.Assembly.saturated
#print axioms RandomClock.Assembly.pair_law
#print axioms RandomClock.Assembly.env_law
#print axioms RandomClock.Assembly.chance_le_one
#print axioms RandomClock.Assembly.same_experiment
#print axioms RandomClock.Assembly.incompatible
#print axioms RandomClock.Assembly.obstruction_budget
#print axioms RandomClock.Assembly.public_budget
