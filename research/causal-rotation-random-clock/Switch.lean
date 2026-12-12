import Amplify
import Incidence

/-! One finite implication for the four-row test in §6.2.
The hypotheses describe geometry of successful pairs at fixed rows,
the probabilities of individual atoms, and angular bin budgets.
There is no hypothesis bounding the mass of a successful rectangle. -/

noncomputable section
open Finset RandomClock.Amplify
namespace RandomClock.Switch

variable {A C V J K : Type} [Fintype A] [Fintype C]
  [NormedAddCommGroup V] [DecidableEq J] [DecidableEq K]

def marks (l : A → J) (r : C → J) (v : A × C) := (l v.1,r v.2)

/-- Unnormalized summaries of the two copies of each outside
difference. Vectors here are expressed in the common suffix frame. -/
def Close (e σ : ℝ) (x : A → V) (y : C → V) (v w : A × C) :=
  ∃ U X Y : V, ‖U‖ = ‖x v.1-x w.1‖ ∧ ‖Y‖ = ‖y v.2-y w.2‖ ∧
    ‖X‖ = ‖Y‖ ∧ ‖U+X‖ ≤ 3*e ∧ ‖X-Y‖ ≤ σ/4 ∧
    8*e*‖Y‖ ≤ σ*‖X-Y‖ ∧ (‖U+Y‖ ≤ σ → ‖U+Y‖ ≤ 3*e)

omit [Fintype A] [Fintype C] in
theorem marked_count (P : Finset (A × C)) (l : A → J) (r : C → J)
    (x : A → V) (y : C → V) (code : A × C → K) (bins : Finset K)
    {L : ℕ} {e σ : ℝ} (he : 0 < e) (gap : 12*e ≤ σ)
    (cells : ∀ H : Finset (A × C), (∀ v ∈ H, ∀ w ∈ H,
       ‖x v.1-x w.1‖ ≤ 2*σ ∧ ‖y v.2-y w.2‖ ≤ σ) →
         (H.image (marks l r)).card ≤ L)
    (land : ∀ v ∈ P, code v ∈ bins)
    (near : ∀ v ∈ P, ∀ w ∈ P, code v = code w → Close e σ x y v w) :
    (P.image (marks l r)).card ≤ bins.card * L := by
  have h := joined_cover P (marks l r) code (fun _ => ()) bins {()} (L := L)
    (by intro v hv; exact ⟨land v hv,mem_singleton_self _⟩) (by
      intro k _ z _
      apply cells
      intro v hv w hw
      obtain ⟨a,b,_⟩ := mem_filter.mp hv
      obtain ⟨c,d,_⟩ := mem_filter.mp hw
      obtain ⟨U,X,Y,hu,hy,hx,u,s,t,m⟩ := near v a w c (b.trans d.symm)
      have h := double_lock U X Y he gap hx u s t m
      rw [← hu,← hy]
      exact h.symm)
  simpa using h

theorem marked_mass (P : Finset (A × C)) (l : A → J) (r : C → J)
    (p : A → ℝ) (q : C → ℝ) (x : A → V) (y : C → V)
    (code : A × C → K) (bins : Finset K)
    {L : ℕ} {e σ u : ℝ} (he : 0 < e) (gap : 12*e ≤ σ)
    (hu : 0 ≤ u) (pp : ∀ a, 0 ≤ p a) (pq : ∀ c, 0 ≤ q c)
    (left : ∀ i, (∑ a with l a = i, p a) ≤ u)
    (right : ∀ j, (∑ c with r c = j, q c) ≤ u)
    (cells : ∀ H : Finset (A × C), (∀ v ∈ H, ∀ w ∈ H,
       ‖x v.1-x w.1‖ ≤ 2*σ ∧ ‖y v.2-y w.2‖ ≤ σ) →
         (H.image (marks l r)).card ≤ L)
    (land : ∀ v ∈ P, code v ∈ bins)
    (near : ∀ v ∈ P, ∀ w ∈ P, code v = code w → Close e σ x y v w) :
    (∑ v ∈ P, p v.1*q v.2) ≤ bins.card * (L:ℝ) * u^2 := by
  have m := Incidence.light_support p q l r P (P.image (marks l r))
    (fun _ hv => mem_image_of_mem _ hv) hu pp pq left right
  have h := marked_count P l r x y code bins he gap cells land near
  exact m.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _))

section Rows
variable {F B G H : Type} [Fintype F] [Fintype B] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [DecidableEq A] [DecidableEq C]

def test (hit : F → B → Finset (A × C)) (v : A × C) (i : B) (a : F) : ℝ :=
  if v ∈ hit a i then 1 else 0

def four (hit : F → B → Finset (A × C)) (a t : F) (i j : B) :=
  (hit a i ∩ hit t i) ∩ (hit a j ∩ hit t j)

omit [Fintype F] [Fintype B] in
theorem four_mass (hit : F → B → Finset (A × C)) (p : A → ℝ) (q : C → ℝ)
    (a t : F) (i j : B) :
    (∑ v : A × C, (p v.1*q v.2) *
      ((test hit v i a * test hit v i t) * (test hit v j a * test hit v j t))) =
       ∑ v ∈ four hit a t i j, p v.1*q v.2 := by
  have cut : (∑ v ∈ four hit a t i j, p v.1*q v.2) =
      ∑ v : A × C, if v ∈ four hit a t i j then p v.1*q v.2 else 0 := by
    rw [← sum_filter]
    simp
  rw [cut]
  apply sum_congr rfl
  intro v _
  simp only [four,mem_inter,test]
  split_ifs <;> first | ring1 | simp_all

/-- The code contains the two outside lengths, one successful grouping
at the first middle value, and one square at the right position.
The hypotheses are pointwise geometric facts within these cells. -/
theorem four_obstruction
    (pf : F → ℝ) (pb : B → ℝ) (p : A → ℝ) (q : C → ℝ)
    (hit : F → B → Finset (A × C))
    (f : F → G) (g : B → H) (badF : F → Finset F) (badB : B → Finset B)
    (l : A → J) (r : C → J) (x : A → V) (y : C → V)
    {e σ η T X U W D u jF jB : ℝ} {L : ℕ}
    (xp : 0 < X) (tp : 0 < T) (ep : 0 < e) (gap : 12*e ≤ σ) (hp : 0 < η)
    (posF : ∀ a, 0 ≤ pf a) (lawF : ∑ a, pf a = 1)
    (posB : ∀ b, 0 ≤ pb b) (lawB : ∑ b, pb b = 1)
    (posA : ∀ a, 0 ≤ p a) (lawA : ∑ a, p a = 1)
    (posC : ∀ c, 0 ≤ q c) (lawC : ∑ c, q c = 1)
    (filledF : ∀ v, 0 < bin pf f v) (filledB : ∀ v, 0 < bin pb g v)
    (capF : ∀ a, (∑ t ∈ badF a, pf t) ≤ jF)
    (capB : ∀ i, (∑ j ∈ badB i, pb j) ≤ jB)
    (budgetF : (Fintype.card G:ℝ)*jF < η^2/8)
    (budgetB : (Fintype.card H:ℝ)*jB < η^4/128)
    (left : ∀ i, (∑ a with l a = i, p a) ≤ u)
    (right : ∀ j, (∑ c with r c = j, q c) ≤ u)
    (cells : ∀ R : Finset (A × C), (∀ v ∈ R, ∀ w ∈ R,
       ‖x v.1-x w.1‖ ≤ 2*σ ∧ ‖y v.2-y w.2‖ ≤ σ) →
         (R.image (marks l r)).card ≤ L)
    (geom : ∀ a t i j, f t = f a → t ∉ badF a → g j = g i → j ∉ badB i →
      ∃ (n z : ℝ) (code : A × C → K) (bins : Finset K),
        0 ≤ z ∧ n*η^2*X^8 ≤ U*T ∧ z*η^8*X^14 ≤ W*T ∧
        (bins.card:ℝ) ≤ (X^10)^2*n*z ∧
        (∀ v ∈ four hit a t i j, code v ∈ bins) ∧
        (∀ v ∈ four hit a t i j, ∀ w ∈ four hit a t i j,
             code v = code w → Close e σ x y v w))
    (up : 0 ≤ u) (atom : u*T ≤ D) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (grows : 128*U*W*L*D^2 < η^14*X^2) :
    (∑ v : A × C, (p v.1*q v.2) * ∑ i, pb i * ∑ a, pf a * test hit v i a) < η/2 := by
  by_contra! mass
  let w := fun v : A × C => p v.1*q v.2
  have wp : ∀ v, 0 ≤ w v := fun _ => mul_nonneg (posA _) (posC _)
  have law : ∑ v, w v = 1 := by
    simp only [w,Fintype.sum_prod_type,← mul_sum,lawC,mul_one,lawA]
  have value : ∀ v i a, test hit v i a ∈ Set.Icc (0:ℝ) 1 := by
    intro v i a
    unfold test
    split <;> simp
  obtain ⟨a,t,i,j,hf,ha,hg,hi,m⟩ :=
    four_rows pf pb w (test hit) f g badF badB posF lawF posB lawB wp law
      filledF filledB value hp mass capF capB budgetF budgetB
  unfold w at m
  rw [four_mass] at m
  obtain ⟨n,z,code,bins,hz,pack,zones,size,land,near⟩ := geom a t i j hf ha hg hi
  have est := marked_mass _ l r p q x y code bins ep gap up posA posC left right
    cells land near
  have count := est.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right size (Nat.cast_nonneg L)) (sq_nonneg u))
  exact (not_le_of_gt grows) (two_scale tp xp hp up hU hW (Nat.cast_nonneg L) hz
    atom pack zones m count)

end Rows

section Single
variable {F B G : Type} [Fintype F] [Fintype B] [Fintype G] [DecidableEq G] [DecidableEq B]

theorem single_obstruction (p : F → ℝ) (q : B → ℝ)
    (hit : F → Finset B) (f : F → G) (near : F → Finset F) (cell : B → J)
    {η T X U D u j : ℝ}
    (xp : 0 < X) (tp : 0 < T) (hp : 0 < η)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1)
    (posB : ∀ b, 0 ≤ q b) (lawB : ∑ b, q b = 1)
    (full : ∀ v, 0 < bin p f v)
    (cap : ∀ a, (∑ t ∈ near a, p t) ≤ j)
    (budget : (Fintype.card G:ℝ)*j < η^2/8)
    (cells : ∀ c, (∑ b with cell b = c, q b) ≤ u)
    (geom : ∀ a t, f t = f a → t ∉ near a →
      ∃ n : ℝ, n*η^2*X^8 ≤ U*T ∧
         (((hit a ∩ hit t).image cell).card:ℝ) ≤ X^7*n)
    (up : 0 ≤ u) (atom : u*T ≤ D) (hU : 0 ≤ U) (grows : 8*U*D < η^4*X) :
    (∑ i, q i * ∑ a, p a * (if i ∈ hit a then 1 else 0)) < η/2 := by
  by_contra! mass
  let k := fun i a => if i ∈ hit a then (1:ℝ) else 0
  have unit : ∀ i a, k i a ∈ Set.Icc (0:ℝ) 1 := by
    intro i a
    unfold k
    split <;> simp
  obtain ⟨a,t,hf,ht,m⟩ := select_rows p q k f near pos law full posB lawB
    (by positivity : 0 < η/2) mass cap (by linarith) (overlap_upper q _ posB lawB unit)
  let R := hit a ∩ hit t
  have same : overlap q k a t = ∑ i ∈ R, q i := by
    have h : (∑ i ∈ R, q i) = ∑ i, if i ∈ R then q i else 0 := by
      rw [← sum_filter]
      simp
    rw [h]
    unfold overlap
    apply sum_congr rfl
    intro i _
    by_cases h1 : i ∈ hit a <;> by_cases h2 : i ∈ hit t <;> simp [R,k,h1,h2]
  rw [same] at m
  have big : η^2/8 ≤ ∑ i ∈ R, q i := by linarith
  obtain ⟨n,pack,size⟩ := geom a t hf ht
  have count : (∑ i ∈ R, q i) ≤ X^7*n*u := by
    rw [← sum_fiberwise_of_maps_to (g := cell)
      (fun i hi => mem_image_of_mem cell hi : ∀ i ∈ R, cell i ∈ R.image cell)]
    have h : ∀ c ∈ R.image cell, (∑ i ∈ R with cell i = c, q i) ≤ u := by
      intro c _
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ R))
        (fun i _ _ => posB i)).trans (cells c)
    apply le_trans _ (mul_le_mul_of_nonneg_right size up)
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (R.image cell) _ u h
  exact (not_le_of_gt grows) (one_scale tp xp hp up hU atom pack big count)

end Single

/-- Integrate the two alternatives for B. The first has an outside
conditioning, the second a single global four-row cap. -/
theorem integrate {A : Type} [Fintype A] (p f : A → ℝ)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1)
    {s η a b x y z : ℝ} (he : 0 < η) (start : 3*η ≤ s)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pieces : a+b ≤ 1)
    (h₁ : x ≤ a) (h₂ : y ≤ b)
    (total : s ≤ x+y+(∑ k, p k * f k)+z)
    (single : ∀ k, f k < η/2)
    (four_bound : z < η/2) :
    (η ≤ a ∧ (s-3*η)*a ≤ x) ∨ (η ≤ b ∧ (s-3*η)*b ≤ y) := by
  have h : (∑ k, p k * f k) ≤ η/2 := by
    apply le_trans _ (show (∑ k, p k * (η/2)) ≤ η/2 by rw [← sum_mul,law,one_mul])
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (single k).le (pos k)
  exact branch_pick he start pa pb pieces h₁ h₂ (by linarith)

end RandomClock.Switch

#print axioms RandomClock.Switch.marked_count
#print axioms RandomClock.Switch.marked_mass
#print axioms RandomClock.Switch.four_mass
#print axioms RandomClock.Switch.four_obstruction
#print axioms RandomClock.Switch.single_obstruction
#print axioms RandomClock.Switch.integrate
