import NearLossless

namespace M3Cubic
open M3NearLossless

private theorem total_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (by intro i hi; exact h i (by omega))) (h n (by omega))

private theorem total_const (n v : Nat) : total n (fun _ => v) = n*v := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.add_mul]

/-- The extreme common-neighbor rectangle controls the *weighted* cut
for one ordered endpoint pair, at all displacements, including zero. -/
theorem pair_cost (b w c M : Nat) (h : (c-1)*w ≤ M) :
    min b w * c ≤ b+M := by
  cases c with
  | zero => simp
  | succ c =>
    simp only [Nat.add_one_sub_one] at h
    have h₁ := Nat.mul_le_mul_left c (Nat.min_le_right b w)
    have h₂ := Nat.min_le_left b w
    have rew : min b w * (c+1) = c * min b w + min b w := by grind
    omega

/-- Truncating a displacement to b preserves the boundary indicator
even if the original interval already spans several blocks. -/
theorem cut_truncate (b y w : Nat) (hb : 0 < b) :
    (y/b = (y+min w b)/b) ↔ y/b = (y+w)/b := by
  by_cases hw : w ≤ b
  · simp [Nat.min_eq_left hw]
  · have hw' : b ≤ w := by omega
    have hh := Nat.div_le_div_right (c := b) (show y+b ≤ y+w by omega)
    rw [Nat.add_div_right y hb] at hh
    simp [Nat.min_eq_right hw',Nat.add_div_right y hb]
    omega

/-- For P enumerated ordered endpoint pairs, x the smaller label, w the
label gap, and c the actual number of common neighbors, choose one
global grid offset with at most P(1+M/b) cut ordered wedges. -/
theorem offset_wedges (b P M : Nat) (x w c : Nat → Nat) (hb : 0 < b)
    (hr : ∀ i < P, (c i-1)*w i ≤ M) :
    ∃ k < b, b*total P (fun i =>
      (if (x i+k)/b=(x i+k+w i)/b then 0 else 1)*c i) ≤ P*(b+M) := by
  obtain ⟨k,hk,hcost⟩ := choose_origin b P x (fun i => min (w i) b) c hb
    (by intro i _; exact Nat.min_le_right _ _)
  have equiv (i : Nat) := cut_truncate b (x i+k) (w i) hb
  simp only [equiv] at hcost
  have all := total_mono P (fun i => min (w i) b*c i) (fun _ => b+M)
    (by intro i hi; rw [Nat.min_comm]; exact pair_cost b (w i) (c i) M (hr i hi))
  rw [total_const] at all
  exact ⟨k,hk,Nat.le_trans hcost all⟩

/-- Cross-multiplied elementary consequence of densifying: deletion of one
vertex of degree deg below E/A would strictly improve the ratio. -/
theorem maximal_degree (E A deg : Nat) (hA : 0 < A) (hdeg : deg ≤ E)
    (maximal : (E-deg)*A ≤ E*(A-1)) : E ≤ deg*A := by
  have ha : A = (A-1)+1 := by omega
  have he : E = (E-deg)+deg := by omega
  have h1 : (E-deg)*A + deg*A = E*A := by rw [←Nat.add_mul,←he]
  have h2 : E*(A-1)+E = E*A := by rw [←Nat.mul_succ]; congr 1; omega
  omega

/-- A nonempty simple graph of E≥2 edges has at most E/2 edges in a
one-label-by-one-label square. The other case uses the sensor window cap. -/
theorem tile_half (b E e : Nat) (hE : 2 ≤ E)
    (singleton : b ≤ 1 → e ≤ 1) (window : 1 < b → 2*e ≤ E) :
    2*e ≤ E := by
  by_cases hb : b ≤ 1
  · have := singleton hb ; omega
  · exact window (by omega)

section Ordered
open Std Lean.Grind
variable {S : Type} [CommRing S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]

/-- A one-step drop of at most H/D² loses at most 3H in cubic potential. -/
theorem cubic_loss (D D' H : S) (hD : 0 ≤ D) (hc : 0 ≤ D') (hH : 0 ≤ H)
    (loss : (D-D')*(D*D) ≤ H) : D^3 ≤ D'^3 + 3*H := by
  by_cases h : D' ≤ D
  · have pos : 0 ≤ D-D' := by grind
    have p := OrderedRing.mul_le_mul_of_nonneg_right h hD
    have q := OrderedRing.mul_le_mul_of_nonneg_left h hc
    have bound : D*D+D*D'+D'*D' ≤ 3*(D*D) := by grind
    have prod := OrderedRing.mul_le_mul_of_nonneg_left bound pos
    grind
  · have h0 : D ≤ D' := by grind
    have p := OrderedRing.mul_le_mul_of_nonneg_right h0 hD
    have q := OrderedRing.mul_le_mul_of_nonneg_left h0 hc
    have sq : D*D ≤ D'*D' := by grind
    have pu := OrderedRing.mul_le_mul_of_nonneg_left h0 (OrderedRing.mul_nonneg hD hD)
    have qu := OrderedRing.mul_le_mul_of_nonneg_right sq hc
    grind

/-- Telescoping is valid even if a maximum-density child increases the
potential. Here accumulated J H is J copies of H in the ordered ring. -/
theorem telescope (J : Nat) (f : Nat → S) (H : S)
    (h : ∀ i < J, f i ≤ f (i+1)+H) :
    f 0 ≤ f J + accumulated J H := by
  induction J with
  | zero => simp only [accumulated]; grind
  | succ J ih =>
    have h0 := ih (by intro i hi; exact h i (by omega))
    have h1 := h J (by omega)
    simp only [accumulated]; grind
end Ordered

/-- A positive chain of integer edge counts cannot halve J times after
2^J exceeds its initial edge count. -/
theorem halving_horizon (J : Nat) (E : Nat → Nat)
    (positive : 0 < E J) (h : ∀ j < J, 2*E (j+1) ≤ E j) : 2^J ≤ E 0 := by
  have product_bound (m : Nat) (hm : m ≤ J) : 2^m * E m ≤ E 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have prev := ih (by omega)
      have next := Nat.mul_le_mul_left (2^m) (h m (by omega))
      calc
        2^(m+1)*E (m+1) = 2^m*(2*E (m+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
        _ ≤ _ := Nat.le_trans next prev
  have pp := product_bound J (by omega)
  have h1 := Nat.mul_le_mul_left (2^J) (show 1 ≤ E J from positive)
  omega

#print axioms pair_cost
#print axioms cut_truncate
#print axioms offset_wedges
#print axioms maximal_degree
#print axioms tile_half
#print axioms cubic_loss
#print axioms telescope
#print axioms halving_horizon
end M3Cubic
