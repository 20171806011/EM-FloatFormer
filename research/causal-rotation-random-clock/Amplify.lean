import Collision
import Posterior

/-! Amplification by interleaving three blocks. All probabilities below
are ordinary finite weighted sums. The code type C contains occupied
angular bins only, so every mass in a denominator is positive. -/
noncomputable section
open Finset
namespace RandomClock.Amplify

section Bins
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

def bin (p : A → ℝ) (f : A → C) (c : C) := ∑ a with f a = c, p a

def same (p : A → ℝ) (f : A → C) (a b : A) :=
  if f b = f a then p a * p b / bin p f (f a) else 0

theorem all_bins (p : A → ℝ) (f : A → C) :
    ∑ c, bin p f c = ∑ a, p a := sum_fiberwise univ f p

omit [Fintype C] in
theorem same_nonneg (p : A → ℝ) (f : A → C)
    (pos : ∀ a, 0 ≤ p a) (full : ∀ c, 0 < bin p f c) (a b : A) :
    0 ≤ same p f a b := by
  unfold same
  split
  · exact div_nonneg (mul_nonneg (pos _) (pos _)) (full _).le
  · exact le_rfl

theorem same_sum (p g : A → ℝ) (f : A → C) :
    (∑ a, ∑ b, same p f a b * (g a * g b)) =
    ∑ c, (bin (fun a => p a*g a) f c)^2 / bin p f c := by
  rw [← sum_fiberwise univ f (fun a => ∑ b, same p f a b * (g a * g b))]
  apply sum_congr rfl
  intro c _
  unfold bin
  rw [sq,sum_mul,sum_div]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum,sum_div,sum_filter]
  apply sum_congr rfl
  intro b _
  unfold same
  rw [(mem_filter.mp ha).2]
  unfold bin
  split <;> ring

theorem same_law (p : A → ℝ) (f : A → C) (law : ∑ a, p a = 1)
    (full : ∀ c, 0 < bin p f c) : ∑ a, ∑ b, same p f a b = 1 := by
  have h := same_sum p (fun _ => 1) f
  simp only [mul_one] at h
  rw [h,← law,← all_bins p f]
  apply sum_congr rfl
  intro c _
  have t := full c
  field_simp

theorem repeated (p g : A → ℝ) (f : A → C)
    (law : ∑ a, p a = 1) (full : ∀ c, 0 < bin p f c) :
    (∑ a, p a*g a)^2 ≤ ∑ a, ∑ b, same p f a b * (g a * g b) := by
  let w := bin (fun a => p a * g a) f
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset C)
    (r := w) (f := bin p f) (g := fun c => w c^2 / bin p f c)
    (fun c _ => (full c).le)
    (fun c _ => div_nonneg (sq_nonneg _) (full c).le)
    (fun c _ => by have t := full c; field_simp; exact le_rfl)
  rw [all_bins p f,law,one_mul] at h
  rw [same_sum,← all_bins (fun a => p a*g a) f]
  exact h

def overlap (q : B → ℝ) (hit : B → A → ℝ) (a b : A) :=
  ∑ t, q t * (hit t a * hit t b)

theorem pair_lower (p : A → ℝ) (q : B → ℝ) (hit : B → A → ℝ) (f : A → C)
    (law : ∑ a, p a = 1) (full : ∀ c, 0 < bin p f c)
    (pos : ∀ t, 0 ≤ q t) (norm : ∑ t, q t = 1)
    {τ : ℝ} (ht : 0 < τ) (mass : τ ≤ ∑ t, q t * ∑ a, p a * hit t a) :
    τ^2 ≤ ∑ a, ∑ b, same p f a b * overlap q hit a b := by
  let g := fun t => ∑ a, p a * hit t a
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset B)
    (r := fun t => q t * g t) (f := q) (g := fun t => q t * (g t)^2)
    (fun t _ => pos t) (fun t _ => mul_nonneg (pos t) (sq_nonneg _))
    (fun t _ => by exact le_of_eq (by ring))
  rw [norm,one_mul] at h
  calc
    _ ≤ ∑ t, q t * (g t)^2 := (pow_le_pow_left₀ ht.le mass 2).trans h
    _ ≤ ∑ t, q t * ∑ a, ∑ b, same p f a b * (hit t a * hit t b) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (repeated p (hit t) f law full) (pos t))
    _ = _ := by
      unfold overlap
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro t _
      ring

theorem near_mass (p : A → ℝ) (f : A → C) (bad : A → Finset A)
    (pos : ∀ a, 0 ≤ p a) (full : ∀ c, 0 < bin p f c)
    {u : ℝ} (cap : ∀ a, (∑ b ∈ bad a, p b) ≤ u) :
    (∑ a, ∑ b ∈ bad a, same p f a b) ≤ (Fintype.card C:ℝ) * u := by
  have row : ∀ a, (∑ b ∈ bad a, same p f a b) ≤ p a * u / bin p f (f a) := by
    intro a
    calc
      _ ≤ ∑ b ∈ bad a, p a * p b / bin p f (f a) := by
        apply sum_le_sum
        intro b _
        unfold same
        split
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (pos _) (pos _)) (full _).le
      _ ≤ _ := by
        rw [← sum_div,← mul_sum]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cap a) (pos _)) (full _).le
  apply (sum_le_sum (fun a _ => row a)).trans
  rw [← sum_fiberwise univ f (fun a => p a * u / bin p f (f a))]
  have eq : ∀ c, (∑ a with f a = c, p a * u / bin p f (f a)) = u := by
    intro c
    calc
      _ = ∑ a with f a = c, p a * u / bin p f c := by
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2]
      _ = _ := by
        rw [← sum_div,← sum_mul]
        change bin p f c * u / bin p f c = _
        have t := full c
        field_simp
  simp [eq]

theorem select_rows (p : A → ℝ) (q : B → ℝ) (hit : B → A → ℝ) (f : A → C)
    (bad : A → Finset A)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1) (full : ∀ c, 0 < bin p f c)
    (tpos : ∀ t, 0 ≤ q t) (norm : ∑ t, q t = 1)
    {τ u : ℝ} (ht : 0 < τ) (mass : τ ≤ ∑ t, q t * ∑ a, p a * hit t a)
    (cap : ∀ a, (∑ b ∈ bad a, p b) ≤ u)
    (budget : (Fintype.card C:ℝ) * u < τ^2 / 2)
    (upper : ∀ a b, overlap q hit a b ≤ 1) :
    ∃ a b, f b = f a ∧ b ∉ bad a ∧ τ^2 / 2 ≤ overlap q hit a b := by
  classical
  by_contra! h
  have lo := pair_lower p q hit f law full tpos norm ht mass
  have hi := near_mass p f bad pos full cap
  have mid : (∑ a, ∑ b, same p f a b * overlap q hit a b) ≤
      (∑ a, ∑ b ∈ bad a, same p f a b) + (τ^2 / 2) * ∑ a, ∑ b, same p f a b := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    have cut : (∑ b ∈ bad a, same p f a b) =
        ∑ b, if b ∈ bad a then same p f a b else 0 := by
      rw [← sum_filter]
      simp
    rw [cut,← sum_add_distrib]
    apply sum_le_sum
    intro b _
    have w := same_nonneg p f pos full a b
    by_cases hx : b ∈ bad a
    · rw [ite_eq_left hx]
      nlinarith [mul_le_mul_of_nonneg_left (upper a b) w,
        mul_nonneg (show 0 ≤ τ^2/2 by positivity) w]
    · rw [ite_eq_right hx,zero_add,mul_comm (τ^2/2)]
      by_cases samecode : f b = f a
      · exact mul_le_mul_of_nonneg_left (h a b samecode hx).le w
      · simp [same,samecode]
  rw [same_law p f law full] at mid
  linarith

end Bins

/-- A is the difference in the left word. X,Y are two rotations of
the same right-word difference. The last hypothesis is a consequence of
a successful common receipt at the second middle row. -/
theorem double_lock {V : Type} [NormedAddCommGroup V] (A X Y : V)
    {e σ : ℝ} (he : 0 < e) (gap : 12*e ≤ σ)
    (eq : ‖X‖ = ‖Y‖) (first : ‖A+X‖ ≤ 3*e)
    (small : ‖X-Y‖ ≤ σ/4) (large : 8*e*‖Y‖ ≤ σ*‖X-Y‖)
    (probe : ‖A+Y‖ ≤ σ → ‖A+Y‖ ≤ 3*e) :
    ‖Y‖ ≤ σ ∧ ‖A‖ ≤ 2*σ := by
  have t := norm_sub_le (A+X) (X-Y)
  rw [add_sub_assoc,sub_sub_cancel] at t
  have second : ‖A+Y‖ ≤ 3*e := probe (by linarith)
  have u := norm_sub_le (A+X) (A+Y)
  rw [add_sub_add_left_eq_sub] at u
  have bv : ‖Y‖ ≤ σ := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*e by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show ‖X-Y‖ ≤ 6*e by linarith)
      (show 0 ≤ σ by linarith)]
  have a := norm_sub_le (A+X) X
  rw [add_sub_cancel_right] at a
  exact ⟨bv,by linarith⟩

theorem joined_cover {A B G Z : Type} [DecidableEq B] [DecidableEq G] [DecidableEq Z]
    (P : Finset A) (cell : A → B) (group : A → G) (zone : A → Z)
    (groups : Finset G) (zones : Finset Z) {L : ℕ}
    (land : ∀ a ∈ P, group a ∈ groups ∧ zone a ∈ zones)
    (localCount : ∀ g ∈ groups, ∀ z ∈ zones,
      ((P.filter (fun a => group a = g ∧ zone a = z)).image cell).card ≤ L) :
    (P.image cell).card ≤ groups.card * zones.card * L := by
  let D := groups ×ˢ zones
  let fibers := fun k : G × Z =>
    (P.filter (fun a => group a = k.1 ∧ zone a = k.2)).image cell
  have inc : P.image cell ⊆ D.biUnion fibers := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_biUnion.mpr ⟨(group a,zone a),mem_product.mpr (land a ha),
      mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl,rfl⟩,rfl⟩⟩
  calc
    _ ≤ (D.biUnion fibers).card := card_le_card inc
    _ ≤ ∑ k ∈ D, (fibers k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ D, L := sum_le_sum (fun k hk =>
      localCount _ (mem_product.mp hk).1 _ (mem_product.mp hk).2)
    _ = _ := by simp [D]

theorem one_scale {q T X η A D n u : ℝ}
    (ht : 0 < T) (hx : 0 < X) (he : 0 < η) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (atom : u*T ≤ D)
    (pack : n*η^2*X^8 ≤ A*T)
    (success : η^2/8 ≤ q) (count : q ≤ X^7*n*u) :
    η^4*X ≤ 8*A*D := by
  apply le_of_mul_le_mul_right _ (show 0 < T^2 * X^7 by positivity)
  calc
    _ = η^2/8 * (8*η^2*X^8*T^2) := by ring
    _ ≤ (X^7*n*u) * (8*η^2*X^8*T^2) :=
      mul_le_mul_of_nonneg_right (success.trans count) (by positivity)
    _ = (n*η^2*X^8) * (u*T) * (8*X^7*T) := by ring
    _ ≤ (A*T)*D*(8*X^7*T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul pack atom (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by ring

theorem two_scale {q T X η A B D n z u L : ℝ}
    (ht : 0 < T) (hx : 0 < X) (he : 0 < η) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (hz : 0 ≤ z)
    (atom : u*T ≤ D) (pack : n*η^2*X^8 ≤ A*T)
    (zones : z*η^8*X^14 ≤ B*T)
    (success : η^4/128 ≤ q) (count : q ≤ (X^10)^2*n*z*L*u^2) :
    η^14*X^2 ≤ 128*A*B*L*D^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < T^4 * X^20 by positivity)
  calc
    _ = η^4/128 * (128*η^10*X^22*T^4) := by ring
    _ ≤ ((X^10)^2*n*z*L*u^2) * (128*η^10*X^22*T^4) :=
      mul_le_mul_of_nonneg_right (success.trans count) (by positivity)
    _ = (n*η^2*X^8) * (z*η^8*X^14) * (u*T)^2 * (128*L*X^20*T^2) := by ring
    _ ≤ (A*T)*(B*T)*D^2*(128*L*X^20*T^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul pack zones (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) atom 2) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

theorem branch_pick {s η p q a b : ℝ} (hη : 0 < η) (start : 3*η ≤ s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (budget : p+q ≤ 1)
    (first : a ≤ p) (second : b ≤ q) (keep : s-η < a+b) :
    (η ≤ p ∧ (s-3*η)*p ≤ a) ∨ (η ≤ q ∧ (s-3*η)*q ≤ b) := by
  by_contra! h
  have lo : 0 ≤ s-3*η := by linarith
  have ha : a ≤ (s-3*η)*p + η := by
    rcases le_total η p with e|e
    · linarith [h.1 e]
    · linarith [mul_nonneg lo hp]
  have hb : b ≤ (s-3*η)*q + η := by
    rcases le_total η q with e|e
    · linarith [h.2 e]
    · linarith [mul_nonneg lo hq]
  nlinarith [mul_le_mul_of_nonneg_left budget lo]

theorem new_atom {η X p y : ℝ}
    (he : 0 < η) (hx : 0 < X) (grow : 1 ≤ η*X)
    (chosen : η ≤ p) (light : y*X^10 ≤ 1) :
    y/p * X^9 ≤ 1 := by
  have hp := he.trans_le chosen
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc,← pow_succ]
  exact light.trans (grow.trans (mul_le_mul_of_nonneg_right chosen hx.le))

/-- p and q are the probabilities of the two disjoint product
restrictions, a and b their unnormalized successful masses. The two
counting obstructions turn any successful heavy part of size η/2
into an impossible estimate. -/
theorem amplify {s η X p q a b left right A B D L : ℝ}
    (he : 0 < η) (hx : 0 < X) (grow : 1 ≤ η*X)
    (start : 3*η ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) (budget : p+q ≤ 1)
    (first : a ≤ p) (second : b ≤ q) (total : s ≤ a+b+left+right)
    (one : η/2 ≤ left → η^4*X ≤ 8*A*D)
    (two : η/2 ≤ right → η^14*X^2 ≤ 128*A*B*L*D^2)
    (big : 8*A*D < η^4*X) (large : 128*A*B*L*D^2 < η^14*X^2) :
    ∃ w v : ℝ, ((w = p ∧ v = a) ∨ (w = q ∧ v = b)) ∧
      η ≤ w ∧ (s-3*η)*w ≤ v ∧ (∀ y : ℝ, y*X^10 ≤ 1 → y/w * X^9 ≤ 1) := by
  have x : left < η/2 := lt_of_not_ge (fun z => (not_le_of_gt big) (one z))
  have y : right < η/2 := lt_of_not_ge (fun z => (not_le_of_gt large) (two z))
  rcases branch_pick he start hp hq budget first second (by linarith) with h|h
  · exact ⟨p,a,Or.inl ⟨rfl,rfl⟩,h.1,h.2,fun _ l => new_atom he hx grow h.1 l⟩
  · exact ⟨q,b,Or.inr ⟨rfl,rfl⟩,h.1,h.2,fun _ l => new_atom he hx grow h.1 l⟩

theorem survives (s η : ℕ → ℝ) (n : ℕ)
    (start : 9/10 ≤ s 0) (step : ∀ i < n, s i - 3*η i ≤ s (i+1))
    (budget : (∑ i ∈ range n, η i) ≤ 1/500) : 3/4 ≤ s n := by
  have h : ∀ j ≤ n, s 0 - 3*(∑ i ∈ range j, η i) ≤ s j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [sum_range_succ]
      linarith [ih (by omega),step j (by omega)]
  linarith [h n le_rfl]

theorem all_retained {failure cubes narrow removed : ℝ}
    (avg : failure ≤ 8/100) (sign : 1 - cubes ≤ 2*failure)
    (safety : narrow ≤ 1/1000)
    (discard : removed ≤ 14/10000) :
    83/100 ≤ cubes - narrow - removed ∧
    9/10 * (cubes - narrow - removed) < (cubes - narrow - removed) - failure := by
  constructor <;> linarith

theorem all_blocks {q T j W p a t u A : ℝ}
    (hw : 0 ≤ W) (hj : 0 < j) (hu : 0 ≤ u) (time : 0 < T)
    (cond : u*(p*a*t) ≤ q) (scale : q*T^5 ≤ A*j^20)
    (floor : 1 ≤ (p*a*t)*W*10^12*j^6) :
    u*T^5 ≤ 10^12*A*j^26*W := by
  have h : (u*T^5)*(p*a*t) ≤ A*j^20 := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right cond (by positivity)).trans scale
  calc
    _ = u*T^5*1 := (mul_one _).symm
    _ ≤ u*T^5*((p*a*t)*W*10^12*j^6) := mul_le_mul_of_nonneg_left floor (by positivity)
    _ = (u*T^5*(p*a*t))*(W*10^12*j^6) := by ring
    _ ≤ (A*j^20)*(W*10^12*j^6) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem series (n : ℕ) :
    (∑ i ∈ range n, (1:ℝ) / ((i:ℝ)+1)^2) ≤ 2 := by
  have h : ∀ m : ℕ, (∑ i ∈ range (m+1), (1:ℝ) / ((i:ℝ)+1)^2)
      ≤ 2 - 1/((m:ℝ)+1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
      have k : (1:ℝ) / ((m:ℝ)+1+1)^2 ≤ 1/((m:ℝ)+1) - 1/((m:ℝ)+1+1) := by
        field_simp
        linarith
      linarith
  cases n with
  | zero => norm_num
  | succ n =>
    have y : (0:ℝ) ≤ 1/((n:ℝ)+1) := by positivity
    linarith [h n]

theorem polynomial_schedule (x : ℕ → ℝ) (d : ℕ) (c : ℝ)
    (pos : 0 ≤ c) (initial : c ≤ x 0)
    (next : ∀ i, (2:ℝ)^d * x i ≤ x (i+1)) (n : ℕ) :
    c*((n:ℝ)+1)^d ≤ x n := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have h : ((↑(n+1:ℕ):ℝ)+1) ≤ 2*((n:ℝ)+1) := by push_cast; linarith
    calc
      _ ≤ c*(2*((n:ℝ)+1))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d) pos
      _ = 2^d * (c*((n:ℝ)+1)^d) := by rw [mul_pow,mul_left_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by positivity)).trans (next n)

theorem acceleration {x y : ℝ} {d : ℕ} (hx : 0 < x) (hy : 0 ≤ y)
    (big : ((2:ℝ)^d)^8 ≤ x) (follow : y^8 = x^9) :
    (2:ℝ)^d * x ≤ y := by
  by_contra! h
  have v := pow_lt_pow_left₀ h hy (show 8 ≠ 0 by decide)
  rw [mul_pow,follow,show x^9 = x*x^8 by ring] at v
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ x^8))) v

section Four
variable {P B V C D : Type} [Fintype P] [Fintype B] [Fintype V]
  [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

def cross (hit : V → B → P → ℝ) (p t : P) (v : V) (b : B) :=
  hit v b p * hit v b t

omit [Fintype P] [Fintype B] in
theorem overlap_upper (q : V → ℝ) (f : V → P → ℝ)
    (pos : ∀ v, 0 ≤ q v) (law : ∑ v, q v = 1)
    (test : ∀ v p, f v p ∈ Set.Icc (0:ℝ) 1) (p t : P) : overlap q f p t ≤ 1 := by
  apply le_trans _ law.le
  apply sum_le_sum
  intro v _
  exact mul_le_of_le_one_right (pos _) ((mul_le_of_le_one_left (test v t).1 (test v p).2).trans (test v t).2)

/-- The same two P rows and the same two B rows work for the
original law on V, which may itself be a pair of outside blocks. -/
theorem four_rows (p : P → ℝ) (b : B → ℝ) (q : V → ℝ)
    (hit : V → B → P → ℝ)
    (f : P → C) (g : B → D) (F : P → Finset P) (G : B → Finset B)
    (pp : ∀ i, 0 ≤ p i) (lp : ∑ i, p i = 1)
    (pb : ∀ i, 0 ≤ b i) (lb : ∑ i, b i = 1)
    (pq : ∀ i, 0 ≤ q i) (lq : ∑ i, q i = 1)
    (pf : ∀ c, 0 < bin p f c) (bf : ∀ d, 0 < bin b g d)
    (test : ∀ v i a, hit v i a ∈ Set.Icc (0:ℝ) 1)
    {η u w : ℝ} (he : 0 < η)
    (mass : η/2 ≤ ∑ v, q v * ∑ i, b i * ∑ a, p a * hit v i a)
    (capP : ∀ a, (∑ t ∈ F a, p t) ≤ u) (capB : ∀ i, (∑ j ∈ G i, b j) ≤ w)
    (budgetP : (Fintype.card C:ℝ) * u < η^2 / 8)
    (budgetB : (Fintype.card D:ℝ) * w < η^4 / 128) :
    ∃ a t i j, f t = f a ∧ t ∉ F a ∧ g j = g i ∧ j ∉ G i ∧
      η^4/128 ≤ ∑ v, q v * ((hit v i a * hit v i t) * (hit v j a * hit v j t)) := by
  let z := fun h : V × B => q h.1 * b h.2
  let k := fun (h : V × B) a => hit h.1 h.2 a
  have zp : ∀ h, 0 ≤ z h := fun h => mul_nonneg (pq _) (pb _)
  have zl : ∑ h, z h = 1 := by
    simp only [z,Fintype.sum_prod_type,← mul_sum,lb,mul_one,lq]
  have m : η/2 ≤ ∑ h, z h * ∑ a, p a * k h a := by
    simpa only [Fintype.sum_prod_type,z,k,mul_assoc,← mul_sum] using mass
  have small : (Fintype.card C:ℝ) * u < (η/2)^2 / 2 := by linarith
  obtain ⟨a,t,hf,hF,h⟩ := select_rows p z k f F pp lp pf zp zl
    (by positivity) m capP small (overlap_upper z k zp zl (fun _ _ => test _ _ _))
  have m' : η^2/8 ≤ ∑ v, q v * ∑ i, b i * cross hit a t v i := by
    unfold overlap at h
    simp only [Fintype.sum_prod_type,z,k,mul_assoc,← mul_sum] at h
    unfold cross
    linarith
  have witness : ∀ v i, cross hit a t v i ∈ Set.Icc (0:ℝ) 1 :=
    fun v i => ⟨mul_nonneg (test _ _ _).1 (test _ _ _).1,
      (mul_le_of_le_one_left (test v i t).1 (test v i a).2).trans (test v i t).2⟩
  have tiny : (Fintype.card D:ℝ) * w < (η^2/8)^2/2 := by linarith
  obtain ⟨i,j,hg,hG,hv⟩ := select_rows b q (cross hit a t) g G pb lb bf pq lq
    (by positivity) m' capB tiny (overlap_upper q _ pq lq witness)
  refine ⟨a,t,i,j,hf,hF,hg,hG,?_⟩
  unfold overlap cross at hv
  linarith

end Four

/-- Quantitative cost of the hidden stopping index, old macro
position and fresh innovation. These are unconditional mass bounds. -/
theorem block_mass {q T j p u d A B C : ℝ}
    (ht : 0 < T) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (mass : q ≤ p*u*d) (old : p*T^2 ≤ A*j^6) (fresh : u*T^2 ≤ B*j^12)
    (index : d*T ≤ C*j^2) : q*T^5 ≤ A*B*C*j^20 := by
  calc
    _ ≤ p*u*d*T^5 := mul_le_mul_of_nonneg_right mass (by positivity)
    _ = (p*T^2)*(u*T^2)*(d*T) := by ring
    _ ≤ (A*j^6)*(B*j^12)*(C*j^2) := mul_le_mul
      (mul_le_mul old fresh (by positivity) (by positivity)) index
      (by positivity) (by positivity)
    _ = _ := by ring

theorem zone_power {a b u v x y : ℝ} :
    ((a*x-b*y)-(u*x-v*y))^2 + ((b*x+a*y)-(v*x+u*y))^2 =
      ((a-u)^2+(b-v)^2)*(x^2+y^2) := by ring

theorem terminal_step {T S u L W A B : ℝ}
    (hs : 0 < S) (ha : 0 ≤ A) (hw : 0 ≤ W)
    (link : S^2 = T) (joint : u*T^5 ≤ A*W*L)
    (count : L ≤ B*S) : u*S*T^4 ≤ A*B*W := by
  apply le_of_mul_le_mul_right _ (show 0 < T by rw [← link]; positivity)
  calc
    _ = u*T^5*S := by ring
    _ ≤ A*W*L*S := mul_le_mul_of_nonneg_right joint hs.le
    _ ≤ A*W*(B*S)*S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left count (by positivity)) hs.le
    _ = _ := by rw [← link]; ring

end RandomClock.Amplify

#print axioms RandomClock.Amplify.all_bins
#print axioms RandomClock.Amplify.same_nonneg
#print axioms RandomClock.Amplify.same_sum
#print axioms RandomClock.Amplify.same_law
#print axioms RandomClock.Amplify.repeated
#print axioms RandomClock.Amplify.pair_lower
#print axioms RandomClock.Amplify.near_mass
#print axioms RandomClock.Amplify.select_rows
#print axioms RandomClock.Amplify.double_lock
#print axioms RandomClock.Amplify.joined_cover
#print axioms RandomClock.Amplify.one_scale
#print axioms RandomClock.Amplify.two_scale
#print axioms RandomClock.Amplify.branch_pick
#print axioms RandomClock.Amplify.new_atom
#print axioms RandomClock.Amplify.amplify
#print axioms RandomClock.Amplify.survives
#print axioms RandomClock.Amplify.all_retained
#print axioms RandomClock.Amplify.all_blocks
#print axioms RandomClock.Amplify.series
#print axioms RandomClock.Amplify.polynomial_schedule
#print axioms RandomClock.Amplify.acceleration
#print axioms RandomClock.Amplify.overlap_upper
#print axioms RandomClock.Amplify.four_rows
#print axioms RandomClock.Amplify.block_mass
#print axioms RandomClock.Amplify.zone_power
#print axioms RandomClock.Amplify.terminal_step
