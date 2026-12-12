import Assembly

/-! The two-scale argument. A thin annulus graph controls the case where
both outside lengths have small atoms. The other case uses spacers. -/
noncomputable section
open Finset
namespace RandomClock.Incidence

theorem squared_band {a D e : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hd : 0 ≤ D) (hu : D ≤ 1) (near : |a-D| ≤ 8*e) :
    |a^2-D^2| ≤ 16*e := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hd)]
  nlinarith [mul_le_mul_of_nonneg_left (show a+D ≤ 2 by linarith) (abs_nonneg (a-D))]

def Belt (σ d z x y : ℝ) :=
  |x| ≤ 1 ∧ |x^2+y^2-z| ≤ 16*σ^3 ∧ |(x-d)^2+y^2-z| ≤ 16*σ^3

theorem horizontal {σ d z x y u v : ℝ} (hp : 0 < σ)
    (sep : σ ≤ d) (a : Belt σ d z x y) (b : Belt σ d z u v) :
    |x-u| ≤ 32*σ^2 := by
  have t : |2*d*(x-u)| ≤ 64*σ^3 := by
    rw [abs_le]
    constructor <;> nlinarith only [abs_le.mp a.2.1, abs_le.mp a.2.2,
      abs_le.mp b.2.1, abs_le.mp b.2.2]
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*d)] at t
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_right sep (abs_nonneg (x-u))]

theorem vertical {σ d z x y u v : ℝ} (hp : 0 < σ) (small : σ ≤ 1/64)
    (sep : σ ≤ d) (a : Belt σ d z x y) (b : Belt σ d z u v)
    (sign : 0 ≤ y*v) :
    |y-v| ≤ 10*σ := by
  have diff := horizontal hp sep a b
  have sum : |x+u| ≤ 2 := (abs_add_le x u).trans (by linarith [a.1,b.1])
  have sq : |x^2-u^2| ≤ 64*σ^2 := by
    rw [sq_sub_sq,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left sum (abs_nonneg (x-u))]
  have hh : |y^2-v^2| ≤ 96*σ^2 := by
    have cube : σ^3 ≤ σ^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith) (sq_nonneg σ)]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp sq,abs_le.mp a.2.1,abs_le.mp b.2.1]
  have step : (y-v)^2 ≤ 96*σ^2 := by
    have m : |y-v| ≤ |y+v| := by
      by_contra! h
      have k := pow_lt_pow_left₀ h (abs_nonneg _) (show 2 ≠ 0 by decide)
      rw [sq_abs,sq_abs] at k
      nlinarith
    rw [sq_sub_sq,abs_mul] at hh
    have k := mul_le_mul_of_nonneg_right m (abs_nonneg (y-v))
    rw [← pow_two, sq_abs] at k
    exact k.trans hh
  by_contra! big
  have h := pow_lt_pow_left₀ big (show 0 ≤ 10*σ by positivity) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h
  nlinarith [sq_nonneg σ]

theorem half_count {A : Type} (P : Finset A) (x y : A → ℝ) {σ d z : ℝ}
    (hp : 0 < σ) (small : σ ≤ 1/64) (sep : σ ≤ d)
    (band : ∀ a ∈ P, Belt σ d z (x a) (y a))
    (sign : ∀ a ∈ P, ∀ b ∈ P, 0 ≤ y a*y b)
    (dist : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      σ^2 < (x a-x b)^2 + (y a-y b)^2) : P.card ≤ 41 := by
  by_cases h : P.Nonempty
  · obtain ⟨o,ho⟩ := h
    let f (a : A) := y a - y o + 10*σ
    let code (a : A) := ⌊f a / (σ/2)⌋₊
    have t : ∀ a ∈ P, 0 ≤ f a ∧ f a ≤ 20*σ := by
      intro a ha
      have m := abs_le.mp (vertical hp small sep (band a ha) (band o ho) (sign a ha o ho))
      unfold f
      constructor <;> linarith
    have bound : P.card ≤ (range 41).card := by
      apply card_le_card_of_injOn code
      · intro a ha
        have m : f a / (σ/2) ≤ (40:ℝ) :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [(t a ha).2])
        have v := Nat.floor_mono m
        norm_num at v
        exact mem_range.mpr (Nat.lt_succ_of_le v)
      · intro a ha b hb eq
        have hy := Geometry.same_nat_bin (w := σ/2) (by positivity)
          (t a ha).1 (t b hb).1 eq
        unfold f at hy
        rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at hy
        have hx := horizontal hp sep (band a ha) (band b hb)
        have hx' : |x a-x b| ≤ σ/2 := hx.trans (by nlinarith)
        have tx := pow_le_pow_left₀ (abs_nonneg _) hx' 2
        have ty := pow_le_pow_left₀ (abs_nonneg _) hy 2
        rw [sq_abs] at tx ty
        by_contra ne
        nlinarith [dist a ha b hb ne,sq_nonneg σ]
    simpa using bound
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem codegree {A : Type} (P : Finset A) (x y : A → ℝ) {σ d z : ℝ}
    (hp : 0 < σ) (small : σ ≤ 1/64) (sep : σ ≤ d)
    (band : ∀ a ∈ P, Belt σ d z (x a) (y a))
    (dist : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      σ^2 < (x a-x b)^2 + (y a-y b)^2) : P.card ≤ 82 := by
  have h := half_count (P.filter (fun a => 0 ≤ y a)) x y hp small sep
    (fun a ha => band a (mem_filter.mp ha).1)
    (fun _ ha _ hb => mul_nonneg (mem_filter.mp ha).2 (mem_filter.mp hb).2)
    (fun a ha b hb => dist a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  have g := half_count (P.filter (fun a => ¬0 ≤ y a)) x y hp small sep
    (fun a ha => band a (mem_filter.mp ha).1)
    (fun _ ha _ hb => mul_nonneg_of_nonpos_of_nonpos
      (not_le.mp (mem_filter.mp ha).2).le (not_le.mp (mem_filter.mp hb).2).le)
    (fun a ha b hb => dist a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  have t := card_filter_add_card_filter_not (s := P) (fun a => 0 ≤ y a)
  omega

section Dense
variable {A : Type} [Fintype A] [DecidableEq A]

def adj (N : A → Finset A) (x y : A) : ℝ := if y ∈ N x then 1 else 0

theorem overlap (N : A → Finset A) (i j : A) :
    (∑ y, adj N i y * adj N j y) = ((N i ∩ N j).card:ℝ) := by
  have a : (∑ y, adj N i y * adj N j y) =
      ∑ y, if y ∈ N i ∩ N j then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro y _
    by_cases s : y ∈ N i <;> by_cases t : y ∈ N j <;> simp [adj,s,t]
  rw [a,← sum_filter]
  have eq : univ.filter (fun y => y ∈ N i ∩ N j) = N i ∩ N j := by ext; simp
  rw [eq]
  simp

theorem count_edges (N : A → Finset A) (near : ∀ i j, i ≠ j → (N i ∩ N j).card ≤ 82) :
    (∑ y, ∑ i, adj N i y)^2 ≤ 83*(Fintype.card A:ℝ)^3 := by
  let n : ℝ := Fintype.card A
  have one : ∀ i, (∑ j, ∑ y, adj N i y * adj N j y) ≤ 83*n := by
    intro i
    calc
      _ ≤ ∑ j, (82 + if j = i then n else 0) := by
        apply sum_le_sum
        intro j _
        rw [overlap]
        split
        · rename_i eq
          subst j
          rw [inter_self]
          have h : ((N i).card:ℝ) ≤ n := by unfold n; exact_mod_cast card_le_univ (N i)
          linarith
        · rename_i ne
          rw [add_zero]
          exact_mod_cast near i j (Ne.symm ne)
      _ = 83*n := by rw [sum_add_distrib]; simp [n]; ring
  have sq : (∑ y, (∑ i, adj N i y)^2) ≤ 83*n^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ y, adj N i y * adj N j y := by
        simp only [pow_two,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ ∑ _i : A, (83*n) := sum_le_sum (fun i _ => one i)
      _ = 83*n^2 := by simp [n]; ring
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun y => ∑ i, adj N i y)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  have a := h.trans (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (Fintype.card A)))
  simpa only [n,show (Fintype.card A:ℝ)*(83*(Fintype.card A:ℝ)^2) =
    83*(Fintype.card A:ℝ)^3 by ring] using a

theorem assigned_edges {B : Type} (P : Finset B)
    (N : A → Finset A) (left right : B → A)
    (land : ∀ v ∈ P, right v ∈ N (left v))
    (mult : ∀ i j, (P.filter (fun v => left v = i ∧ right v = j)).card ≤ 49) :
    (P.card:ℝ) ≤ 49 * ∑ y, ∑ i, adj N i y := by
  calc
    _ = ∑ j, ∑ i, ∑ _v ∈ (P.filter fun v => right v = j).filter
        (fun v => left v = i), (1:ℝ) := by
      simp only [sum_fiberwise]
      simp
    _ ≤ _ := by
      simp only [mul_sum]
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro i _
      rw [filter_filter]
      by_cases h : j ∈ N i
      · simp only [adj,ite_eq_left h,mul_one,sum_const,nsmul_eq_mul]
        have m := mult i j
        simp only [and_comm (a := right _ = j)]
        exact_mod_cast m
      · have e : (P.filter fun v => right v = j ∧ left v = i) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro v hv
          obtain ⟨hx,hy,hz⟩ := mem_filter.mp hv
          have t := land v hx
          rw [hy,hz] at t
          exact h t
        simp [e,adj,h]

theorem fixed_total {B : Type} (P : Finset B)
    (N : A → Finset A) (left right : B → A)
    (land : ∀ v ∈ P, right v ∈ N (left v))
    (mult : ∀ i j, (P.filter (fun v => left v = i ∧ right v = j)).card ≤ 49)
    {σ : ℝ} (hp : 0 < σ) (small : σ ≤ 1/64)
    (frame : ∀ i j, i ≠ j → ∃ x y : A → ℝ, ∃ d z : ℝ, σ ≤ d ∧
      (∀ a ∈ N i ∩ N j, Belt σ d z (x a) (y a)) ∧
      (∀ a ∈ N i ∩ N j, ∀ b ∈ N i ∩ N j, a ≠ b →
        σ^2 < (x a-x b)^2 + (y a-y b)^2)) :
    (P.card:ℝ)^2 ≤ 49^2 * 83 * (Fintype.card A:ℝ)^3 := by
  have edge := count_edges N (by
    intro i j ne
    obtain ⟨x,y,d,z,h,g,p⟩ := frame i j ne
    exact codegree _ x y hp small h g p)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (assigned_edges P N left right land mult) 2
  rw [mul_pow] at h
  exact h.trans ((mul_le_mul_of_nonneg_left edge (show 0 ≤ (49:ℝ)^2 by norm_num)).trans
    (by rw [mul_assoc]))

end Dense

section Probability
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq J]

theorem pair_atom (p : A → ℝ) (q : B → ℝ) (f : A → J) (g : B → J)
    (s t : J) :
    (∑ v : A × B with (f v.1,g v.2) = (s,t), p v.1 * q v.2) =
      (∑ a with f a = s, p a) * (∑ b with g b = t, q b) := by
  simp only [sum_filter, Fintype.sum_prod_type, Prod.mk.injEq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases x : f a = s <;> by_cases y : g b = t <;> simp [x,y]

theorem light_support (p : A → ℝ) (q : B → ℝ) (f : A → J) (g : B → J)
    (good : Finset (A × B)) (P : Finset (J × J))
    (land : ∀ v ∈ good, (f v.1,g v.2) ∈ P)
    {u : ℝ} (hu : 0 ≤ u) (pos : ∀ a, 0 ≤ p a) (pos' : ∀ b, 0 ≤ q b)
    (lt : ∀ s, (∑ a with f a = s, p a) ≤ u)
    (lt' : ∀ t, (∑ b with g b = t, q b) ≤ u) :
    (∑ v ∈ good, p v.1 * q v.2) ≤ (P.card:ℝ) * u^2 := by
  rw [← sum_fiberwise_of_maps_to (g := fun v : A × B => (f v.1,g v.2)) land]
  have h : ∀ z ∈ P,
      (∑ v ∈ good with (f v.1,g v.2) = z, p v.1 * q v.2) ≤ u^2 := by
    rintro ⟨s,t⟩ _
    calc
      _ ≤ ∑ v : A × B with (f v.1,g v.2) = (s,t), p v.1 * q v.2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ (subset_univ _)
        · exact fun v _ _ => mul_nonneg (pos _) (pos' _)
      _ ≤ _ := by
        rw [pair_atom, pow_two]
        exact mul_le_mul (lt s) (lt' t) (sum_nonneg (fun _ _ => pos' _)) hu
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul P _ (u^2) h

theorem select_pair (p score : A → ℝ) (rare : Finset A)
    (pos : ∀ a, 0 ≤ p a) (law : ∑ a, p a = 1)
    (small : ∑ a ∈ rare, p a ≤ 1/100) (upper : ∀ a, score a ≤ 1)
    (lower : 1/25 ≤ ∑ a, p a*score a) :
    ∃ a ∉ rare, 1/50 ≤ score a := by
  by_contra! h
  have g := Collision.split_mass p score rare pos law (by norm_num : (0:ℝ) ≤ 1/50)
    small upper (fun a ha => (h a ha).le)
  linarith

end Probability

theorem diffuse_exponent {K X B u n p : ℝ} (hx : 0 < X) (hk : 0 ≤ K)
    (hu : 0 ≤ u) (count : n ≤ K * X^35) (light : u*X^18 ≤ B)
    (bound : p ≤ n*u^2) (large : 50*K*B^2 < X) : p < 1/50 := by
  have h : p*X ≤ K*B^2 := by
    calc
      _ ≤ n*u^2 * X := mul_le_mul_of_nonneg_right bound hx.le
      _ ≤ K * X^35 * u^2 * X := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right count (sq_nonneg u)) hx.le
      _ = K * (u*X^18)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) light 2) hk
  exact lt_of_mul_lt_mul_right (by linarith : p*X < 1/50 * X) hx.le

theorem six_branches {X p B : ℝ} (hp : 0 ≤ p) (h : p*X^2 ≤ B) :
    p^6*X^10*X^2 ≤ B^6 := by
  convert pow_le_pow_left₀ (by positivity) h 6 using 1
  ring

theorem mixed_atom {q T k K W N A B U r b : ℝ}
    (ht : 0 < T) (hk : 0 < k) (hK : 0 < K)
    (hw : 0 ≤ W) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : 0 < U) (hr : 0 < r) (normal : U^2*k^2 = T)
    (micro : q*T^5 ≤ A*W*k^3*N) (pack : N * min r U ≤ B*U^2)
    (width : W*K ≤ b*T^4) : q*K*min r U ≤ A*B*b*k := by
  apply le_of_mul_le_mul_right _ (show 0 < T^5 by positivity)
  calc
    _ = (q*T^5)*(K*min r U) := by ring
    _ ≤ (A*W*k^3*N)*(K*min r U) :=
      mul_le_mul_of_nonneg_right micro (by positivity)
    _ = (A*W*k^3*K)*(N*min r U) := by ring
    _ ≤ (A*W*k^3*K)*(B*U^2) :=
      mul_le_mul_of_nonneg_left pack (by positivity)
    _ = (A*B*T*k)*(W*K) := by rw [← normal]; ring
    _ ≤ (A*B*T*k)*(b*T^4) :=
      mul_le_mul_of_nonneg_left width (by positivity)
    _ = _ := by ring

theorem long_step {p K r U S c : ℝ}
    (hp : 0 ≤ p) (atom : p*K*min r U ≤ c)
    (prev : S ≤ K*r) (scale : S ≤ K*U) : p*S ≤ c := by
  rcases le_total r U with a|b
  · rw [min_eq_left a] at atom
    nlinarith
  · rw [min_eq_right b] at atom
    nlinarith

theorem family_survival {failure cubes narrow removed : ℝ}
    (avg : failure ≤ 8/100) (sign : 1 - cubes ≤ 8*failure)
    (safety : narrow ≤ 1/1000)
    (discard : removed ≤ 2*8*(4/100000 + 3/10000)) :
    35/100 ≤ cubes - narrow - removed ∧
    3/4 * (cubes - narrow - removed) < (cubes - narrow - removed) - failure := by
  constructor <;> linarith

end RandomClock.Incidence

#print axioms RandomClock.Incidence.squared_band
#print axioms RandomClock.Incidence.horizontal
#print axioms RandomClock.Incidence.vertical
#print axioms RandomClock.Incidence.half_count
#print axioms RandomClock.Incidence.codegree
#print axioms RandomClock.Incidence.overlap
#print axioms RandomClock.Incidence.count_edges
#print axioms RandomClock.Incidence.assigned_edges
#print axioms RandomClock.Incidence.fixed_total
#print axioms RandomClock.Incidence.pair_atom
#print axioms RandomClock.Incidence.light_support
#print axioms RandomClock.Incidence.select_pair
#print axioms RandomClock.Incidence.diffuse_exponent
#print axioms RandomClock.Incidence.six_branches
#print axioms RandomClock.Incidence.mixed_atom
#print axioms RandomClock.Incidence.long_step
#print axioms RandomClock.Incidence.family_survival
