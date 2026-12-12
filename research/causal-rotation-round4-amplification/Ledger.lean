import Aperture

/-!
The post-bootstrap bound is conditional only on packet data: one fixed
seed, same even-length packet counts throughout, mass and geometric tests.
Nothing in this file assumes the width lower bound. See README for the
written interpretation by words of the physical loading system.
-/
namespace ClockExact
open Finset Aperture
noncomputable section
variable {M : Type} [Fintype M] {T B S P : ℕ}

structure Data (M : Type) where
  o : M
  κ : M → M → ℕ → ℕ

def starts (A : Data M) (x : M) (l : ℕ) := 0 < A.κ A.o x l
def times (A : Data M) (x y : M) (B : ℕ) :=
  (range B).filter fun a => 0 < A.κ x y a

/-- Lengths are in pairs; B=2n. The 24 blocks include all needed tests.
    The short-block mass is input from the finite potential. -/
structure Laws (A : Data M) (T B S P : ℕ) : Prop where
  big : 0 < T
  square : S^2 ≤ 4*T
  pos : 0 < S
  up : S ≤ P^5
  down : P^4 ≤ S
  late : 512 ≤ P
  time : 2*B ≤ T
  seed : A.κ A.o A.o 0 = 1
  cap : ∀ x l, starts A x l → ∀ y j, l+j ≤ 24*B → A.κ x y j ≤ 5*S
  mass : ∀ x l, starts A x l → l+B ≤ 24*B →
    T^6 ≤ 2^77*(∑ y : M, ∑ j ∈ range B, A.κ x y j)
  shift : ∀ x l, starts A x l → ∀ y a, 0 < A.κ x y a →
    ∀ z b, l+a+b ≤ 24*B → A.κ y z b ≤ A.κ x z (a+b)
  ring : ∀ x l, starts A x l → l+3*B ≤ 24*B →
    ∀ y z w b, b < B → 1 < A.κ y z b →
    ∀ i < T, RingFit (((times A x y B) ×ˢ (times A z w B)).filter
                             (fun v => v.1+v.2 = i)) S
  fan : ∀ x l, starts A x l → l+4*B ≤ 24*B →
    ∀ y z b, b < 3*B → P ≤ A.κ y z b →
    Fan (A.κ A.o x l) P (times A x y B) (fun d => A.κ A.o z (l+d+b))

variable {A : Data M}

theorem mass_scale (n v T : ℕ) (low : T ≤ 2048*n)
    (old : n^5*T ≤ 2^22*v) : T^6 ≤ 2^77*v := by
  have z := Nat.mul_le_mul_right T (Nat.pow_le_pow_left low 5)
  linarith

theorem more (L : Laws A T B S P) {x y : M} {l j : ℕ}
    (p : starts A x l) (q : 0 < A.κ x y j) (fit : l+j ≤ 24*B) :
    starts A y (l+j) :=
  q.trans_le (L.shift A.o 0 (by simp [starts,L.seed]) x l p y j (by omega))

/-- A heavy child has ≥10 S spacer lengths, an equal-length pair of
    distinct packets and, if all counts are <P, >1024 T/P lengths. -/
theorem heavy (L : Laws A T B S P) (small : 2^87 * Fintype.card M ≤ T^5)
    {x : M} {l : ℕ} (px : starts A x l) (fit : l+B ≤ 24*B) :
    ∃ y, 10*S ≤ (times A x y B).card ∧
      (∃ j < B, 1 < A.κ x y j) ∧
      ((∀ j < B, A.κ x y j < P) → 1024*T < (times A x y B).card*P) := by
  have large : ∃ y, 1024*T ≤ ∑ j ∈ range B, A.κ x y j := by
    by_contra! lower
    have h := L.mass x l px fit
    have u := sum_lt_sum_of_nonempty (f:= fun y => ∑ j ∈ range B, A.κ x y j)
      (g:=fun _ => 1024*T) (s:=univ) ⟨A.o,mem_univ _⟩ (fun y _ => lower y)
    rw [sum_const,card_univ,smul_eq_mul] at u
    linarith [Nat.mul_le_mul_right T small]
  obtain ⟨y,hy⟩ := large
  let D := times A x y B
  have tot : 1024*T ≤ ∑ j ∈ D, A.κ x y j := by
    unfold D times
    rwa [sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)]
  have cap := sum_le_card_nsmul D (A.κ x y) (5*S)
    (fun j hj => L.cap x l px y j (by
      have := mem_range.mp (mem_filter.mp hj).1
      omega))
  rw [smul_eq_mul] at cap
  have big : 10*S ≤ D.card := by
    by_contra! hn
    have a := Nat.mul_lt_mul_of_pos_right hn (show 0 < 5*S from Nat.mul_pos (by decide) L.pos)
    linarith [L.square,L.big]
  refine ⟨y,big,?_,?_⟩
  · by_contra! h
    have a := sum_le_card_nsmul (range B) (A.κ x y) 1
      (fun j hj => h j (mem_range.mp hj))
    rw [card_range,smul_eq_mul,mul_one] at a
    change 1024*T ≤ (range B).sum (A.κ x y) at hy
    linarith [L.time,L.big]
  · intro no
    have pos : D.Nonempty := card_pos.mp (show 0 < D.card by have := L.pos; omega)
    have ub := sum_lt_sum_of_nonempty (f:= A.κ x y) (g:=fun _ => P) pos
      (fun j hj => no j (mem_range.mp (mem_filter.mp hj).1))
    rw [sum_const,smul_eq_mul] at ub
    exact tot.trans_lt ub

/-- The variable-length sandwich is obligatory if both outer states
    lack a P-way alias. This is excluded by the annulus theorem. -/
theorem branch (L : Laws A T B S P) (small : 2^87 * Fintype.card M ≤ T^5)
    {x : M} {l : ℕ} (px : starts A x l) (fit : l+3*B ≤ 24*B) :
    ∃ z, ∃ b < 3*B, P ≤ A.κ x z b := by
  obtain ⟨y,_,⟨a,ha,qa⟩,wideA⟩ := heavy L small px (by omega)
  by_cases one : ∃ j < B, P ≤ A.κ x y j
  · obtain ⟨j,hj,hq⟩ := one
    exact ⟨y,j,by omega,hq⟩
  push Not at one
  have py := more L px (show 0 < A.κ x y a by omega) (by omega)
  obtain ⟨z,_,⟨b,hb,qb⟩,_⟩ := heavy L small py (by omega)
  have pz := more L py (show 0 < A.κ y z b by omega) (by omega)
  obtain ⟨w,_,_,wideC⟩ := heavy L small pz (by omega)
  by_cases three : ∃ j < B, P ≤ A.κ z w j
  · obtain ⟨j,hj,hq⟩ := three
    have q1 := L.shift y (l+a) py z b (by omega) w j (by omega)
    have q2 := L.shift x l px y a (by omega) w (b+j) (by omega)
    exact ⟨w,a+(b+j),by omega,hq.trans (q1.trans q2)⟩
  push Not at three
  exfalso
  apply ring_obstruction (times A x y B) (times A z w B)
    L.big L.square L.down (wideA one) (wideC three) _ (L.ring x l px fit y z w b hb qb)
  intro i hi j hj
  have p := mem_range.mp (mem_filter.mp hi).1
  have q := mem_range.mp (mem_filter.mp hj).1
  have := L.time
  omega

theorem multiply (L : Laws A T B S P) (small : 2^87 * Fintype.card M ≤ T^5)
    {x : M} {l : ℕ} (px : starts A x l) (fit : l+4*B ≤ 24*B) :
    ∃ z, ∃ l' ≤ l+4*B, starts A z l' ∧ A.κ A.o x l * P ≤ 2*A.κ A.o z l' := by
  obtain ⟨y,wide,⟨a,ha,hq⟩,_⟩ := heavy L small px (by omega)
  have py := more L px (show 0 < A.κ x y a by omega) (by omega)
  obtain ⟨z,b,hb,qb⟩ := branch L small py (by omega)
  have fan := L.fan x l px fit y z b hb qb
  have o0 : starts A A.o 0 := by simp [starts,L.seed]
  have non : (times A x y B).Nonempty := card_pos.mp (by have := L.pos; omega)
  have bound (d : ℕ) (hd : d ∈ times A x y B) :
      2*A.κ A.o z (l+d+b) ≤ (times A x y B).card := by
    have := mem_range.mp (mem_filter.mp hd).1
    have g := L.cap A.o 0 o0 z (l+d+b) (by omega)
    omega
  obtain ⟨d,hd,hg⟩ := fan_growth non bound fan
  have := mem_range.mp (mem_filter.mp hd).1
  have pos := Nat.mul_pos px (show 0 < P by have := L.late; omega)
  exact ⟨z,l+d+b,by omega,show 0 < A.κ A.o z (l+d+b) by omega,hg⟩

/-- End-to-end finite inference *from the displayed packet laws*. -/
theorem impossible (L : Laws A T B S P) :
    T^5 < 2^87 * Fintype.card M := by
  by_contra! small
  have loop (k : ℕ) (hk : k ≤ 6) :
      ∃ x, ∃ l ≤ 4*k*B, starts A x l ∧ P^k ≤ 2^k * A.κ A.o x l := by
    induction k with
    | zero => exact ⟨A.o,0,by simp,by simp [starts,L.seed],by simp [L.seed]⟩
    | succ k ih =>
      obtain ⟨x,l,hl,hx,hpow⟩ := ih (by omega)
      have fit : l+4*B ≤ 24*B := by nlinarith
      obtain ⟨z,j,hj,hz,hg⟩ := multiply L small hx fit
      exact ⟨z,j,by nlinarith,hz,by
        rw [pow_succ,pow_succ]
        nlinarith [Nat.mul_le_mul_right P hpow,Nat.mul_le_mul_left (2^k) hg]⟩
  obtain ⟨x,l,hl,_,last⟩ := loop 6 le_rfl
  have cap := L.cap A.o 0 (by simp [starts,L.seed]) x l (by omega)
  have lower := Nat.mul_le_mul L.up L.late
  rw [pow_succ] at last
  linarith [L.pos]

end
end ClockExact
#print axioms ClockExact.mass_scale
#print axioms ClockExact.more
#print axioms ClockExact.heavy
#print axioms ClockExact.branch
#print axioms ClockExact.multiply
#print axioms ClockExact.impossible

