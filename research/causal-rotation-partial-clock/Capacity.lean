import Experiment

noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Paths PhaseCost.Angles Finset

variable {M : Type} {A : Machine Input Policy M} {P : Scale} {m z : M}
variable {r t l i j : ℕ} {V : Finset ℂ} {p p' : Bool → Bool} {x y : ℂ}

def slot (d a : ℝ) : ℕ := ⌊(a+1/2)/d⌋₊

theorem slot_gap {a b d : ℝ} (hd : 0 < d) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2)
    (eq : slot d a = slot d b) : |a-b| ≤ d := by
  have ua := Nat.lt_floor_add_one ((a+1/2)/d)
  have ub := Nat.lt_floor_add_one ((b+1/2)/d)
  have la := Nat.floor_le (div_nonneg (show 0 ≤ a+1/2 by linarith [(abs_le.mp ha).1]) hd.le)
  have lb := Nat.floor_le (div_nonneg (show 0 ≤ b+1/2 by linarith [(abs_le.mp hb).1]) hd.le)
  unfold slot at eq
  rw [eq] at ua la
  have gap : |(a+1/2)/d - (b+1/2)/d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rwa [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hd, div_le_iff₀ hd,
    one_mul] at gap

theorem slot_bound (H : Setup P) {a : ℝ} (ha : |a| ≤ 1/2) :
    slot (2*P.σ) a < P.S := by
  have pos := P.positive
  have lo : 0 ≤ a+1/2 := by linarith [(abs_le.mp ha).1]
  exact (Nat.floor_lt (div_nonneg lo (by positivity : 0 ≤ 2*P.σ))).2
    ((div_lt_iff₀ (by positivity)).2 (by linarith [H.balance,(abs_le.mp ha).2]))

theorem slot_count {a d : ℝ} (hd : 0 < d) (ha : |a| ≤ 1/2) :
    slot d a < ⌊1/d⌋₊ + 1 :=
  Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith [(abs_le.mp ha).2] : a+1/2 ≤ 1) hd.le))

theorem packed (V : Finset ℂ) (f g : ℂ → ℕ) {S N : ℕ}
    (hf : ∀ x ∈ V, f x < S) (hg : ∀ x ∈ V, g x < N)
    (inj : ∀ x ∈ V, ∀ y ∈ V, f x = f y → g x = g y → x = y) :
    V.card ≤ S*N := by
  rw [← card_range S, ← card_range N, ← card_product]
  apply card_le_card_of_injOn (fun x => (f x,g x))
  · exact fun x hx => mem_product.mpr ⟨mem_range.mpr (hf _ hx), mem_range.mpr (hg _ hx)⟩
  · exact fun x hx y hy e => inj x hx y hy (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem error_small (P : Scale) : 2*P.σ^3 ≤ P.σ := by
  have h := pow_le_pow_left₀ P.positive.le P.small 2
  nlinarith [P.positive, mul_le_mul_of_nonneg_right h P.positive.le]

def view (T i : ℕ) (q : Bool) (x : ℂ) := proj q (frame T i * x)

theorem view_bound (hx : (graph P.T A).path m z l x)
    (time : 2*l < P.T) (i : ℕ) (q : Bool) : |view P.T i q x| ≤ 1/2 := by
  apply (proj_le _ _).trans
  rw [norm_mul, unit_frame, one_mul]
  exact short_bound hx time

theorem view_gap {T : ℕ} {q : Bool} {d : ℝ} (hd : 0 < d)
    (hx : |view T i q x| ≤ 1/2) (hy : |view T i q y| ≤ 1/2)
    (eq : slot d (view T i q x) = slot d (view T i q y)) :
    |proj q (frame T i * (x-y))| ≤ d := by
  rw [mul_sub, proj_sub]
  exact slot_gap hd hx hy eq

theorem both_close (H : Setup P) (test : FrameTest P A m z l i p)
    (batch : Batch (graph P.T A) P m z l V)
    (hx : x ∈ V) (hy : y ∈ V)
    (close : ∀ q, |proj q (frame P.T i * (x-y))| ≤ 2*P.σ) : x = y := by
  by_contra ne
  have e := two_small (i:=i) H fun q =>
      test x y (batch.real _ hx) (batch.real _ hy) q (close (p q))
  linarith [batch.apart _ hx _ hy ne, P.jumpSmall, P.positive]

theorem one_view (H : Setup P) (test : FrameTest P A m z l i p)
    (batch : Batch (graph P.T A) P m z l V) (time : 2*l < P.T) :
    V.card ≤ P.S * P.S := by
  let f := fun q x => slot (2*P.σ) (view P.T i q x)
  have inside (q) (x) (hx : x ∈ V) := slot_bound H (view_bound (batch.real _ hx) time i q)
  refine packed V (f true) (f false) (inside true) (inside false) ?_
  intro x hx y hy ex ey
  apply both_close H test batch hx hy
  intro q
  apply view_gap (by linarith [P.positive]) (view_bound (batch.real _ hx) time i q)
    (view_bound (batch.real _ hy) time i q)
  cases q <;> assumption

theorem crossed (H : Setup P) (test : FrameTest P A m z l i p)
    (batch : Batch (graph P.T A) P m z l V) (time : 2*l < P.T)
    (bad : ¬∀ q, p q = q) : V.card ≤ P.S := by
  push Not at bad
  obtain ⟨q, neq⟩ := bad
  let f := fun x => slot (2*P.σ) (view P.T i (p q) x)
  have inside (x) (hx : x ∈ V) := slot_bound H (view_bound (batch.real _ hx) time i (p q))
  rw [← mul_one P.S]
  refine packed V f (fun _ => 0) inside (fun _ _ => Nat.zero_lt_one) ?_
  intro x hx y hy e _
  have h := view_gap (by linarith [P.positive]) (view_bound (batch.real _ hx) time i (p q))
    (view_bound (batch.real _ hy) time i (p q)) e
  have another := test x y (batch.real _ hx) (batch.real _ hy) q h
  have qclose := another.trans (show 2*P.σ^3 ≤ 2*P.σ by linarith [error_small P, P.positive])
  apply both_close H test batch hx hy
  intro b
  have choose : b = q ∨ b = p q := by
    cases q <;> cases b <;> simp_all
  rcases choose with rfl|rfl
  · exact qclose
  · exact h

theorem frame_ratio {T i j : ℕ} (hi : i ≤ T) (hj : j ≤ T) :
    frame T j = cis (i*θ-j*θ)*frame T i := by
  unfold frame
  rw [R_as_angle, ← cis_nat, ← cis_nat, ← cis_add, Nat.cast_sub hi, Nat.cast_sub hj]
  congr 1
  ring

theorem direct_gap (H : Setup P) (test : FrameTest P A m z l i p)
    (other : FrameTest P A m z l j p') (id : ∀ q, p q = q) (id' : ∀ q, p' q = q)
    (batch : Batch (graph P.T A) P m z l V)
    (hi : 2*i < P.T) (hj : 2*j < P.T) (ne : i ≠ j)
    (hx : x ∈ V) (hy : y ∈ V) (diff : x ≠ y)
    (small : |proj true (frame P.T i * (x-y))| ≤ 2*P.σ) :
    P.σ < |Real.sin (i*θ-j*θ)| * |proj false (frame P.T i * (x-y))| := by
  let v := frame P.T i * (x-y)
  let w := cis (i*θ-j*θ)
  have lo := test x y (batch.real _ hx) (batch.real _ hy) true
  rw [id] at lo
  have close : |v.re| ≤ 2*P.σ^3 := lo small
  have far : 2*P.σ < |v.im| := by
    apply lt_of_not_ge
    intro h
    exact diff (both_close H test batch hx hy (by rintro (_|_) <;> assumption))
  have sine : 2*P.σ^3 < P.σ * |w.im| := by
    unfold w
    rw [cis_im, mul_comm P.σ]
    apply lt_of_le_of_lt _ (H.sine hi hj ne)
    rw [H.delta]
    have sq : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg P.positive.le _)
  have cs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (cis_unit _).le
  have second := other x y (batch.real _ hx) (batch.real _ hy) true
  rw [id', frame_ratio (i:=i) (by omega) (by omega : j ≤ P.T), mul_assoc] at second
  change |(w*v).re| ≤ 2*P.σ → |(w*v).re| ≤ 2*P.σ^3 at second
  rw [Complex.mul_re] at second
  have result := ClockMass.strip P.positive (error_small P) sine close cs far second
  unfold w at result
  rw [cis_im] at result
  exact result

theorem direct_cap (H : Setup P) (test : FrameTest P A m z l i p)
    (other : FrameTest P A m z l j p') (id : ∀ q, p q = q) (id' : ∀ q, p' q = q)
    (batch : Batch (graph P.T A) P m z l V) (time : 2*l < P.T)
    (hi : 2*i < P.T) (hj : 2*j < P.T) (ne : i ≠ j)
    (hr : 0 < r) (rs : r ≤ P.S) (angle : |Real.sin (i*θ-j*θ)| * r ≤ 4) :
    V.card*r ≤ 5*P.S^2 := by
  let d := (r:ℝ)*P.σ/4
  let k := ⌊1/d⌋₊+1
  have hs := P.positive
  have dpos : 0 < d := by unfold d; positivity
  have kbound : k*r ≤ 5*P.S := by
    have low := Nat.floor_le (show 0 ≤ 1/d by positivity)
    have grid : (k:ℝ)*r ≤ 5*P.S := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have h := (le_div_iff₀ dpos).1 low
      unfold d at h
      have b : (⌊1/d⌋₊:ℝ)*r ≤ 4*P.S := by
        apply le_of_mul_le_mul_right _ hs
        unfold d
        linarith [H.balance]
      linarith [show (r:ℝ) ≤ P.S by exact_mod_cast rs]
    exact_mod_cast grid
  let f := fun x => slot (2*P.σ) (view P.T i true x)
  let g := fun x => slot d (view P.T i false x)
  have count : V.card ≤ P.S * k := by
    refine packed V f g
      (fun u hu => slot_bound H (view_bound (batch.real _ hu) time i true))
      (fun u hu => slot_count dpos (view_bound (batch.real _ hu) time i false)) ?_
    intro u hu v hv fx gy
    by_contra neq
    have sx := view_gap (by positivity) (view_bound (batch.real _ hu) time i true)
      (view_bound (batch.real _ hv) time i true) fx
    have sy := view_gap dpos (view_bound (batch.real _ hu) time i false)
      (view_bound (batch.real _ hv) time i false) gy
    have bad := direct_gap H test other id id' batch hi hj ne hu hv neq sx
    apply bad.not_ge
    apply (mul_le_mul_of_nonneg_left sy (abs_nonneg _)).trans
    unfold d
    linarith [mul_le_mul_of_nonneg_right angle hs.le]
  calc
    _ ≤ P.S*k*r := Nat.mul_le_mul_right _ count
    _ = P.S * (k*r) := by ring
    _ ≤ P.S * (5*P.S) := Nat.mul_le_mul_left _ kbound
    _ = _ := by ring

theorem capacity (H : Setup P) (ok : Good P.T P.σ A) (src : Dates (graph P.T A) m r t)
    (hr : 0 < r) (rs : r ≤ P.S) (fit : 2*(t+l) < P.T) (batch : Batch (graph P.T A) P m z l V) :
    V.card*r ≤ 20*P.T ∧ (r = P.S → V.card ≤ 5*P.S) := by
  suffices bound : V.card*r ≤ 5*P.S^2 by
    constructor
    · exact bound.trans ((Nat.mul_le_mul_left 5 P.size).trans (by omega))
    · intro e
      rw [e, sq, ← mul_assoc] at bound
      exact Nat.le_of_mul_le_mul_right bound P.sPos
  by_cases single : r = 1
  · obtain ⟨_, _, p, test⟩ := have_frame ok src hr fit z
    have b := one_view H test batch (by omega)
    rw [single, sq]
    omega
  obtain ⟨D, size, valid⟩ := src
  obtain ⟨i, hi, j, hj, ne, angle⟩ := sine_near D (fun i => i*θ) (by omega)
  obtain ⟨ti, reachI⟩ := valid i hi
  obtain ⟨tj, reachJ⟩ := valid j hj
  obtain ⟨p, one⟩ := frame_test ok reachI (l:=l) (by omega) z
  obtain ⟨p', two⟩ := frame_test ok reachJ (l:=l) (by omega) z
  have cross (h : V.card ≤ P.S) : V.card*r ≤ 5*P.S^2 := by
    apply (Nat.mul_le_mul h rs).trans
    rw [sq]
    omega
  by_cases d₁ : ∀ q, p q = q
  · by_cases d₂ : ∀ q, p' q = q
    · exact direct_cap H one two d₁ d₂ batch (by omega) (by omega) (by omega) ne hr rs
        ((mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ D.card by exact_mod_cast size)
          (abs_nonneg _)).trans angle)
    · exact cross (crossed H two batch (by omega) d₂)
  · exact cross (crossed H one batch (by omega) d₁)

#print axioms slot_gap
#print axioms slot_bound
#print axioms slot_count
#print axioms packed
#print axioms error_small
#print axioms view_bound
#print axioms view_gap
#print axioms both_close
#print axioms one_view
#print axioms crossed
#print axioms frame_ratio
#print axioms direct_gap
#print axioms direct_cap
#print axioms capacity

end PhaseCost.Rotation
