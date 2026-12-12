import Capacity
import Closure
import Mathlib.Data.Fintype.Sigma

noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Paths PhaseCost.Angles Finset

variable {M : Type} {A : Machine Input Policy M} {P : Scale} {m z : M}
variable {r t l i j T L n : ℕ} {V : Finset ℂ} {x y : ℂ}

theorem direction (k : ℕ) : coord (R^k) = RotatingLower.dir k := by
  induction k with
  | zero => simp [coord, RotatingLower.dir]
  | succ k ih =>
    rw [pow_succ', RotatingLower.dir, ← ih]
    apply Prod.ext
    · simp only [coord, RotatingLower.turn, Complex.mul_re]
      change 3/5 * (R^k).re - 4/5 * (R^k).im = _
      ring
    · simp only [coord, RotatingLower.turn, Complex.mul_im]
      change 3/5 * (R^k).im + 4/5 * (R^k).re = _
      ring

def offset (T i : ℕ) : ℕ → RotatingLower.P
  | 0 => (0,0)
  | l+1 => RotatingLower.add (offset T i l)
      (RotatingLower.part (RotatingLower.dir (T-(i+l+1))) T 0)

def site (T i l : ℕ) (x : ℂ) :=
  RotatingLower.add (coord (frame T i * x)) (offset T i l)

theorem per_letter {T i l : ℕ} (time : i+l+1 ≤ T) (u : Input) :
    frame T i * (ρ^l*contribution T u) = R^(T-(i+l+1)) * u.val / T := by
  rw [contribution]
  have e : frame T i * ρ^(l+1) = R^(T-(i+l+1)) := by
    unfold frame
    rw [cancel_frame (show l+1 ≤ T-i by omega), frame, show T-i-(l+1)=T-(i+l+1) by omega]
  rw [← e, pow_succ]
  ring

theorem site_step (time : i+l+1 ≤ T) (u : Input) (x : ℂ) :
    site T i (l+1) (x + ρ^l*contribution T u) =
    RotatingLower.add (site T i l x)
      (RotatingLower.part (RotatingLower.dir (T-(i+l+1))) T u.val) := by
  unfold site
  rw [mul_add, per_letter time u, offset, ← direction]
  apply Prod.ext <;>
    simp only [RotatingLower.add, coord, RotatingLower.part, Complex.add_re, Complex.add_im,
      Complex.div_natCast_re, Complex.div_natCast_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem single_step (h : (graph T A).path m z l x) (u : Input) :
    (graph T A).path m (A.write 0 z u) (l+1) (x + ρ^l * contribution T u) := by
  have s : (graph T A).path z (A.write 0 z u) 1 (contribution T u) :=
    ⟨[u], rfl, rfl, by simp [value]⟩
  exact (graph T A).cat h s

/-- A separated packing of maximum size exists without selecting measurable
cells. The upper bound needed here is just the single-date case. -/
theorem local_cover (H : Setup P) (ok : Good P.T P.σ A)
    (src : Dates (graph P.T A) m 1 t) (fit : 2*(t+l) < P.T) (z : M) :
    ∃ V, Batch (graph P.T A) P m z l V ∧
      ∀ x, (graph P.T A).path m z l x → ∃ v ∈ V, ‖v-x‖ ≤ P.δ := by
  classical
  let Q := fun k => ∃ V : Finset ℂ, Batch (graph P.T A) P m z l V ∧ V.card = k
  have empty : Q 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨V, hv, card⟩ := Nat.findGreatest_spec (Nat.zero_le (20*P.T)) empty
  refine ⟨V, hv, ?_⟩
  intro x hx
  by_contra! dis
  have apart (v) (mem : v ∈ V) : 2*P.σ < ‖v-x‖ := by
    apply lt_of_not_ge
    exact fun h => (dis v mem).not_ge (jump H ok src Nat.one_pos fit (hv.real v mem) hx h)
  have fresh : x ∉ V := by
    intro h
    have bad := apart x h
    rw [sub_self, norm_zero] at bad
    linarith [P.positive]
  have more : Batch (graph P.T A) P m z l (insert x V) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with e|e
      · exact e.symm ▸ hx
      · exact hv.real _ e
    · intro a ha b hb ne
      rcases mem_insert.mp ha with e|e <;> rcases mem_insert.mp hb with f|f
      · exact False.elim (ne (e.trans f.symm))
      · rw [e, norm_sub_rev]
        exact apart _ f
      · rw [f]
        exact apart _ e
      · exact hv.apart _ e _ f ne
  have ub := (capacity H ok src Nat.one_pos P.sPos fit more).1
  rw [mul_one] at ub
  have bigger := Nat.le_findGreatest (P:=Q) ub ⟨_, more, rfl⟩
  rw [card_insert_of_notMem fresh, card] at bigger
  omega

def Covers (P : Scale) (A : Machine Input Policy M) (m : M) (L : ℕ)
    (B : ℕ → M → Finset ℂ) :=
  ∀ l, l ≤ L → ∀ z, Batch (graph P.T A) P m z l (B l z) ∧
      ∀ x, (graph P.T A).path m z l x → ∃ v ∈ B l z, ‖v-x‖ ≤ P.δ

theorem choose_covers (H : Setup P) (ok : Good P.T P.σ A)
    (src : Dates (graph P.T A) m 1 t) (fit : 2*(t+L) < P.T) :
    ∃ B, Covers P A m L B := by
  classical
  have all (l) (z) : ∃ V, l ≤ L → Batch (graph P.T A) P m z l V ∧
      ∀ x, (graph P.T A).path m z l x → ∃ v ∈ V, ‖v-x‖ ≤ P.δ := by
    by_cases le : l ≤ L
    · obtain ⟨V,h⟩ := local_cover H ok src (l:=l) (by omega) z
      exact ⟨V, fun _ => h⟩
    · exact ⟨∅, fun e => False.elim (le e)⟩
  let B := fun l z => Classical.choose (all l z)
  exact ⟨B, fun l hl z => Classical.choose_spec (all l z) hl⟩

abbrev Names (B : ℕ → M → Finset ℂ) (l : ℕ) := Σ z : M, ↥(B l z)

def cloud (P : Scale) (A : Machine Input Policy M) (m : M) (i : ℕ)
    (B : ℕ → M → Finset ℂ) (l : ℕ) (v : Names B l) : Set RotatingLower.P :=
  {u | ∃ x, (graph P.T A).path m v.1 l x ∧ ‖v.2.val-x‖ ≤ P.δ ∧ site P.T i l x = u}

variable {B : ℕ → M → Finset ℂ}

theorem cloud_start (cov : Covers P A m L B) (i : ℕ) :
    ∃ v, (0,0) ∈ cloud P A m i B 0 v := by
  obtain ⟨v, hv, close⟩ := (cov 0 (Nat.zero_le _) m).2 0 ((graph P.T A).empty m)
  exact ⟨⟨m, v, hv⟩, 0, (graph P.T A).empty m, close, by
    simp [site, coord, offset, RotatingLower.add]⟩

theorem cloud_step (H : Setup P) (ok : Good P.T P.σ A) (cov : Covers P A m L B)
    (src : Dates (graph P.T A) m 1 t) (fit : 2*(t+L) < P.T) (ti : i ≤ t)
    (hl : l+1 ≤ L) :
    RotatingLower.WordStep (cloud P A m i B l) (cloud P A m i B (l+1))
      (RotatingLower.dir (P.T-(i+l+1))) P.T := by
  rintro ⟨z, c, hc⟩ u hu
  let w : Input := ⟨u, hu⟩
  let p := ρ^l * contribution P.T w
  have next := single_step ((cov l (by omega) z).1.real c hc) w
  obtain ⟨v, hv, dv⟩ := (cov (l+1) hl (A.write 0 z w)).2 _ next
  refine ⟨⟨A.write 0 z w, v, hv⟩, ?_⟩
  rintro _ ⟨x,hx,dx,rfl⟩
  refine ⟨x+p, single_step hx w, ?_, site_step (by omega : i+l+1 ≤ P.T) w x⟩
  change ‖v - (x+p)‖ ≤ P.δ
  apply jump H ok src Nat.one_pos (l:=l+1) (by omega) ((cov _ hl _).1.real _ hv) (single_step hx w)
  change ‖c-x‖ ≤ P.δ at dx
  change ‖v-(c+p)‖ ≤ P.δ at dv
  have e := norm_add_le (v-(c+p)) (c-x)
  rw [show v-(c+p)+(c-x) = v-(x+p) by ring] at e
  change ‖v - (x+p)‖ ≤ 2*P.σ
  linarith [P.jumpSmall]

theorem cloud_small (ok : Good P.T P.σ A) (hist : ∃ b, (graph P.T A).path A.start m i b)
    (fit : i+l ≤ P.T) (v : Names B l) : RotatingLower.Small (cloud P A m i B l v) (P.σ^3) := by
  obtain ⟨p, test⟩ := frame_test ok hist fit v.1
  rintro _ ⟨x,hx,cx,rfl⟩ _ ⟨y,hy,cy,rfl⟩
  have gap : ‖x-y‖ ≤ 2*P.σ := by
    have h := norm_sub_le_of_le cy cx
    rw [sub_sub_sub_cancel_left] at h
    linarith [P.jumpSmall]
  have near (q : Bool) : |proj q (frame P.T i*(x-y))| ≤ 2*P.σ^3 := by
    apply test _ _ hx hy q
    exact (proj_le _ _).trans (by rw [norm_mul, unit_frame, one_mul]; exact gap)
  have real := near true
  have imag := near false
  simp only [proj, ite_true, Bool.false_eq_true, ite_false, mul_sub, Complex.sub_re,
    Complex.sub_im] at real imag
  simp only [RotatingLower.Near, site, RotatingLower.add, coord, add_sub_add_right_eq_sub]
  exact ⟨real, imag⟩

theorem cloud_pair (H : Setup P) (ok : Good P.T P.σ A) (cov : Covers P A m L B)
    (src : Dates (graph P.T A) m 1 t) (fit : 2*(t+L) < P.T) (ti : i ≤ t)
    (hl : l+2 ≤ L) :
    RotatingLower.Step (cloud P A m i B l) (cloud P A m i B (l+2))
      (RotatingLower.block P.T) := by
  have h := cloud_step H ok cov src fit ti (l:=l) (by omega)
  have g := cloud_step H ok cov src fit ti (l:=l+1) (by omega)
  rw [show P.T-(i+l+1) = P.T-(i+(l+1)+1)+1 by omega] at h
  have p : 0 < (P.T:ℝ) := by exact_mod_cast P.pos
  exact RotatingLower.pair_step p _ h g

theorem grid_size (P : Scale) (hn : 2 ≤ n) :
    ∃ K : ℕ, 0 < K ∧ 128*(P.T:ℝ)*P.σ^3 ≤ n ∧
      512*(P.T:ℝ)*P.σ^3*K ≤ (n:ℝ)^2 ∧ (n:ℝ)^2 ≤ 1024*(P.T:ℝ)*P.σ^3*K := by
  let K := ⌊(n:ℝ)^2/(512*P.σ)⌋₊
  have pos := P.positive
  have b : (2:ℝ)^18 ≤ P.T := by exact_mod_cast P.large
  have s : P.σ ≤ 1/512 := by
    have h := mul_le_mul_of_nonneg_left b (sq_nonneg P.σ)
    nlinarith [P.unit]
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have small : 1024*P.σ ≤ (n:ℝ)^2 := by nlinarith
  have budget : 128*P.σ ≤ n := by linarith
  have low : 1 ≤ (n:ℝ)^2/(512*P.σ) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have lower : ((K:ℕ):ℝ)*(512*P.σ) ≤ (n:ℝ)^2 :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have upper : (n:ℝ)^2 < ((K:ℝ)+1)*(512*P.σ) :=
    (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  have hT : (P.T:ℝ)*P.σ^3 = P.σ := (mul_comm _ _).trans (scale_error _)
  refine ⟨K, (Nat.one_le_floor_iff _).2 low, ?_, ?_, ?_⟩
  · rw [mul_assoc, hT]; exact budget
  · rw [mul_assoc (512:ℝ), hT]; linarith
  · rw [mul_assoc (1024:ℝ), hT]; linarith

theorem potential [Fintype M] (H : Setup P) (ok : Good P.T P.σ A)
    (cov : Covers P A m (4*n) B) (src : Dates (graph P.T A) m 1 t)
    (fit : 2*(t+4*n) < P.T) (hn : 2 ≤ n) :
    n^5*P.T ≤ 2^22 * ∑ j ∈ range (2*n), Fintype.card (Names B (2*j)) := by
  obtain ⟨D, size, legal⟩ := src
  obtain ⟨i, hi⟩ := card_pos.mp size
  obtain ⟨ti, hist⟩ := legal i hi
  have src : Dates (graph P.T A) m 1 t := ⟨D,size,legal⟩
  let U := fun j => cloud P A m i B (2*j)
  have init : ∃ w, (0,0) ∈ U 0 w := cloud_start cov i
  have step (j) (hj : j < 2*n) : RotatingLower.Step (U j) (U (j+1)) (RotatingLower.block P.T) := by
    dsimp only [U]
    rw [show 2*(j+1)=2*j+2 by omega]
    exact cloud_pair H ok cov src fit ti (by omega)
  have endok (v) : RotatingLower.Small (U (2*n) v) (P.σ^3) := by
    exact cloud_small ok hist (by omega : i+2*(2*n) ≤ P.T) v
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have tpos : 0 < (P.T:ℝ) := by exact_mod_cast P.pos
  have epos := pow_pos P.positive 3
  obtain ⟨K, kpos, budget, less, more⟩ := grid_size P hn
  have block := ClockMass.block_mass U n K init step endok npos kpos tpos epos budget less
  have seq : (P.T:ℝ)^3*(P.σ^3)^2 = 1 := by
    rw [show (P.T:ℝ)^3*(P.σ^3)^2 = (P.σ^2*P.T)^3 by ring, P.unit, one_pow]
  have res := ClockMass.mass_constant more npos tpos seq block
  exact_mod_cast res

theorem sum_names [Fintype M] (B : ℕ → M → Finset ℂ) (n : ℕ) :
    (∑ j ∈ range (2*n), Fintype.card (Names B (2*j))) ≤
    ∑ z : M, ∑ l ∈ range (4*n), (B l z).card := by
  classical
  simp only [Names, Fintype.card_sigma, Fintype.card_coe]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have sub : (range (2*n)).image (2*·) ⊆ range (4*n) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  have inj : Set.InjOn (fun i => 2*i) ↑(range (2*n)) := fun _ _ _ _ e =>
    Nat.mul_left_cancel (by decide) e
  rw [← sum_image (f:=fun i => (B i z).card) inj]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem mass [Fintype M] (H : Setup P) (ok : Good P.T P.σ A)
    (width : Fintype.card M ≤ P.W) (src : Dates (graph P.T A) m r t)
    (hr : 0 < r) (hn : 2 ≤ n) (fit : 2*(t+4*n) < P.T) :
    ∃ (V : Finset M) (B : M → ℕ → Finset ℂ), V.card ≤ P.W ∧
    (∀ z ∈ V, ∀ l ∈ range (4*n), Batch (graph P.T A) P m z l (B z l)) ∧
    n^5 * P.T ≤ 2^22 * ∑ z ∈ V, ∑ l ∈ range (4*n), (B z l).card := by
  have one : Dates (graph P.T A) m 1 t := src.weaken hr le_rfl
  obtain ⟨B, cov⟩ := choose_covers H ok one fit
  refine ⟨univ, fun z l => B l z, by rwa [card_univ], ?_, ?_⟩
  · exact fun z _ l hl => (cov l (mem_range.mp hl).le z).1
  · exact (potential H ok cov one fit hn).trans (Nat.mul_le_mul_left _ (sum_names B n))

theorem local_laws [Fintype M] (H : Setup P) (ok : Good P.T P.σ A)
    (width : Fintype.card M ≤ P.W) : Local (graph P.T A) P where
  unitRot n := by change ‖ρ^n‖ = 1; rw [norm_pow, rho_unit, one_pow]
  chord := H.chord
  near := near_angles
  bounded := fun hv => short_bound hv
  jump := fun src hr time h g => jump H ok src hr time h g
  cap := fun src hr rs fit b => capacity H ok src hr rs fit b
  mass := fun src hr hn fit => mass H ok width src hr hn fit


/-- A direct statement about real-input, deterministic, one-read loading.
No packet, cap, angular, packing, count, or scheduling premise remains. -/
theorem physical_lower {q W : ℕ} (record : Record q θ)
    (feasible : Fits (task (2*q) (1/Real.sqrt (2*q))) (2*q) 1 W) :
    (2*q)^5 < 2^96 * W := by
  obtain ⟨M, hM, width, A, ok⟩ := feasible
  let _ : Fintype M := hM
  by_cases big : 2^18 ≤ 2*q
  · obtain ⟨P, H, ht, hw, hs⟩ := make_scale record big W
    have size : Fintype.card M ≤ P.W := by rw [hw]; exact width
    have valid : Good P.T P.σ A := by rw [ht, hs]; exact ok
    have result := Paths.autonomous_lower (local_laws H valid size)
    rwa [ht, hw] at result
  · have one : 1 ≤ W := (Fintype.card_pos_iff.mpr ⟨A.start⟩).trans_le width
    calc
      _ < (2^18)^5 := Nat.pow_lt_pow_left (lt_of_not_ge big) (by decide)
      _ ≤ 2^96 * 1 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ one

#print axioms physical_lower
#print axioms direction
#print axioms per_letter
#print axioms site_step
#print axioms single_step
#print axioms local_cover
#print axioms choose_covers
#print axioms cloud_start
#print axioms cloud_step
#print axioms cloud_small
#print axioms cloud_pair
#print axioms grid_size
#print axioms potential
#print axioms sum_names
#print axioms mass
#print axioms local_laws

end PhaseCost.Rotation
