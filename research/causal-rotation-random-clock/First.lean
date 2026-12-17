import Orbit

/-! Minimality on the strict-record sequence for this finite-seed
rounding scheme only. This makes no assertion about other machines. -/
noncomputable section
open Finset Real RandomClock.Exposure RandomClock.Orbit
namespace RandomClock.First

theorem orbit_add (m n : ℕ) (x y : ℤ) :
    orbit (m+n) x y = orbit n (orbit m x y).1 (orbit m x y).2 := by
  induction m generalizing x y with
  | zero => simp [orbit]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih _ _

theorem compare (q d : ℕ)
    (lt : (orbit q 1 0).2.natAbs * 5^d < 5^q * (orbit d 1 0).2.natAbs) :
    err β q < err β d := by
  have s : |Plant.sndCoeff q| < |Plant.sndCoeff d| := by
    unfold Plant.sndCoeff
    rw [abs_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 5^q),
      abs_of_pos (by positivity : (0:ℝ) < 5^d),div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs,
      mul_comm _ ((5:ℝ)^q)]
    exact_mod_cast lt
  rw [actual_error,actual_error] at s
  by_contra! bad
  have lo : 0 ≤ err β d := abs_nonneg _
  have v := mul_le_mul_of_nonneg_left bad pi_pos.le
  have hi := mul_le_mul_of_nonneg_left (half β q) pi_pos.le
  exact (not_le_of_gt s) (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos,mul_nonneg pi_pos.le lo]) (by linarith) v)

theorem exclude_band (a n d : ℕ) (hd : 0 < d) (lt : d < a)
    (check : earlier (orbit d 1 0).2.natAbs (5^d) n
      (orbit a 1 0).1 (orbit a 1 0).2 (5^a) = true)
    (q : ℕ) (h : Record β q) (stop : q < a+n) : q < a := by
  by_contra! g
  have small := earlier_spec check (q-a) (by omega)
  rw [← orbit_add,Nat.add_sub_of_le g,← pow_add,Nat.sub_add_cancel g] at small
  exact lt_asymm (h.2 d hd (by omega)) (compare d q small)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem skip_201_392 : earlier (orbit 166 1 0).2.natAbs (5^166) 192
    (orbit 201 1 0).1 (orbit 201 1 0).2 (5^201) = true := by decide +kernel

theorem skip_51_60 : earlier (orbit 44 1 0).2.natAbs (5^44) 10
    (orbit 51 1 0).1 (orbit 51 1 0).2 (5^51) = true := by decide +kernel

theorem before_786 (q : ℕ) (h : Record β q) (lt : 2*q < 786) : 2*q ≤ 400 := by
  have t := exclude_band 201 192 166 (by decide) (by decide) skip_201_392 q h (by omega)
  omega

theorem before_122 (q : ℕ) (h : Record β q) (lt : 2*q < 122) : 2*q ≤ 100 := by
  have t := exclude_band 51 10 44 (by decide) (by decide) skip_51_60 q h (by omega)
  omega

theorem record_61 : Record β 61 := by
  have scan61 : earlier (orbit 61 1 0).2.natAbs (5^61) 60 3 4 5 = true := by decide +kernel
  apply record_by_orbit 61 (by decide)
  intro d lo hi
  cases d with
  | zero => omega
  | succ d =>
    have t := earlier_spec scan61 d (by omega)
    rw [orbit,pow_succ]
    exact t

def rounded (T r : ℕ) (x : ℝ) : ℤ :=
  ⌊x⌋ + if (r:ℤ) < ⌊(T:ℝ)*(x-⌊x⌋)⌋ then 1 else 0

theorem per_write (T r : ℕ) (x : ℝ) : |(rounded T r x:ℝ)-x| ≤ 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold rounded
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem nearest (q : ℕ) (hq : 0 < q) (x : ℝ) :
    |(rounded (2*q) (q-1) x:ℝ) - x| ≤ 1/2 := by
  have p : (0:ℝ) < q := by exact_mod_cast hq
  let v := ((2*q:ℕ):ℝ)*(x-⌊x⌋)
  have eq : v = 2*(q:ℝ)*(x-⌊x⌋) := by unfold v; push_cast; rfl
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold rounded
  split
  · rename_i h
    have s : (q:ℤ) ≤ ⌊v⌋ := by change ((q-1:ℕ):ℤ) < ⌊v⌋ at h; omega
    have t := Int.le_floor.mp s
    rw [eq, Int.cast_natCast] at t
    have k : 1/2 ≤ x-⌊x⌋ := by
      apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*q by positivity)
      linarith
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · rename_i h
    have s : ⌊v⌋ < (q:ℤ) := by change ¬ ((q-1:ℕ):ℤ) < ⌊v⌋ at h; omega
    have t := Int.floor_lt.mp s
    rw [eq, Int.cast_natCast] at t
    have k : x-⌊x⌋ ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*q by positivity)
      linarith
    push_cast
    rw [abs_le]
    constructor <;> linarith

def h (T : ℕ) : ℝ := 1/(10*(T:ℝ)^2)
def noise (T : ℕ) : ℝ := 1/√(T:ℝ)
def tolerance (T : ℕ) : ℝ := noise T / T
def period (T : ℕ) : ℤ := ⌊2*(noise T + tolerance T)/h T⌋+1

def signal (T : ℕ) (u : Fin T → ℝ) (b : Bool) :=
  Plant.axis b (Plant.drive T u) / T

def summand (T : ℕ) (u : Fin T → ℝ) (b : Bool) (i : Fin T) : ℝ :=
  10*T * Plant.coeff b i * u i

def result (T : ℕ) (r : Fin T → Fin T) (u : Fin T → ℝ) (b : Bool) (ξ : ℝ) :=
  Quantizer.lift (h T) (period T)
    ((∑ i, rounded T (r i) (summand T u b i)) % period T) (signal T u b + ξ)

theorem signal_sum (T : ℕ) (ht : 0 < T) (u : Fin T → ℝ) (b : Bool) :
    signal T u b = h T * ∑ i, summand T u b i := by
  have a : Plant.axis b (Plant.drive T u) = ∑ i : Fin T, Plant.coeff b i * u i := by
    cases b
    · exact (Plant.columns T u).1
    · exact (Plant.columns T u).2
  rw [signal,a,h]
  simp only [summand,mul_assoc,← mul_sum]
  have t : (0:ℝ) < T := by exact_mod_cast ht
  field_simp

theorem mesh_units (T : ℕ) (ht : 0 < T) :
    tolerance T = h T * (10*√(T:ℝ)) := by
  have t : (0:ℝ) < T := by exact_mod_cast ht
  unfold tolerance noise h
  field_simp
  nlinarith [sq_sqrt t.le]

theorem uniform (T : ℕ) (ht : 0 < T) (r : Fin T → Fin T) (u : Fin T → ℝ)
    (b : Bool) (ξ : ℝ) (hn : |ξ| ≤ noise T) {L : ℝ}
    (bound : ∀ i, |(rounded T (r i) (summand T u b i):ℝ) - summand T u b i| ≤ L)
    (fits : T*L ≤ 10*√(T:ℝ)) :
    |result T r u b ξ - signal T u b| ≤ tolerance T := by
  have hp : 0 < h T := by unfold h; positivity
  have sep : 2*(noise T + tolerance T) < h T * (period T:ℝ) := by
    rw [period, Int.cast_add, Int.cast_one]
    exact Quantizer.strict_period hp
  have pos : 0 < h T * (period T:ℝ) :=
    lt_trans (by unfold noise tolerance; unfold noise; positivity) sep
  let m := ∑ i, rounded T (r i) (summand T u b i)
  have small : |h T * (m:ℝ) - signal T u b| ≤ tolerance T := by
    rw [signal_sum _ ht,← mul_sub,abs_mul,abs_of_pos hp,mesh_units _ ht]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold m
    rw [Int.cast_sum,← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ fits
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_card_nsmul univ
        (fun i => |(rounded T (r i) (summand T u b i):ℝ) - summand T u b i|)
        L (fun i _ => bound i)
  rw [result,Quantizer.decode (period T) m pos sep hn small]
  exact small

theorem fits_bound (T : ℕ) {L : ℝ} (cap : T*L^2 ≤ 100) :
    T*L ≤ 10*√(T:ℝ) := by
  have lo : (0:ℝ) ≤ T := Nat.cast_nonneg _
  by_contra! h'
  have m := pow_lt_pow_left₀ h' (by positivity) (show 2 ≠ 0 by decide)
  nlinarith [sq_sqrt lo,mul_le_mul_of_nonneg_left cap lo]

theorem all_seeds_before_122 (q : ℕ) (rec : Record β q) (small : 2*q < 122)
    (r : Fin (2*q) → Fin (2*q)) (u : Fin (2*q) → ℝ)
    (b : Bool) (ξ : ℝ) (hn : |ξ| ≤ noise (2*q)) :
    |result (2*q) r u b ξ - signal (2*q) u b| ≤ tolerance (2*q) := by
  apply uniform _ (Nat.mul_pos (by decide) rec.1) _ _ _ _ hn (L := 1)
  · exact fun i => per_write _ _ _
  · apply fits_bound
    rw [one_pow,mul_one]
    exact_mod_cast before_122 q rec small

theorem good_seed_before_786 (q : ℕ) (rec : Record β q) (small : 2*q < 786) :
    ∃ r : Fin (2*q) → Fin (2*q), ∀ u : Fin (2*q) → ℝ, ∀ b : Bool,
      ∀ ξ : ℝ, |ξ| ≤ noise (2*q) →
      |result (2*q) r u b ξ - signal (2*q) u b| ≤ tolerance (2*q) := by
  have qpos := rec.1
  refine ⟨fun _ => ⟨q-1,by omega⟩,?_⟩
  intro u b ξ hn
  apply uniform _ (by omega) _ _ _ _ hn (L := 1/2)
  · exact fun i => nearest q qpos _
  · apply fits_bound
    have m : (((2*q:ℕ):ℝ)) ≤ 400 := by exact_mod_cast before_786 q rec small
    linarith

def eligibility : ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, x,y,d => decide (d ≤ 1220*x.natAbs) && eligibility n (3*x-4*y) (4*x+3*y) (5*d)

theorem eligible_spec {n d : ℕ} {x y : ℤ}
    (all : eligibility n x y d = true) (i : ℕ) (hi : i < n) :
    5^i*d ≤ 1220*(orbit i x y).1.natAbs := by
  induction n generalizing d x y i with
  | zero => omega
  | succ n ih =>
    simp only [eligibility,Bool.and_eq_true,decide_eq_true_eq] at all
    cases i with
    | zero => simpa [orbit] using all.1
    | succ i =>
      have f := ih all.2 i (by omega)
      rw [orbit,pow_succ,mul_assoc]
      exact f

set_option maxRecDepth 8192 in
theorem eligible122 (i : Fin 122) : 1 ≤ |1220*coefficient i| := by
  have scan122 : eligibility 122 1 0 1 = true := by decide +kernel
  have b : (5:ℝ)^i.val ≤ 1220 * |((orbit i 1 0).1:ℝ)| := by
    have t := eligible_spec scan122 i i.isLt
    rw [mul_one] at t
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast t
  unfold coefficient
  rw [← mul_div_assoc,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1220),
    abs_of_pos (by positivity : (0:ℝ)<5^i.val),le_div_iff₀ (by positivity),one_mul]
  exact b

theorem realize (c : ℝ) (ok : 1 ≤ |c|) :
    ∃ x : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧
      (rounded 122 111 (c*x):ℝ) - c*x = -111/122 := by
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc] at ok
    refine ⟨(111/122)/c,⟨by positivity,?_⟩,?_⟩
    · exact (div_le_iff₀ (by linarith : 0<c)).mpr (by linarith)
    · rw [mul_div_cancel₀ _ (show c ≠ 0 by linarith)]
      norm_num [rounded]
  · rw [abs_of_nonpos hc] at ok
    refine ⟨(-11/122)/c,⟨div_nonneg_of_nonpos (by norm_num) hc,?_⟩,?_⟩
    · exact (div_le_iff_of_neg (by linarith : c<0)).mpr (by linarith)
    · rw [mul_div_cancel₀ _ (show c ≠ 0 by linarith)]
      norm_num [rounded]

theorem witness_122 :
    ∃ u : Fin 122 → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      tolerance 122 < |result 122 (fun _ => 111) u false 0 - signal 122 u false| := by
  let u := fun i => Classical.choose (realize _ (eligible122 i))
  have spec := fun i => Classical.choose_spec (realize _ (eligible122 i))
  refine ⟨u,fun i => (spec i).1,?_⟩
  let m := ∑ i : Fin 122, rounded 122 111 (summand 122 u false i)
  have z : |h 122 * (m:ℝ) - signal 122 u false| = h 122 * 111 := by
    rw [signal_sum _ (by decide),← mul_sub,abs_mul,abs_of_pos (by norm_num [h] : 0 < h 122)]
    unfold m
    rw [Int.cast_sum,← sum_sub_distrib]
    have s : (∑ i : Fin 122, ((rounded 122 111 (summand 122 u false i):ℝ) -
        summand 122 u false i)) = ∑ _i : Fin 122, (-111/122:ℝ) := by
      apply sum_congr rfl
      intro i _
      have g : summand 122 u false i = 1220*coefficient i*u i := by
        change 10*((122:ℕ):ℝ)*coefficient i*u i = _
        norm_num
      rw [g]
      exact (spec i).2
    rw [s]
    norm_num
  have hp : 0 < h 122 := by norm_num [h]
  have sep : 2*(noise 122 + tolerance 122) < h 122 * (period 122:ℝ) := by
    rw [period, Int.cast_add, Int.cast_one]
    exact Quantizer.strict_period hp
  have large : h 122 * 111 < noise 122 := by
    unfold h noise
    norm_num
    have rt := sq_sqrt (show (0:ℝ) ≤ 122 by norm_num)
    field_simp
    nlinarith
  have t : 0 < tolerance 122 := by unfold tolerance noise; positivity
  have decode := Quantizer.decode (h := h 122) (σ := 0) (ε := h 122*111)
    (z := signal 122 u false) (ξ := 0) (period 122) m
    (by linarith) (by linarith) (by norm_num) z.le
  change tolerance 122 < |Quantizer.lift (h 122) (period 122) (m % period 122)
    (signal 122 u false + 0) - signal 122 u false|
  rw [decode,z,mesh_units _ (by decide)]
  apply mul_lt_mul_of_pos_left _ hp
  norm_num
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 122 by norm_num)]

theorem period_786 : period 786 = 441282 := by
  have eq : 2*(noise 786+tolerance 786)/h 786 = 15740*√786 := by
    unfold noise tolerance h
    unfold noise
    push_cast
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 786 by norm_num)]
  rw [period,eq]
  have base : ⌊15740*√786⌋ = (441281:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    have m := sq_sqrt (show (0:ℝ) ≤ 786 by norm_num)
    have a := sqrt_nonneg (786:ℝ)
    constructor <;> nlinarith
  rw [base]
  rfl

theorem agrees (r : Plant.Seed) (u : Age → ℝ) (b : Bool) (ξ : ℝ) :
    result 786 (Plant.axis b r) u b ξ = Plant.output b r u ξ := by
  have eq : (∑ i, rounded 786 ((Plant.axis b r) i) (summand 786 u b i)) =
      sumUnits (Plant.axis b r) (Plant.asScalar b u) := by
    unfold sumUnits
    apply sum_congr rfl
    intro i _
    rw [Plant.rep]
    have t : summand 786 u b i = 7860*Plant.coeff b i*u i := by
      unfold summand
      norm_num
    rw [t]
    unfold rounded Exposure.round
    norm_num
    rfl
  rw [result,Plant.output,Plant.controller,period_786,eq]
  have m : h 786 = mesh := by norm_num [h,mesh]
  rw [m]
  rfl

def Loses (T : ℕ) (r : (Fin T → Fin T) × (Fin T → Fin T)) :=
  ∃ u : Fin T → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
    ∃ b : Bool, ∃ ξ : ℝ, |ξ| ≤ noise T ∧
      tolerance T < |result T (Plant.axis b r) u b ξ - signal T u b|


theorem one_axis_loss (T : ℕ) (r : Fin T → Fin T)
    (ex : ∃ u : Fin T → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
      tolerance T < |result T r u false 0 - signal T u false|) :
    ∃ s, Loses T s := by
  obtain ⟨u,legal,bad⟩ := ex
  refine ⟨(r,r),u,legal,false,0,?_,bad⟩
  rw [abs_zero]
  unfold noise
  positivity

theorem sq_failure (x y : ℝ) (fail : 1 < 786^3 * (x-y)^2) :
    tolerance 786 < |x-y| := by
  have e : 786^3 * (tolerance 786)^2 = 1 := by
    unfold tolerance noise
    push_cast
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 786 by norm_num)]
  by_contra! le
  have p := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs] at p
  linarith

theorem first_bad_seed : Record β 61 ∧ (∃ r, Loses 122 r) ∧
    ∀ q, Record β q → 2*q < 122 → ∀ r, ¬Loses (2*q) r := by
  refine ⟨record_61,one_axis_loss 122 (fun _ => 111) witness_122,?_⟩
  rintro q rec small r ⟨w,_,b,ξ,hn,bad⟩
  exact (not_le_of_gt bad) (all_seeds_before_122 q rec small _ w b ξ hn)

theorem signal_eq (u : Age → ℝ) (b : Bool) : signal 786 u b = Plant.truth b u := by
  unfold signal Plant.truth
  norm_num

theorem exposed_transfer (T : ℕ) (r : (Fin T → Fin T) × (Fin T → Fin T))
    (out sig : (Fin T → ℝ) → ℝ)
    (ans : ∀ u, result T (Plant.axis false r) u false 0 = out u)
    (truth : ∀ u, signal T u false = sig u)
    (threshold : ∀ x y : ℝ, 1 < 786^3*(x-y)^2 → tolerance T < |x-y|)
    (ex : ∃ u, (∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧ 1 < 786^3*(out u-sig u)^2) :
    Loses T r := by
  obtain ⟨u,legal,bad⟩ := ex
  refine ⟨u,legal,false,0,by rw [abs_zero]; unfold noise; positivity,?_⟩
  rw [ans,truth]
  exact threshold _ _ bad

theorem first_all_exposed : Record β 393 ∧ (∀ r, Loses 786 r) ∧
    ∀ q, Record β q → 2*q < 786 → ∃ r, ¬Loses (2*q) r := by
  refine ⟨record_393,?_,?_⟩
  · intro r
    exact exposed_transfer 786 r (fun u => Plant.output false r u 0)
      (Plant.truth false) (fun u => agrees r u false 0) (fun u => signal_eq u false)
      sq_failure (Plant.exposed r)
  · intro q rec small
    obtain ⟨r,good⟩ := good_seed_before_786 q rec small
    refine ⟨(r,r),?_⟩
    rintro ⟨u,_,b,ξ,hn,bad⟩
    have t : Plant.axis b (r,r) = r := by cases b <;> rfl
    rw [t] at bad
    exact (not_le_of_gt bad) (good _ _ _ hn)

end RandomClock.First

#print axioms RandomClock.First.orbit_add
#print axioms RandomClock.First.compare
#print axioms RandomClock.First.exclude_band
#print axioms RandomClock.First.skip_201_392
#print axioms RandomClock.First.skip_51_60
#print axioms RandomClock.First.before_786
#print axioms RandomClock.First.before_122
#print axioms RandomClock.First.record_61
#print axioms RandomClock.First.per_write
#print axioms RandomClock.First.nearest
#print axioms RandomClock.First.signal_sum
#print axioms RandomClock.First.mesh_units
#print axioms RandomClock.First.uniform
#print axioms RandomClock.First.fits_bound
#print axioms RandomClock.First.all_seeds_before_122
#print axioms RandomClock.First.good_seed_before_786
#print axioms RandomClock.First.eligible_spec
#print axioms RandomClock.First.eligible122
#print axioms RandomClock.First.realize
#print axioms RandomClock.First.witness_122
#print axioms RandomClock.First.period_786
#print axioms RandomClock.First.agrees
#print axioms RandomClock.First.one_axis_loss
#print axioms RandomClock.First.sq_failure
#print axioms RandomClock.First.first_bad_seed
#print axioms RandomClock.First.signal_eq
#print axioms RandomClock.First.exposed_transfer
#print axioms RandomClock.First.first_all_exposed
