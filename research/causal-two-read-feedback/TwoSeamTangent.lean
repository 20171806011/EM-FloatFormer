import TwoSlotsNear

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LinearTolls

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def wallShift (f : ℝ → ℝ) (z : ℕ → ℝ) (n i : ℕ) :=
  ripple (f (z i))-bottom true n i

def slotShift (q : ℕ → ℝ) (n i : ℕ) := q i-knot true n i

def leftSlope (n i : ℕ) (e u : ℕ → ℝ) :=
  swing n i*u i+n*u (i+1)-(n+swing n i)*e i

def rightSlope (n i : ℕ) (e u : ℕ → ℝ) :=
  (n+swing n i)*e (i+1)-n*u i-swing n i*u (i+1)

def shiftSquare (x : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  ((x-u i)^2+(x-u (i+1))^2)/2

theorem shift_square_pos (x : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    0≤shiftSquare x u i := by unfold shiftSquare;positivity

theorem left_linear (hn : 0<n) (i : ℕ) (q z : ℕ → ℝ) (f : ℝ → ℝ) :
    linkPay q i (ripple (f (z i)))=floorCost true n+
      2/denom true n*leftSlope n i (wallShift f z n) (slotShift q n)+
      shiftSquare (wallShift f z n i) (slotShift q n) i := by
  rw [←corner_radius true hn i]
  simp only [linkPay,lens,leftSlope,shiftSquare,wallShift,slotShift]
  rw [knot_next]
  simp only [knot,bottom,
    halfWidth,halfShift,vertical,horizontal,ite_true,div_eq_mul_inv]
  ring

theorem right_linear (hn : 0<n) (i : ℕ) (q z : ℕ → ℝ) (f : ℝ → ℝ) :
    linkPay q i (ripple (f (z (i+1))))=floorCost true n+
      2/denom true n*rightSlope n i (wallShift f z n) (slotShift q n)+
      shiftSquare (wallShift f z n (i+1)) (slotShift q n) i := by
  rw [←corner_radius true hn i]
  simp only [linkPay,lens,rightSlope,shiftSquare,wallShift,slotShift]
  rw [knot_next]
  simp only [knot,←tile_meet,
    top,halfWidth,halfShift,vertical,horizontal,ite_true,div_eq_mul_inv]
  ring

theorem end_bottom (hn : 0<n) : bottom true n n=1 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (congrArg (bottom true n) hj).trans ((tile_meet _ _ _).symm.trans (end_top true hn hj.symm))

end LinearTolls

section SlopeLaw

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

structure slopeLaw (n : ℕ) (e u : ℕ → ℝ) (t : ℝ) : Prop where
  enough : 2≤n
  positive : 0≤t
  start : e 0=0
  stop : e n=0
  left : ∀ i,i<n → leftSlope n i e u≤t
  right : ∀ i,i<n → rightSlope n i e u≤t

def margin (n : ℕ) (σ : ℝ) := σ^2/(2*n)

theorem left_limit (hn : 0<n) {x a : ℝ}
    (hh : floorCost true n+2/denom true n*x+a≤nearFloor n σ)
    (ha : 0≤a) : x≤margin n σ := by
  have hp := denom_pos true hn
  unfold nearFloor at hh
  have hu : 2/denom true n*x≤σ^2/(n*denom true n) := by linarith only [hh,ha]
  unfold margin
  field_simp at hu ⊢
  linarith only [hu]

theorem slope_required (hf : dial f) (hn : 2≤n)
    (hc : cutChain f G q z n (nearFloor n σ)) :
    slopeLaw n (wallShift f z n) (slotShift q n) (margin n σ) := by
  have hv : 0<n := by omega
  refine ⟨hn,by unfold margin;positivity,?_,?_,fun i hi => ?_,fun i hi => ?_⟩
  · norm_num [wallShift,hc.origin,hf.2.2.1,ripple,start_bottom]
  · norm_num [wallShift,hc.limit,hf.2.2.2,ripple,end_bottom hv]
  · have hh := hc.enters i hi
    rw [left_linear hv i q z f] at hh
    exact left_limit hv hh (shift_square_pos _ _ _)
  have hh := hc.exits i hi
  rw [right_linear hv i q z f] at hh
  exact left_limit hv hh (shift_square_pos _ _ _)

end SlopeLaw

section MomentSlope

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def momentSlope (n i : ℕ) (e u : ℕ → ℝ) :=
  ((n:ℝ)-tension true n i)*e i+tension true n i*u i

def roomWeight (n i : ℕ) := (n:ℝ)-tension true n i

theorem room_positive (hi : i≤n) : 0≤roomWeight n i :=
  sub_nonneg.mpr (tension_band true hi).2

theorem room_step (n i : ℕ) :
    roomWeight n i+roomWeight n (i+1)=(n:ℝ)+swing n i := by
  have h := tension_pair true n i
  simp only [horizontal,ite_true] at h
  unfold roomWeight
  linarith only [h]

theorem swing_positive (hi : i<n) : 0<(n:ℝ)+swing n i := by
  have h := vertical_positive true hi
  simp only [vertical,horizontal,ite_true] at h
  linarith only [h]

theorem moment_delta (n i : ℕ) (e u : ℕ → ℝ) :
    (n+swing n i)*(momentSlope n (i+1) e u-momentSlope n i e u)=
      roomWeight n i*leftSlope n i e u+roomWeight n (i+1)*rightSlope n i e u := by
  have h := tension_pair true n i
  simp only [horizontal,ite_true] at h
  have he : tension true n (i+1)=n-swing n i-tension true n i := by linarith only [h]
  unfold momentSlope leftSlope rightSlope roomWeight
  rw [he]
  ring

theorem moment_limit (h : slopeLaw n e u t) (hi : i<n) :
    momentSlope n (i+1) e u≤momentSlope n i e u+t := by
  have hh := add_le_add (mul_le_mul_of_nonneg_left (h.left i hi) (room_positive hi.le))
    (mul_le_mul_of_nonneg_left (h.right i hi) (room_positive (show i+1≤n from hi)))
  rw [←moment_delta,←add_mul,room_step] at hh
  exact sub_le_iff_le_add'.mp ((mul_le_mul_iff_right₀ (swing_positive hi)).mp hh)

theorem moment_bridge (h : slopeLaw n e u t) (hi : i≤k) (hk : k≤n) :
    momentSlope n k e u≤momentSlope n i e u+(k-i:ℝ)*t := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero hi];simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|hh
    · simp
    rw [Nat.cast_succ]
    linarith only [moment_limit h hk,ih (Nat.le_of_lt_succ hh) (by omega)]

theorem moment_window (h : slopeLaw n e u t) (hi : i≤n) :
    -((n:ℝ)-i)*t≤momentSlope n i e u ∧ momentSlope n i e u≤ i*t := by
  have hh := moment_bridge h (Nat.zero_le _) hi
  have ht := moment_bridge h hi le_rfl
  have h₁ : momentSlope n 0 e u=0 := by simp [momentSlope,tension_start,h.start]
  have h₂ : momentSlope n n e u=0 := by simp [momentSlope,tension_end,h.stop]
  rw [Nat.cast_zero,h₁] at hh
  constructor <;> linarith only [hh,ht,h₂]

theorem moment_value (h : slopeLaw n e u t) (hi : i≤n) :
    |momentSlope n i e u|≤n*t := by
  have hv : (i:ℝ)≤n := by exact_mod_cast hi
  apply abs_le.mpr
  constructor <;> linarith only [moment_window h hi,mul_le_mul_of_nonneg_right hv h.positive,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) h.positive]

end MomentSlope

section OddLead

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

theorem room_odd (ho : n%2=1) (hi : i≤n) : 1≤roomWeight n i := by
  rcases (Nat.eq_zero_or_pos i) with rfl|hp
  · rw [roomWeight,tension_start,sub_zero]
    exact_mod_cast (by omega : 1≤n)
  rcases hi.eq_or_lt with rfl|ht
  · rw [roomWeight,tension_end,sub_zero]
    exact_mod_cast (by omega : 1≤ i)
  exact tension_margin ho hp ht

theorem moment_spent (n i : ℕ) (e u : ℕ → ℝ) (t : ℝ) :
    roomWeight n i*(t-leftSlope n i e u)+roomWeight n (i+1)*(t-rightSlope n i e u)=
      (n+swing n i)*(t-(momentSlope n (i+1) e u-momentSlope n i e u)) := by
  conv_rhs => rw [mul_sub,moment_delta]
  have hv := congrArg (fun z : ℝ => z*t) (room_step n i)
  linarith only [hv]

def relativeDrift (e u : ℕ → ℝ) (i : ℕ) := u i-e i

theorem odd_alternates (h : slopeLaw n e u t) (ho : n%2=1) (hi : i<n) :
    |relativeDrift e u i+relativeDrift e u (i+1)|≤t-(momentSlope n (i+1) e u-momentSlope n i e u) := by
  have hp := swing_positive hi
  have ht : (n+swing n i)*(relativeDrift e u i+relativeDrift e u (i+1))=
      leftSlope n i e u-rightSlope n i e u := by
    unfold relativeDrift leftSlope rightSlope;ring
  have h₁ := sub_nonneg.mpr (h.left i hi)
  have h₂ := sub_nonneg.mpr (h.right i hi)
  apply (mul_le_mul_iff_right₀ hp).mp
  conv_lhs => rw [←abs_of_pos hp,←abs_mul,ht]
  apply abs_le.mpr
  constructor <;> linarith only [moment_spent n i e u t,h₁,h₂,
    le_mul_of_one_le_left h₁ (room_odd ho hi.le),
    le_mul_of_one_le_left h₂ (room_odd ho (show i+1≤n from hi))]

def alternating (a : ℝ) (i : ℕ) := (-1:ℝ)^i*a

theorem alternating_size (a : ℝ) (i : ℕ) : |alternating a i|=|a| := by
  rw [alternating,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem alternating_next (a : ℝ) (i : ℕ) : alternating a (i+1)= -alternating a i := by
  rw [alternating,alternating,pow_succ];ring

theorem accumulated (h : slopeLaw n e u t) (ho : n%2=1) (hi : i≤n) :
    |relativeDrift e u i-alternating (u 0) i|≤ i*t-momentSlope n i e u := by
  induction i with
  | zero => simp [relativeDrift,h.start,alternating,momentSlope,tension_start]
  | succ i ih =>
    rw [alternating_next,Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (odd_alternates h ho hi),
      abs_le.mp (ih (by omega))]

end OddLead

section WaveForm

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def wallWave (n : ℕ) (a : ℝ) (i : ℕ) := -(tension true n i/n)*alternating a i

def slotWave (n : ℕ) (a : ℝ) (i : ℕ) := (roomWeight n i/n)*alternating a i

theorem wave_amplitude (hi : i≤n) (a : ℝ) :
    |wallWave n a i|≤ |a| ∧ |slotWave n a i|≤ |a| := by
  have ha := tension_band true hi
  have hb := room_positive hi
  have h₁ : tension true n i/n≤1 := div_le_one_of_le₀ ha.2 (by positivity)
  have h₂ : roomWeight n i/n≤1 := div_le_one_of_le₀
    (sub_le_self _ ha.1) (by positivity)
  rw [wallWave,slotWave,abs_mul,abs_neg,abs_mul,alternating_size,
    abs_of_nonneg (div_nonneg ha.1 (by positivity)),
    abs_of_nonneg (div_nonneg hb (by positivity))]
  exact ⟨mul_le_of_le_one_left (abs_nonneg _) h₁,mul_le_of_le_one_left (abs_nonneg _) h₂⟩

theorem leads_total (h : slopeLaw n e u t) (ho : n%2=1) (hi : i≤n) :
    |relativeDrift e u i-alternating (u 0) i|≤n*t := by
  linarith only [accumulated h ho hi,(moment_window h hi).1]

theorem wave_lead (h : slopeLaw n e u t) (ho : n%2=1) (hi : i≤n) :
    |e i-wallWave n (u 0) i|≤t+n*t := by
  have hp := h.enough
  have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ha := tension_band true hi
  have ht := leads_total h ho hi
  have hv := mul_le_mul ha.2 ht (abs_nonneg _) hn.le
  conv_lhs at hv => rw [←abs_of_nonneg ha.1,←abs_mul]
  have he : (n:ℝ)*(e i-wallWave n (u 0) i)=momentSlope n i e u-
      tension true n i*(relativeDrift e u i-alternating (u 0) i) := by
    unfold relativeDrift momentSlope wallWave
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ hn).mp
  conv_lhs => rw [←abs_of_pos hn,←abs_mul,he]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp (moment_value h hi)]

end WaveForm

section EvenShape

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

theorem even_strips (h : slopeLaw n e u t) (he : n%2=0) (hi : i<n) :
    u (i+1)-e i≤t ∧ e (i+1)-u i≤t := by
  have hv := h.enough
  have hn : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hp := mul_le_mul_of_nonneg_right hn h.positive
  have hl := h.left i hi
  have hr := h.right i hi
  simp only [leftSlope,rightSlope,swing,he,Nat.cast_zero,neg_zero,ite_self] at hl hr
  constructor <;> apply (mul_le_mul_iff_right₀ (by linarith only [hn] : 0<(n:ℝ))).mp <;>
    linarith only [hp,hl,hr]

theorem even_walls (h : slopeLaw n e u t) (he : n%2=0) (hi : i≤n) (hz : i%2=0) :
    |e i|≤t := by
  have hv := h.enough
  have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ht := moment_value h hi
  simp only [momentSlope,tension,he,hz,ite_true,sub_zero,zero_mul,add_zero] at ht
  rwa [abs_mul,abs_of_pos hn,(mul_le_mul_iff_right₀ hn)] at ht

theorem even_range (h : slopeLaw n e u t) (he : n%2=0) (hi : i≤n)
    (hs : 0≤σ) (hu : ∀ i,i≤n → |u i|≤3*σ) : |e i|≤3*σ+t := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [h.stop,abs_zero]
    linarith only [hs,h.positive]
  cases i with
  | zero => rw [h.start,abs_zero];linarith only [hs,h.positive]
  | succ i =>
    apply abs_le.mpr
    constructor <;> linarith only [(even_strips h he hi).1,
      (even_strips h he (by omega : i<n)).2,abs_le.mp (hu i (by omega)),
      abs_le.mp (hu (i+1+1) hi)]

theorem even_order (h : slopeLaw n e u t) (he : n%2=0) (hi : i+2≤n) :
    e (i+2)-e i≤2*t := by
  linarith only [(even_strips h he (by omega : i<n)).1,
    (even_strips h he (by omega : i+1<n)).2]

end EvenShape

section ShapeNeed

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def evenShape (n : ℕ) (e : ℕ → ℝ) (δ : ℝ) :=
  (∀ i,i≤n → |e i|≤δ) ∧ (∀ i,i≤n → i%2=0 → |e i|≤δ^2) ∧
  (∀ i,i+2≤n → i%2=1 → e (i+2)-e i≤δ^2)

def oddShape (n : ℕ) (e : ℕ → ℝ) (δ : ℝ) :=
  ∃ a,|a|≤δ ∧ ∀ i,i≤n → |e i-wallWave n a i|≤δ^2

def wallShape (n : ℕ) (e : ℕ → ℝ) (δ : ℝ) :=
  if n%2=0 then evenShape n e δ else oddShape n e δ

theorem margin_size (hn : 2≤n) (σ : ℝ) :
    (n:ℝ)*margin n σ=σ^2/2 ∧ margin n σ≤σ^2/2 := by
  have hh : 0<n := by omega
  have he : (n:ℝ)*margin n σ=σ^2/2 := by unfold margin;field_simp
  exact ⟨he,(le_mul_of_one_le_left (by unfold margin;positivity)
    (show (1:ℝ)≤n by exact_mod_cast hh)).trans_eq he⟩

theorem shape_needed (h : localRange n σ) (hf : dial f) (hq : linedUp q n σ)
    (hc : cutChain f G q z n (nearFloor n σ)) :
    wallShape n (wallShift f z n) (4*σ) := by
  have ht := slope_required hf h.1 hc
  have hm := margin_size h.1 σ
  have hh : ∀ i,i≤n → |slotShift q n i|≤3*σ := hq
  unfold wallShape
  split
  · rename_i he
    refine ⟨fun i hi => ?_,fun i hi hz => ?_,fun i hi _ => ?_⟩
    · nlinarith only [even_range ht he hi h.2.1.1 hh,hm.2,h.2.1.1,h.2.1.2]
    · linarith only [even_walls ht he hi hz,hm.2,sq_nonneg σ]
    linarith only [even_order ht he hi,hm.2,sq_nonneg σ]
  rename_i he
  exact ⟨_,(hh 0 (Nat.zero_le _)).trans (by linarith only [h.2.1.1]),
    fun i hi => (wave_lead ht (by omega) hi).trans
      (by linarith only [hm.1,hm.2,sq_nonneg σ])⟩

end ShapeNeed

section OddBuild

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

structure shapePlan (n : ℕ) (e u : ℕ → ℝ) (δ : ℝ) : Prop where
  walls : ∀ i,i≤n → |e i|≤2*δ
  labels : ∀ i,i≤n → |u i|≤δ
  left : ∀ i,i<n → leftSlope n i e u≤(n+swing n i)*δ^2
  right : ∀ i,i<n → rightSlope n i e u≤(n+swing n i)*δ^2

theorem zero_wave (hn : 0<n) (i : ℕ) (a : ℝ) :
    leftSlope n i (wallWave n a) (slotWave n a)=0 ∧
    rightSlope n i (wallWave n a) (slotWave n a)=0 := by
  have hh := tension_pair true n i
  simp only [horizontal,ite_true] at hh
  have ht : tension true n (i+1)=n-swing n i-tension true n i := by linarith only [hh]
  unfold leftSlope rightSlope wallWave slotWave roomWeight
  rw [ht,alternating_next]
  constructor <;> field_simp <;> ring

theorem odd_plan (hn : 0<n) (hd : δ∈Set.Icc (0:ℝ) 1) (ho : oddShape n e δ) :
    ∃ u,shapePlan n e u δ := by
  obtain ⟨a,ha,he⟩ := ho
  refine ⟨slotWave n a,fun i hi => ?_,fun i hi => (wave_amplitude hi a).2.trans ha,
    fun i hi => ?_,fun i hi => ?_⟩
  · have ht := (wave_amplitude hi a).1.trans ha
    apply abs_le.mpr
    constructor <;> nlinarith only [abs_le.mp ht,abs_le.mp (he i hi),hd.1,hd.2]
  · have hh := (zero_wave hn i a).1
    have hx := mul_le_mul_of_nonneg_left (abs_le.mp (he i hi.le)).1 (swing_positive hi).le
    unfold leftSlope at hh ⊢
    linarith only [hh,hx]
  have hh := (zero_wave hn i a).2
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp (he (i+1) hi)).2 (swing_positive hi).le
  unfold rightSlope at hh ⊢
  linarith only [hh,hx]

end OddBuild

section EvenBuild

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def evenSlot (e : ℕ → ℝ) (i : ℕ) :=
  if i%2=0 then (if i=0 then e 1 else e (i-1)) else 0

theorem even_slot_left (he : evenShape n e δ) (hi : i<n) :
    evenSlot e (i+1)-e i≤δ^2 := by
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
  · rw [evenSlot,ite_eq_right (by omega)]
    linarith only [(abs_le.mp (he.2.1 i hi.le h)).1]
  rw [evenSlot,ite_eq_left (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,sub_self]
  exact sq_nonneg _

theorem even_slot_right (he : evenShape n e δ) (hi : i<n) :
    e (i+1)-evenSlot e i≤δ^2 := by
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
  · rw [evenSlot,ite_eq_left h]
    by_cases hz : i=0
    · simp [hz,sq_nonneg δ]
    rw [ite_eq_right hz]
    have hh := he.2.2 (i-1) (by omega) (by omega)
    rwa [show i-1+2=i+1 by omega] at hh
  rw [evenSlot,ite_eq_right (by omega),sub_zero]
  exact (le_abs_self _).trans (he.2.1 (i+1) hi (by omega))

theorem even_plan (hn : 0<n) (hd : 0≤δ) (hz : n%2=0) (he : evenShape n e δ) :
    shapePlan n e (evenSlot e) δ := by
  refine ⟨fun i hi => (he.1 i hi).trans (by linarith only [hd]),fun i hi => ?_,
    fun i hi => ?_,fun i hi => ?_⟩
  · unfold evenSlot
    split
    · split
      · exact he.1 1 hn
      exact he.1 _ (by omega)
    rw [abs_zero]
    exact hd
  · simp only [leftSlope,swing,hz,Nat.cast_zero,neg_zero,ite_self,zero_mul,zero_add,add_zero]
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (even_slot_left he hi) (by positivity)
  simp only [rightSlope,swing,hz,Nat.cast_zero,neg_zero,ite_self,zero_mul,sub_zero,add_zero]
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (even_slot_right he hi) (by positivity)

theorem build_shape (hn : 0<n) (hd : δ∈Set.Icc (0:ℝ) 1) (h : wallShape n e δ) :
    ∃ u,shapePlan n e u δ := by
  unfold wallShape at h
  split at h
  · exact ⟨_,even_plan hn hd.1 (by assumption) h⟩
  exact odd_plan hn hd h

end EvenBuild

section PlanCost

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

theorem height_limit (hn : 0<n) (i : ℕ) : (n:ℝ)+swing n i≤denom true n := by
  have ht : (1:ℝ)≤n := by exact_mod_cast hn
  have hh : swing n i≤(n%2:ℕ) := by
    unfold swing
    split
    · exact le_rfl
    exact neg_le_self (by positivity)
  simp only [denom,ite_true]
  nlinarith only [ht,hh]

theorem plan_square (h : shapePlan n e u δ) (hi : i<n) (hk : k≤n) :
    shiftSquare (e k) u i≤9*δ^2 := by
  have hh (j : ℕ) (hj : j≤n) : (e k-u j)^2≤(3*δ)^2 := by
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (h.walls k hk),abs_le.mp (h.labels j hj)]
  unfold shiftSquare
  linarith only [hh i hi.le,hh (i+1) hi]

theorem plan_price (hn : 0<n) (h : shapePlan n e u δ) (hi : i<n) (hk : k≤n)
    (ht : t≤(n+swing n i)*δ^2) :
    floorCost true n+2/denom true n*t+shiftSquare (e k) u i≤floorCost true n+11*δ^2 := by
  have hp := denom_pos true hn
  have hh := ht.trans (mul_le_mul_of_nonneg_right (height_limit hn i) (sq_nonneg _))
  have he : 2/denom true n*t≤2*δ^2 := by field_simp;linarith only [hh]
  linarith only [he,plan_square h hi hk]

def orderWalls (G : Finset ℝ) (z : ℕ → ℝ) (n : ℕ) :=
  z 0=0 ∧ z n=1 ∧ (∀ i,i≤n → Listed G (z i)) ∧ ∀ i,i<n → z i<z (i+1)

theorem order_supply (hn : 0<n) (hd : δ∈Set.Icc (0:ℝ) 1)
    (hz : orderWalls G z n) (h : wallShape n (wallShift f z n) δ) :
    ∃ q,cutChain f G q z n (floorCost true n+11*δ^2) := by
  obtain ⟨u,hu⟩ := build_shape hn hd h
  let q := fun i => knot true n i+u i
  have he : slotShift q n=u := by funext i;simp [slotShift,q]
  refine ⟨q,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,fun i hi => ?_,fun i hi => ?_⟩
  · rw [left_linear hn i q z f,he]
    exact plan_price hn hu hi hi.le (hu.left i hi)
  rw [right_linear hn i q z f,he]
  exact plan_price hn hu hi (show i+1≤n from hi) (hu.right i hi)

end PlanCost

section DeformLaw

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}
variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {b : I → Bool} {online : Bool} {m : ℕ}
variable [Fintype M] [Fintype K] [Fintype L]

def seamCorridor (online : Bool) (f : ℝ → ℝ) (n m : ℕ) (δ : ℝ) :=
  ∃ G,CutsIn G ∧ routeDomain online G m ∧
    ∃ z,orderWalls G z n ∧ wallShape n (wallShift (unitLine f) z n) δ

theorem corridor_required (hw : linearAxis W f) (hb : Function.Surjective b)
    (h : localRange n σ) (hk : Fintype.card K=n+1)
    (ht : fogFits online (W ∘ axisAt b) M K L (dialPrice f (nearFloor n σ))) :
    seamCorridor online f n (Fintype.card M) (4*σ) := by
  obtain ⟨G,hg,hd,q,z,hq,hz⟩ := chain_required hw hb h hk ht
  exact ⟨G,hg,hd,z,⟨hz.origin,hz.limit,hz.walls,hz.moves⟩,
    shape_needed h (unitLine_dial hw) hq hz⟩

theorem corridor_compiler (hw : linearAxis W f) (b : I → Bool) (hn : 0<n)
    (hd : δ∈Set.Icc (0:ℝ) 1) (hk : n+1≤Fintype.card K) (hl : 2*(n+1)≤Fintype.card L)
    (hs : seamCorridor online f n (Fintype.card M) δ) :
    fogFits online (W ∘ axisAt b) M K L (dialPrice f (floorCost true n+11*δ^2)) := by
  obtain ⟨G,hg,hr,z,hz,hh⟩ := hs
  obtain ⟨q,hq⟩ := order_supply hn hd hz hh
  have hp := floor_pos true hn
  exact chain_deploy hw b hg hq (by positivity) hr hk hl

end DeformLaw

end Feedback

#print axioms Feedback.shift_square_pos
#print axioms Feedback.left_linear
#print axioms Feedback.right_linear
#print axioms Feedback.end_bottom
#print axioms Feedback.left_limit
#print axioms Feedback.slope_required
#print axioms Feedback.room_positive
#print axioms Feedback.room_step
#print axioms Feedback.swing_positive
#print axioms Feedback.moment_delta
#print axioms Feedback.moment_limit
#print axioms Feedback.moment_bridge
#print axioms Feedback.moment_window
#print axioms Feedback.moment_value
#print axioms Feedback.room_odd
#print axioms Feedback.moment_spent
#print axioms Feedback.odd_alternates
#print axioms Feedback.alternating_size
#print axioms Feedback.alternating_next
#print axioms Feedback.accumulated
#print axioms Feedback.wave_amplitude
#print axioms Feedback.leads_total
#print axioms Feedback.wave_lead
#print axioms Feedback.even_strips
#print axioms Feedback.even_walls
#print axioms Feedback.even_range
#print axioms Feedback.even_order
#print axioms Feedback.margin_size
#print axioms Feedback.shape_needed
#print axioms Feedback.zero_wave
#print axioms Feedback.odd_plan
#print axioms Feedback.even_slot_left
#print axioms Feedback.even_slot_right
#print axioms Feedback.even_plan
#print axioms Feedback.build_shape
#print axioms Feedback.height_limit
#print axioms Feedback.plan_square
#print axioms Feedback.plan_price
#print axioms Feedback.order_supply
#print axioms Feedback.corridor_required
#print axioms Feedback.corridor_compiler
