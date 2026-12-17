import Geometry
import Plant
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Real
namespace RandomClock.Orbit

/-! Nearest-integer records on the actual orbit. A direct finite
pigeonhole proof yields arbitrarily large strict records. -/
def θ := arctan (4/3)
def β := θ / π
def err (x : ℝ) (i : ℕ) := |i*x - (round (i*x):ℝ)|
def Record (x : ℝ) (q : ℕ) := 0 < q ∧ ∀ d : ℕ, 0 < d → d < q → err x q < err x d

theorem phase : cos θ = 3/5 ∧ sin θ = 4/5 := by
  have h : √(1+(4/3:ℝ)^2) = 5/3 := by
    rw [show 1+(4/3:ℝ)^2 = (5/3:ℝ)^2 by norm_num,sqrt_sq (by norm_num)]
  rw [θ,cos_arctan,sin_arctan,h]
  norm_num

theorem columns (n : ℕ) :
    cos (n*θ) = Exposure.coefficient n ∧ sin (n*θ) = Plant.sndCoeff n := by
  induction n with
  | zero => norm_num [Exposure.coefficient,Plant.sndCoeff,Exposure.orbit]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,cos_add,sin_add,phase.1,phase.2,ih.1,ih.2,
        (Plant.column_step _).1,(Plant.column_step _).2]
    constructor <;> ring

theorem mod_five (n : ℕ) :
    (Exposure.orbit (n+1) 1 0).1 % 5 = 3 ∧ (Exposure.orbit (n+1) 1 0).2 % 5 = 4 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Plant.orbit_last]
    dsimp only
    omega

theorem half (x : ℝ) (d : ℕ) : err x d ≤ 1/2 := abs_sub_round _

theorem sine_error (x : ℝ) (d : ℕ) :
    |sin (d*x*π)| = sin (π*err x d) := by
  let y := (d:ℝ)*x*π-(round (d*x):ℝ)*π
  have h : |y| = π*err x d := by
    rw [show y = ((d:ℝ)*x-round (d*x))*π by unfold y; ring,abs_mul,abs_of_pos pi_pos,mul_comm]
    rfl
  have u : |sin y| = |sin (d*x*π)| := by
    unfold y
    rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  have z : |y| ≤ π := h.le.trans (mul_le_of_le_one_right pi_pos.le (by linarith [half x d]))
  rw [← u,← h,← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) z)]
  rcases le_total 0 y with a|a
  · rw [abs_of_nonneg a]
  · rw [abs_of_nonpos a,sin_neg,abs_neg]

theorem actual_error (d : ℕ) : |Plant.sndCoeff d| = sin (π*err β d) := by
  have h := sine_error β d
  rwa [β, mul_assoc,div_mul_cancel₀ _ pi_ne_zero,(columns d).2] at h

theorem no_return (d : ℕ) (hd : 0 < d) : 0 < err β d := by
  have h := actual_error d
  have z : (Exposure.orbit d 1 0).2 ≠ 0 := by
    cases d with
    | zero => omega
    | succ n => have t := (mod_five n).2; omega
  have t : Plant.sndCoeff d ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr z) (by positivity)
  have w : 0 ≤ err β d := abs_nonneg _
  by_contra! g
  rw [le_antisymm g w,mul_zero,sin_zero,abs_eq_zero] at h
  exact t h

theorem close_return (x : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ err x d < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have np := (show (0:ℝ) < 1/δ by positivity).trans hn
  let h := fun i : Fin (n+1) => Int.fract ((i.val:ℝ)*x)
  let f := fun i : Fin (n+1) => (n:ℝ)*h i
  have fp : ∀ i, 0 ≤ f i := fun _ => mul_nonneg np.le (Int.fract_nonneg _)
  have fr : ∀ i, f i < n := fun _ => mul_lt_of_lt_one_right np (Int.fract_lt_one _)
  let g := fun i => (⟨⌊f i⌋₊, (Nat.floor_lt (fp i)).mpr (fr i)⟩ : Fin n)
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (n+1), j.val < i.val ∧ g i = g j := by
    rcases lt_or_gt_of_ne ne with m|m
    · exact ⟨b,a,m,e.symm⟩
    · exact ⟨a,b,m,e⟩
  have ef : ⌊f i⌋₊ = ⌊f j⌋₊ := congrArg Fin.val eq
  have lo := Nat.floor_le (fp i)
  have lj := Nat.floor_le (fp j)
  have ui := Nat.lt_floor_add_one (f i)
  have uj := Nat.lt_floor_add_one (f j)
  rw [ef] at lo ui
  have small : |h i-h j| < δ := by
    apply lt_of_mul_lt_mul_left _ np.le
    rw [← abs_of_pos np,← abs_mul, mul_sub,abs_of_pos np]
    change |f i-f j| < _
    have tt := (div_lt_iff₀ hp).mp hn
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨i.val-j.val, by omega, ?_⟩
  let m := ⌊(i.val:ℝ)*x⌋ - ⌊(j.val:ℝ)*x⌋
  have gap : (((i.val-j.val:ℕ):ℝ)*x - (m:ℝ)) = h i-h j := by
    unfold m h Int.fract
    rw [Nat.cast_sub lt.le,Int.cast_sub]
    ring
  exact (round_le _ m).trans_lt (by rwa [gap])

theorem finite_gap (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 0 < i → i ≤ n → δ ≤ err β i := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,fun i hi h => by omega⟩
  | succ n ih =>
    obtain ⟨δ,h,m⟩ := ih
    refine ⟨min δ (err β (n+1)),lt_min h (no_return _ (by omega)),?_⟩
    intro i hp ht
    rcases eq_or_lt_of_le ht with a|b
    · rw [a]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (m i hp (by omega))

theorem unbounded (n : ℕ) : ∃ q, n < q ∧ Record β q := by
  obtain ⟨δ,h,m⟩ := finite_gap n
  have good := close_return β h
  let q := Nat.find good
  have small : 0 < q ∧ err β q < δ := Nat.find_spec good
  refine ⟨q,lt_of_not_ge (fun t => (not_le_of_gt small.2) (m q small.1 t)),small.1,?_⟩
  intro d hd lt
  exact small.2.trans_le <| le_of_not_gt (fun t => Nat.find_min good lt ⟨hd,t⟩)

theorem record_by_orbit (q : ℕ) (hq : 0 < q)
    (cmp : ∀ d : ℕ, 0 < d → d < q →
       (Exposure.orbit q 1 0).2.natAbs * 5^d < 5^q * (Exposure.orbit d 1 0).2.natAbs) :
    Record β q := by
  refine ⟨hq,?_⟩
  intro d hp hd
  have s : |Plant.sndCoeff q| < |Plant.sndCoeff d| := by
    unfold Plant.sndCoeff
    rw [abs_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 5^q),
      abs_of_pos (by positivity : (0:ℝ) < 5^d),div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs,mul_comm _ ((5:ℝ)^q)]
    exact_mod_cast cmp d hp hd
  rw [actual_error,actual_error] at s
  by_contra! bad
  have lo : 0 ≤ err β d := abs_nonneg _
  have v := mul_le_mul_of_nonneg_left bad pi_pos.le
  have hi := mul_le_mul_of_nonneg_left (half β q) pi_pos.le
  exact (not_le_of_gt s) (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos,mul_nonneg pi_pos.le lo]) (by linarith) v)

theorem record_393 : Record β 393 :=
  record_by_orbit 393 (by decide) Exposure.strict_record

theorem nearest_gap {x : ℝ} {q d : ℕ} (h : Record x q) (hd : 0 < d) (lt : d < q) :
    1 < 2*q * err x d := by
  let p := round ((d:ℝ)*x)
  let r := round ((q:ℝ)*x)
  let z : ℤ := d*r-q*p
  let E := (d:ℝ)*x-p
  let F := (q:ℝ)*x-r
  have order : (d:ℝ) < q := by exact_mod_cast lt
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have det : (z:ℝ) = q*E - d*F := by
    unfold z E F
    push_cast
    ring
  have better : |F| < |E| := h.2 _ hd lt
  have ne : z ≠ 0 := by
    intro eq
    rw [eq,Int.cast_zero] at det
    have gap := congrArg abs (show (q:ℝ)*E = d*F by linarith)
    rw [abs_mul,abs_mul,abs_of_pos (pd.trans order),abs_of_pos pd] at gap
    exact (not_lt_of_ge gap.le) ((mul_lt_mul_of_pos_left better pd).trans_le
      (mul_le_mul_of_nonneg_right order.le (abs_nonneg E)))
  have lower : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs ne
  exact Geometry.record_gap (pd.trans order) pd order better det lower

theorem sine_quarter {y : ℝ} (h : 0 ≤ y) (b : y ≤ 1/4) :
    2*√2*y ≤ sin (π*y) := by
  have c := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show π/4 ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos])
    (show 0 ≤ 1-4*y by linarith) (show 0 ≤ 4*y by positivity) (by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,sin_pi_div_four] at c
  rwa [show 4*y*(π/4)=π*y by ring,show 4*y*(√2/2)=2*√2*y by ring] at c

theorem sine_gap {x : ℝ} {q d : ℕ} (h : Record x q) (hd : 0 < d) (lt : d < q) :
    2*√2/(2*q) < |sin (d*x*π)| := by
  have a : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have pos : (0:ℝ) < 2*q := by linarith
  have lo : 1/(2*q:ℝ) < err x d := (div_lt_iff₀ pos).mpr (by
    rw [mul_comm]
    exact nearest_gap h hd lt)
  have u : (1:ℝ)/(2*q) ≤ 1/4 := (div_le_iff₀ pos).mpr (by linarith)
  have b := mul_le_mul_of_nonneg_left (half x d) pi_pos.le
  rw [sine_error,div_eq_mul_one_div]
  apply (sine_quarter (by positivity) u).trans_lt
  exact sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_pos,mul_nonneg pi_pos.le (show 0 ≤ (1:ℝ)/(2*q) by positivity)])
    (by linarith) (mul_lt_mul_of_pos_left lo pi_pos)

theorem sine_orbit {q d : ℕ} (h : Record β q) (hd : 0 < d) (lt : d < q) :
    2*√2/(2*q) < |sin (d*θ)| := by
  have u := sine_gap h hd lt
  rwa [β,mul_assoc,div_mul_cancel₀ _ pi_ne_zero] at u

def rot (t x y : ℝ) := (cos t*x-sin t*y, sin t*x+cos t*y)
def norm2 (v : ℝ × ℝ) := v.1^2+v.2^2

theorem distance (a b x y : ℝ) :
    norm2 (rot a x y - rot b x y) =
      ((cos (a-b)-1)^2 + sin (a-b)^2)*(x^2+y^2) := by
  have h : (cos a-cos b)^2+(sin a-sin b)^2 = (cos (a-b)-1)^2+sin (a-b)^2 := by
    have m := sin_sq_add_cos_sq (a-b)
    rw [cos_sub] at m ⊢
    nlinarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,m]
  rw [← h]
  simp only [rot,norm2,Prod.fst_sub,Prod.snd_sub]
  ring

theorem chord_gap {q d : ℕ} (h : Record β q) (hd : 0 < d) (lt : d < q)
    (a x y : ℝ) (ne : 0 < x^2+y^2) :
    (2*√2/(2*q))^2 * (x^2+y^2) <
      norm2 (rot (a+d*θ) x y - rot a x y) := by
  rw [distance,add_sub_cancel_left]
  apply mul_lt_mul_of_pos_right _ ne
  have v := pow_lt_pow_left₀ (sine_orbit h hd lt)
    (show 0 ≤ 2*√2/(2*q:ℝ) by positivity) (show 2 ≠ 0 by decide)
  rw [sq_abs] at v
  linarith only [v,sq_nonneg (cos (d*θ)-1)]

/-- A local inverse. The return values are two ordinary legal scalars. -/
theorem pair_inputs (a b c d x y : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (det : a*d-b*c = -4/5)
    (hx : |x| ≤ 1/8) (hy : |y| ≤ 1/8) :
    ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      a*(s-1/2)+c*(t-1/2) = x ∧ b*(s-1/2)+d*(t-1/2) = y := by
  have small : ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ 1/8 → |v*w| ≤ 1/8 := by
    intro v w h h'
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans h'
  have u := abs_le.mp (small _ _ hd hx)
  have v := abs_le.mp (small _ _ hc hy)
  have g := abs_le.mp (small _ _ ha hy)
  have f := abs_le.mp (small _ _ hb hx)
  refine ⟨1/2-(5/4)*(d*x-c*y),1/2-(5/4)*(a*y-b*x),?_,?_,?_,?_⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith only [congrArg (fun e : ℝ => e*x) det]
  · linarith only [congrArg (fun e : ℝ => e*y) det]

theorem legal_increments (a x y : ℝ) (hx : |x| ≤ 1/8) (hy : |y| ≤ 1/8) :
    ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      cos a*(s-1/2)+cos (a-θ)*(t-1/2) = x ∧
      sin a*(s-1/2)+sin (a-θ)*(t-1/2) = y := by
  apply pair_inputs _ _ _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)
    (abs_cos_le_one _) (abs_sin_le_one _) _ hx hy
  rw [show cos a * sin (a-θ) - sin a * cos (a-θ) =
      sin ((a-θ)-a) by rw [sin_sub (a-θ) a]; ring,
      show a-θ-a = -θ by ring,sin_neg,phase.2]
  ring

def turn (t : ℝ) (v : ℝ × ℝ) := rot t v.1 v.2

theorem turn_zero (v : ℝ × ℝ) : turn 0 v = v := by simp [turn,rot]

theorem zero_vec (t : ℝ) : turn t 0 = 0 := by simp [turn,rot]

theorem turn_sum (t : ℝ) (v w : ℝ × ℝ) :
    turn t (v+w) = turn t v + turn t w := by
  simp only [turn,rot,Prod.fst_add,Prod.snd_add]
  ext <;> simp <;> ring

theorem turn_diff (t : ℝ) (v w : ℝ × ℝ) :
    turn t (v-w) = turn t v - turn t w := by
  rw [eq_sub_iff_add_eq,← turn_sum,sub_add_cancel]

theorem turn_turn (s t : ℝ) (v : ℝ × ℝ) :
    turn s (turn t v) = turn (s+t) v := by
  simp only [turn,rot,sin_add,cos_add]
  congr 1 <;> ring

theorem isometry (t : ℝ) (v : ℝ × ℝ) : norm2 (turn t v) = norm2 v := by
  simp only [norm2,turn,rot]
  calc
    _ = (sin t^2+cos t^2)*(v.1^2+v.2^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

theorem actual_step (v : ℝ × ℝ) (u : ℝ) :
    Plant.advance v u = turn θ v + (u,0) := by
  simp only [Plant.advance,turn,rot,phase.1,phase.2]
  ext <;> simp <;> ring

def run : List ℝ → ℝ × ℝ → ℝ × ℝ
  | [], z => z
  | u::w, z => run w (Plant.advance z u)

/-- This vector is T times the centered local word in the paper. -/
def word : List ℝ → ℝ × ℝ
  | [] => 0
  | u::w => turn (-θ) ((u-1/2,0) + word w)

theorem concat (w v : List ℝ) :
    word (w ++ v) = word w + turn (-(w.length:ℝ)*θ) (word v) := by
  induction w with
  | nil => simp [word,turn_zero]
  | cons u w ih =>
    rw [List.cons_append,word,ih,← add_assoc,turn_sum,turn_turn,word,List.length_cons]
    push_cast
    rw [show -θ + (-(w.length:ℝ))*θ = -((w.length:ℝ)+1)*θ by ring]

theorem neutral (n : ℕ) : word (List.replicate n (1/2:ℝ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,word,ih,sub_self,add_zero]
    exact zero_vec _

theorem physical (w : List ℝ) (x y : ℝ × ℝ) :
    run w x - run (List.replicate w.length (1/2:ℝ)) y =
      turn ((w.length:ℝ)*θ) (x-y+word w) := by
  induction w generalizing x y with
  | nil => simp [run,word,turn_zero]
  | cons u w ih =>
    rw [List.length_cons,List.replicate_succ,run,run,ih,actual_step,actual_step,word]
    push_cast
    rw [show ((w.length:ℝ)+1)*θ = w.length*θ + θ by ring,← turn_turn]
    rw [turn_sum θ (x-y),turn_diff,turn_turn,add_neg_cancel,turn_zero]
    have h : ((u:ℝ), (0:ℝ)) - (1/2,0) = (u-1/2,0) := by ext <;> simp
    rw [← h,add_sub_add_comm,add_assoc]

theorem padding (w : List ℝ) (T : ℕ) (len : w.length ≤ T) :
    run (w ++ List.replicate (T-w.length) (1/2:ℝ)) 0 -
      run (List.replicate T (1/2:ℝ)) 0 = turn (T*θ) (word w) := by
  have h := physical (w ++ List.replicate (T-w.length) (1/2:ℝ)) 0 0
  rwa [List.length_append,List.length_replicate,Nat.add_sub_of_le len,concat,neutral,
    zero_vec,add_zero,sub_self,zero_add] at h

/-- This identity separates the rotations resulting from a common
prefix and a variable middle delay. Prefix, middle and last words can
include intervening fixed words. -/
theorem interleave (p a b c z a' c' : List ℝ)
    (ha : a.length = a'.length) (hc : c.length = c'.length) :
    word (p ++ (a ++ (b ++ (c ++ z)))) -
      word (p ++ (a' ++ (b ++ (c' ++ z)))) =
    turn (-(p.length:ℝ)*θ)
      ((word a - word a') + turn (-((a.length:ℝ)+b.length)*θ) (word c-word c')) := by
  simp only [concat,← ha,← hc,add_sub_add_left_eq_sub]
  rw [← turn_diff,add_sub_add_comm,← turn_diff,add_sub_add_left_eq_sub,
    ← turn_diff,turn_turn,add_sub_add_right_eq_sub]
  rw [show -(a.length:ℝ)*θ + -(b.length:ℝ)*θ =
    -((a.length:ℝ)+b.length)*θ by ring]

theorem one_frame (p w v : List ℝ) :
    word (p ++ w) - word (p ++ v) = turn (-(p.length:ℝ)*θ) (word w - word v) := by
  rw [concat,concat,add_sub_add_left_eq_sub,turn_diff]

end RandomClock.Orbit

#print axioms RandomClock.Orbit.phase
#print axioms RandomClock.Orbit.columns
#print axioms RandomClock.Orbit.mod_five
#print axioms RandomClock.Orbit.half
#print axioms RandomClock.Orbit.sine_error
#print axioms RandomClock.Orbit.actual_error
#print axioms RandomClock.Orbit.no_return
#print axioms RandomClock.Orbit.close_return
#print axioms RandomClock.Orbit.finite_gap
#print axioms RandomClock.Orbit.unbounded
#print axioms RandomClock.Orbit.record_by_orbit
#print axioms RandomClock.Orbit.record_393
#print axioms RandomClock.Orbit.nearest_gap
#print axioms RandomClock.Orbit.sine_quarter
#print axioms RandomClock.Orbit.sine_gap
#print axioms RandomClock.Orbit.sine_orbit
#print axioms RandomClock.Orbit.distance
#print axioms RandomClock.Orbit.chord_gap
#print axioms RandomClock.Orbit.pair_inputs
#print axioms RandomClock.Orbit.legal_increments
#print axioms RandomClock.Orbit.turn_zero
#print axioms RandomClock.Orbit.zero_vec
#print axioms RandomClock.Orbit.turn_sum
#print axioms RandomClock.Orbit.turn_diff
#print axioms RandomClock.Orbit.turn_turn
#print axioms RandomClock.Orbit.isometry
#print axioms RandomClock.Orbit.actual_step
#print axioms RandomClock.Orbit.concat
#print axioms RandomClock.Orbit.neutral
#print axioms RandomClock.Orbit.physical
#print axioms RandomClock.Orbit.padding
#print axioms RandomClock.Orbit.interleave
#print axioms RandomClock.Orbit.one_frame
