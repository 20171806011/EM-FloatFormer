import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two-register online encoder. `K` can be any linearly ordered field with floor.
`acc` and `target` are proof variables. The controller runs only `load`;
the terminal receipt is never passed into that fold.
-/
namespace JointStream
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Rounding
variable [FloorRing K]

def rnd (h x : K) : ℤ := ⌊x / h + 1/2⌋

theorem round_err {h : K} (hh : 0 < h) (x : K) :
    |h * (rnd h x : K) - x| ≤ h/2 := by
  have hi : (rnd h x : K) ≤ x / h + 1/2 := Int.floor_le _
  have lo : x / h + 1/2 < (rnd h x : K) + 1 := Int.lt_floor_add_one _
  have hc := (div_mul_cancel₀ x hh.ne')
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hi hh.le,
                              mul_lt_mul_of_pos_right lo hh]

theorem exact_rnd {h x : K} (hh : 0 < h) (k : ℤ)
    (he : 2 * |h * (k : K) - x| < h) : rnd h x = k := by
  have h1 := abs_le.mp (round_err hh x)
  have h2 := abs_le.mp (le_refl |h * (k : K) - x|)
  rcases lt_trichotomy (rnd h x) k with hl | heq | hg
  · have hi : ((rnd h x + 1 : ℤ) : K) ≤ (k : K) :=
      Int.cast_le.mpr (Int.add_one_le_iff.mpr hl)
    rw [Int.cast_add, Int.cast_one] at hi
    nlinarith [mul_le_mul_of_nonneg_left hi hh.le]
  · exact heq
  · have hi : ((k + 1 : ℤ) : K) ≤ (rnd h x : K) :=
      Int.cast_le.mpr (Int.add_one_le_iff.mpr hg)
    rw [Int.cast_add, Int.cast_one] at hi
    nlinarith [mul_le_mul_of_nonneg_left hi hh.le]

def residue {P : ℕ} (hp : 0 < P) (x : ℤ) : Fin P :=
  let hP : (0 : ℤ) < P := by exact_mod_cast hp
  ⟨(x % P).toNat, (Int.toNat_lt (Int.emod_nonneg x hP.ne')).mpr
    (Int.emod_lt_of_pos x hP)⟩

theorem residue_val {P : ℕ} (hp : 0 < P) (x : ℤ) :
    ((residue hp x).val : ℤ) = x % P := by
  have hP : (0 : ℤ) < P := by exact_mod_cast hp
  exact Int.toNat_of_nonneg (Int.emod_nonneg x hP.ne')

def unwrap {P : ℕ} (h r : K) (z : Fin P) : ℤ :=
  (z.val : ℤ) + P * rnd (h * P) (r - h * z.val)

/-- The endpoint test is strict even though the precision and noise bounds are weak. -/
theorem unalias {P : ℕ} (hp : 0 < P) {h r d : K} (hh : 0 < h)
    (k : ℤ) (he : |h * (k : K) - r| ≤ d) (hs : 2*d < h * P) :
    unwrap h r (residue hp k) = k := by
  have hp' : (0 : K) < P := by exact_mod_cast hp
  have hc : ((k % P : ℤ) : K) + P * ((k / P : ℤ) : K) = (k : K) := by
    have hz := congrArg (fun x : ℤ => (x : K)) (Int.emod_add_mul_ediv k P)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hz
  have hj : ((residue hp k).val : K) = ((k % P : ℤ) : K) := by
    rw [← Int.cast_natCast, residue_val]
  have hEq : h * P * ((k / P : ℤ) : K) - (r - h * (residue hp k).val) =
      h * (k : K) - r := by
    rw [hj]
    nlinarith [congrArg (h * ·) hc]
  unfold unwrap
  rw [exact_rnd (mul_pos hh hp') (k / P), residue_val, Int.emod_add_mul_ediv]
  rw [hEq]; exact lt_of_le_of_lt (by linarith) hs

theorem unalias_observed {P : ℕ} (hp : 0 < P) {h r x e s : K} (hh : 0 < h)
    (k : ℤ) (he : |h * (k : K) - x| ≤ e) (hn : |x - r| ≤ s)
    (hs : 2*(e + s) < h * P) :
    unwrap h r (residue hp k) = k :=
  unalias hp hh k ((abs_sub_le _ x _).trans (add_le_add he hn)) hs

theorem unalias_full {P : ℕ} (hp : 0 < P) {h x e : K} (hh : 0 < h)
    (k : ℤ) (he : |h * (k : K) - x| ≤ e) (hx : |x| ≤ 1)
    (hs : 2*(1 + e) < h * P) :
    unwrap h 0 (residue hp k) = k := by
  exact unalias_observed hp hh k he (by simpa using hx : |x - 0| ≤ 1) (by linarith)

def inc (h : K) (z : K × K) : ℤ × ℤ := (rnd h z.1, rnd h z.2)

def acc (h : K) : List (K × K) → ℤ × ℤ
  | [] => (0,0)
  | z :: l => ((inc h z).1 + (acc h l).1, (inc h z).2 + (acc h l).2)

def target : List (K × K) → K × K
  | [] => (0,0)
  | z :: l => (z.1 + (target l).1, z.2 + (target l).2)

theorem err_add {h x y b : K} (hh : 0 < h) {k : ℤ}
    (he : |h * (k : K) - y| ≤ b) :
    |h * ((rnd h x + k : ℤ) : K) - (x+y)| ≤ h/2 + b := by
  rw [Int.cast_add, show h * ((rnd h x : K) + k) - (x+y) =
    h * (rnd h x : K) - x + (h * (k : K) - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add (round_err hh _) he)

theorem global_error {h : K} (hh : 0 < h) (l : List (K × K)) :
    |h * ((acc h l).1 : K) - (target l).1| ≤ l.length*h/2 ∧
    |h * ((acc h l).2 : K) - (target l).2| ≤ l.length*h/2 := by
  induction l with
  | nil => simp [acc, target]
  | cons z l ih =>
    simp only [acc, inc, target, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hn : ((l.length : K) + 1) * h/2 = h/2 + l.length*h/2 := by ring
    rw [hn]
    exact ⟨err_add hh ih.1, err_add hh ih.2⟩
end Rounding

section Encoder
variable {P Q : ℕ}

def tr (comp : Bool) (w : ℤ × ℤ) : ℤ × ℤ :=
  if comp then (w.1 + w.2, w.1) else w

def pack (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (w : ℤ × ℤ) :
    Fin P × Fin Q :=
  (residue hp (tr comp w).1, residue hq (tr comp w).2)

theorem register_size (P Q : ℕ) :
    Fintype.card (Fin P × Fin Q) = P * Q := by simp [Fintype.card_prod]

def addreg (hp : 0 < P) (z : Fin P) (x : ℤ) :=
  residue hp ((z.val : ℤ) + x)

theorem addreg_step (hp : 0 < P) (w x : ℤ) :
    addreg hp (residue hp w) x = residue hp (w+x) := by
  unfold addreg
  rw [residue_val]
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [residue_val, residue_val, Int.emod_add_emod]

variable [FloorRing K]
def step (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (h : K)
    (m : Fin P × Fin Q) (z : K × K) : Fin P × Fin Q :=
  let delta := tr comp (inc h z)
  (addreg hp m.1 delta.1, addreg hq m.2 delta.2)

omit [IsStrictOrderedRing K] in
theorem update_eq (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (h : K)
    (w : ℤ × ℤ) (z : K × K) :
    step hp hq comp h (pack hp hq comp w) z =
      pack hp hq comp (w.1 + (inc h z).1, w.2 + (inc h z).2) := by
  cases comp <;> simp [step, pack, tr, addreg_step]
  congr 1
  ring

omit [IsStrictOrderedRing K] in
theorem load_from (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (h : K)
    (w : ℤ × ℤ) (l : List (K × K)) :
    l.foldl (step hp hq comp h) (pack hp hq comp w) =
      pack hp hq comp (w.1 + (acc h l).1, w.2 + (acc h l).2) := by
  induction l generalizing w with
  | nil => simp [acc]
  | cons z l ih =>
    rw [List.foldl_cons, update_eq, ih]
    simp only [acc, add_assoc]

def load (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (h : K)
    (l : List (K × K)) : Fin P × Fin Q :=
  l.foldl (step hp hq comp h) (pack hp hq comp (0,0))

omit [IsStrictOrderedRing K] in
theorem load_eq (hp : 0 < P) (hq : 0 < Q) (comp : Bool) (h : K)
    (l : List (K × K)) :
    load hp hq comp h l = pack hp hq comp (acc h l) := by
  unfold load
  rw [load_from]
  simp

/-- Two plain registers; a zero surrogate receipt is permitted for a full register.
The theorem addresses the indicated outputs separately, not a joint two-read protocol. -/
theorem direct_one_read (hp : 0 < P) (hq : 0 < Q) {h : K} (hh : 0 < h)
    (l : List (K × K)) {a b s t : K}
    (ha : |(target l).1 - a| ≤ s) (hb : |(target l).2 - b| ≤ t)
    (hP : 2*(l.length*h/2 + s) < h * P)
    (hQ : 2*(l.length*h/2 + t) < h * Q) :
    |h * (unwrap h a (load hp hq false h l).1 : K) - (target l).1| ≤ l.length*h/2 ∧
    |h * (unwrap h b (load hp hq false h l).2 : K) - (target l).2| ≤ l.length*h/2 := by
  rw [load_eq]
  change |h * (unwrap h a (residue hp (acc h l).1) : K) - (target l).1| ≤ _ ∧
    |h * (unwrap h b (residue hq (acc h l).2) : K) - (target l).2| ≤ _
  have gg := global_error hh l
  rw [unalias_observed hp hh _ gg.1 ha hP, unalias_observed hq hh _ gg.2 hb hQ]
  exact gg

def compX (h r₂ : K) (m : Fin P × Fin Q) : ℤ :=
  let z := unwrap h 0 m.1
  unwrap h (h * (z : K) - r₂) m.2

def compY (h r₁ : K) (m : Fin P × Fin Q) : ℤ :=
  let z := unwrap h 0 m.1
  z - unwrap h r₁ m.2

theorem comp_decode (hp : 0 < P) (hq : 0 < Q) {h e s : K} (hh : 0 < h)
    (w : ℤ × ℤ) {x y r₁ r₂ : K}
    (hx : |h * (w.1 : K) - x| ≤ e) (hy : |h * (w.2 : K) - y| ≤ e)
    (ha : |x| ≤ 1) (hb : |y| ≤ 1) (hr₁ : |x - r₁| ≤ s) (hr₂ : |y - r₂| ≤ s)
    (hP : 4*(1+e) < h * P) (hQ : 2*(e+s) < h * Q) :
    compX h r₂ (pack hp hq true w) = w.1 ∧ compY h r₁ (pack hp hq true w) = w.2 := by
  have hsum : |h * ((w.1 + w.2 : ℤ) : K) - 0| ≤ 2*(1+e) := by
    rw [Int.cast_add, abs_le]
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp hy
    have a₁ := abs_le.mp ha
    have b₁ := abs_le.mp hb
    constructor <;> linarith
  have sum_eq : unwrap h 0 (residue hp (w.1+w.2)) = w.1+w.2 :=
    unalias hp hh _ hsum (by linarith)
  have hfx : |h*(w.1 : K) - (h*((w.1 + w.2 : ℤ) : K)-r₂)| ≤ e+s := by
    rw [Int.cast_add, show h*(w.1 : K) - (h*((w.1 : K) + (w.2 : K))-r₂) =
      -(h*(w.2 : K)-r₂) by ring, abs_neg]
    exact (abs_sub_le _ y _).trans (add_le_add hy hr₂)
  unfold compX compY
  change unwrap h (h * (unwrap h 0 (residue hp (w.1+w.2)) : K) - r₂)
      (residue hq w.1) = w.1 ∧
    unwrap h 0 (residue hp (w.1+w.2)) - unwrap h r₁ (residue hq w.1) = w.2
  rw [sum_eq, unalias hq hh _ hfx hQ, unalias_observed hq hh _ hx hr₁ hQ]
  exact ⟨rfl, by omega⟩

/-- Each projection uses only the opposite receipt. The fold is charged per input. -/
theorem complementary_one_read (hp : 0 < P) (hq : 0 < Q) {h s : K} (hh : 0 < h)
    (l : List (K × K)) {r₁ r₂ : K}
    (ha : |(target l).1| ≤ 1) (hb : |(target l).2| ≤ 1)
    (hr₁ : |(target l).1 - r₁| ≤ s) (hr₂ : |(target l).2 - r₂| ≤ s)
    (hP : 4*(1+l.length*h/2) < h * P) (hQ : 2*(l.length*h/2+s) < h * Q) :
    |h*(compX h r₂ (load hp hq true h l) : K) - (target l).1| ≤ l.length*h/2 ∧
    |h*(compY h r₁ (load hp hq true h l) : K) - (target l).2| ≤ l.length*h/2 := by
  rw [load_eq]
  have gg := global_error hh l
  have hc := comp_decode hp hq hh (acc h l) gg.1 gg.2 ha hb hr₁ hr₂ hP hQ
  rw [hc.1, hc.2]
  exact gg
end Encoder

section Clock
variable [FloorRing K]
def period (h d : K) : ℕ := (⌊2*d/h⌋ + 1).toNat

/-- Rounding a strict threshold *up at equality* is essential. -/
theorem period_spec {h d : K} (hh : 0 < h) (hd : 0 ≤ d) :
    0 < period h d ∧ 2*d < h*(period h d : K) ∧
    h*(period h d : K) ≤ 2*d + h := by
  have hc : 0 ≤ (2*d/h) := by positivity
  have hk : 0 ≤ ⌊2*d/h⌋ := Int.floor_nonneg.mpr hc
  have hu : ((period h d : ℕ) : ℤ) = ⌊2*d/h⌋ + 1 :=
    Int.toNat_of_nonneg (by omega)
  have hv : (period h d : K) = (⌊2*d/h⌋ : K) + 1 := by
    rw [← Int.cast_natCast, hu, Int.cast_add, Int.cast_one]
  constructor
  · omega
  rw [hv]
  have hi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (2*d/h))
  have lo := (le_div_iff₀ hh).mp (Int.floor_le (2*d/h))
  constructor <;> linarith

end Clock
section TwoFrames

/-- Both direct coordinate tests in frame I and the *first* direct test in frame II
force every pair in one x strip into one small cluster. -/
theorem shared_frame_strip {x y c s σ e : K}
    (he : 2*e ≤ σ) (hc : |c| ≤ 1) (hs : |s| ≤ σ/2)
    (hcros : 2*e < |s| * σ) (hy : |y| ≤ 2)
    (hxdir : |x| ≤ 2*σ → |x| ≤ 2*e)
    (hydir : |y| ≤ 2*σ → |y| ≤ 2*e)
    (hdir : |c*x - s*y| ≤ 2*σ → |c*x - s*y| ≤ 2*e)
    (hstrip : |x| ≤ 2*σ) : |x| ≤ 2*e ∧ |y| ≤ 2*e := by
  have hx := hxdir hstrip
  have hcx : |c*x| ≤ 2*e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hx
  have hsy : |s*y| ≤ σ := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg s)]
  have hm : |c*x-s*y| ≤ 2*σ := by
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith
  have hu := hdir hm
  refine ⟨hx, hydir ?_⟩
  have hv : |s*y| ≤ 4*e := by
    rw [show s*y = c*x - (c*x - s*y) by ring, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith
  rw [abs_mul] at hv
  by_contra! heq
  nlinarith [mul_le_mul_of_nonneg_left heq.le (abs_nonneg s)]

theorem cluster_trans {a b c σ e : K} (he : 2*e ≤ σ)
    (hab : |a-b| ≤ 2*e) (hbc : |b-c| ≤ 2*e) : |a-c| ≤ 2*σ :=
  (abs_sub_le _ b _).trans (by linarith)

omit [IsStrictOrderedRing K] in
theorem translated_cluster (a b z : K) : |(a+z)-(b+z)| = |a-b| := by
  rw [add_sub_add_right_eq_sub]

theorem rotation_norm (x y : K) :
    ((3*x-4*y)/5)^2+((4*x+3*y)/5)^2=x^2+y^2 := by ring

end TwoFrames
end JointStream

#print axioms JointStream.round_err
#print axioms JointStream.exact_rnd
#print axioms JointStream.residue_val
#print axioms JointStream.unalias
#print axioms JointStream.unalias_observed
#print axioms JointStream.unalias_full
#print axioms JointStream.err_add
#print axioms JointStream.global_error
#print axioms JointStream.register_size
#print axioms JointStream.addreg_step
#print axioms JointStream.update_eq
#print axioms JointStream.load_from
#print axioms JointStream.load_eq
#print axioms JointStream.direct_one_read
#print axioms JointStream.comp_decode
#print axioms JointStream.complementary_one_read
#print axioms JointStream.period_spec
#print axioms JointStream.shared_frame_strip
#print axioms JointStream.cluster_trans
#print axioms JointStream.translated_cluster
#print axioms JointStream.rotation_norm

