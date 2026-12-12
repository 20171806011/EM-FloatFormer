import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bootstrap transfer at mesh ε. Geometric inputs below are already divided
by ε. The scheduled positions, multi-date and block-mass bounds and
parametric asymptotics are stated separately in README. -/
open Finset
open scoped Pointwise
namespace ClockBootstrap

section Sumsets
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- The mixed four-power estimate, via Plünnecke-Ruzsa for 2V−V
and one ordinary difference triangle. -/
theorem mixedSumset {U V : Finset G} (hu : U.Nonempty) (hv : #U ≤ #V) :
    (#(U - (V - V)) : ℝ) ≤ ((#(U+V) : ℝ) / #U)^4 * #U := by
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hu V 2 1
  have hpr' := (NNRat.cast_le (K := ℝ)).2 hpr
  push_cast at hpr'
  rw [two_nsmul, one_nsmul] at hpr'
  have htri := ruzsa_triangle_inequality_sub_add_add U V (V-V)
  rw [show V - V + V = V + V - V by rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]] at htri
  have htri' : (#(U - (V-V)) : ℝ) * #V ≤ (#(U+V) : ℝ) * #(V+V-V) := by
    exact_mod_cast htri
  have pos : (0:ℝ) < #U := by exact_mod_cast hu.card_pos
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (#(U-(V-V)) : ℝ) * #V := by gcongr
    _ ≤ _ := htri'
    _ ≤ (#(U+V) : ℝ) * (((#(U+V) : ℝ) / #U)^3 * #U) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hpr'
    _ = _ := by field_simp

/-- If translates indexed by the chosen small cloud are disjoint, its
cardinality cannot exceed the fourth power of the mixed growth ratio. -/
theorem transfer {I : Type*} {U V : Finset G} (hu : U.Nonempty) (hv : #U ≤ #V)
    (C : Finset I) (p q : I → G)
    (hp : ∀ c ∈ C, p c ∈ V) (hq : ∀ c ∈ C, q c ∈ V)
    (hinj : Set.InjOn (fun x : G × I => x.1 - (q x.2 - p x.2)) ↑(U ×ˢ C)) :
    (#C : ℝ) ≤ ((#(U+V) : ℝ) / #U)^4 := by
  have bound : #(U ×ˢ C) ≤ #(U-(V-V)) := by
    refine card_le_card_of_injOn _ ?_ hinj
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_product.mp hx
    exact sub_mem_sub hx1 (sub_mem_sub (hq _ hx2) (hp _ hx2))
  rw [card_product] at bound
  have aux : (#U : ℝ) * #C ≤ #(U-(V-V)) := by exact_mod_cast bound
  have pos : (0:ℝ) < #U := by exact_mod_cast hu.card_pos
  apply le_of_mul_le_mul_left _ pos
  rw [mul_comm (#U : ℝ) (_ ^ 4)]
  exact aux.trans (mixedSumset hu hv)
end Sumsets

abbrev Plane := ℝ × ℝ
abbrev Grid := ℤ × ℤ

noncomputable def cell (x : Plane) : Grid := (⌊x.1⌋, ⌊x.2⌋)
def distSq (x y : Plane) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2
def gridD (x y : Grid) : ℝ :=
  ((x.1:ℝ)-(y.1:ℝ))^2 + ((x.2:ℝ)-(y.2:ℝ))^2

theorem twoCoords {x y d : ℝ} (h : x^2 + y^2 ≤ d^2) (hp : 0 ≤ d) :
    (-d ≤ x ∧ x ≤ d) ∧ (-d ≤ y ∧ y ≤ d) := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

theorem gateNear {x y u v : ℝ} {a b : ℤ}
    (h : a - (⌊y⌋ - ⌊x⌋) = b - (⌊v⌋ - ⌊u⌋)) :
    -2 < ((a:ℝ)-b) + ((x-y)-(u-v)) ∧
    ((a:ℝ)-b) + ((x-y)-(u-v)) < 2 := by
  have he : (a:ℝ) - ((⌊y⌋:ℝ) - ⌊x⌋) = b - ((⌊v⌋:ℝ) - ⌊u⌋) := by exact_mod_cast h
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have h5 := Int.floor_le u
  have h6 := Int.lt_floor_add_one u
  have h7 := Int.floor_le v
  have h8 := Int.lt_floor_add_one v
  constructor <;> linarith

theorem gridSeparated {b c : Plane} {T : ℝ} (ht : 8 ≤ T)
    (h : 4*T^2 < distSq b c) : T^2 < gridD (cell b) (cell c) := by
  by_contra! h0
  unfold gridD cell at h0
  dsimp only at h0
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := twoCoords h0 (by linarith)
  have h5 : -(T+1) ≤ b.1-c.1 ∧ b.1-c.1 ≤ T+1 := by
    constructor <;> linarith [Int.floor_le b.1, Int.lt_floor_add_one b.1,
      Int.floor_le c.1, Int.lt_floor_add_one c.1]
  have h6 : -(T+1) ≤ b.2-c.2 ∧ b.2-c.2 ≤ T+1 := by
    constructor <;> linarith [Int.floor_le b.2, Int.lt_floor_add_one b.2,
      Int.floor_le c.2, Int.lt_floor_add_one c.2]
  unfold distSq at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h5.1) (sub_nonneg.mpr h5.2),
    mul_nonneg (sub_nonneg.mpr h6.1) (sub_nonneg.mpr h6.2)]

theorem imageSize {B : Finset Plane} {T : ℝ} (ht : 8 ≤ T)
    (h : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 4*T^2 < distSq b b') :
    #(B.image cell) = #B := by
  apply card_image_of_injOn
  intro b hb b' hb' hbb
  by_contra hne
  have hu := gridSeparated ht (h b hb b' hb' hne)
  rw [hbb] at hu
  simp [gridD] at hu
  nlinarith

/-- Difference of two rounded rotations. Lower bound on displacement uses
the record gap; upper bound is the local patch diameter. -/
theorem clusterInj {I : Type*} {U : Finset Grid} {C : Finset I}
    {p q : I → Plane} {T : ℝ} (ht : 8 ≤ T)
    (hu : ∀ b ∈ U, ∀ b' ∈ U, b ≠ b' → T^2 < gridD b b')
    (hi : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 16 < distSq (p x - q x) (p y - q y))
    (ho : ∀ x ∈ C, ∀ y ∈ C, distSq (p x - q x) (p y - q y) ≤ (T/4)^2) :
    Set.InjOn (fun w : Grid × I => w.1 - (cell (q w.2) - cell (p w.2))) ↑(U ×ˢ C) := by
  rintro ⟨b,x⟩ hbx ⟨b',y⟩ hby h
  obtain ⟨hb,hx⟩ := mem_product.mp hbx
  obtain ⟨hb',hy⟩ := mem_product.mp hby
  have h1 := gateNear (a := b.1) (b := b'.1)
    (x := (p x).1) (y := (q x).1) (u := (p y).1) (v := (q y).1) (congrArg Prod.fst h)
  have h2 := gateNear (a := b.2) (b := b'.2)
    (x := (p x).2) (y := (q x).2) (u := (p y).2) (v := (q y).2) (congrArg Prod.snd h)
  have h3 := ho x hx y hy
  simp only [distSq, Prod.fst_sub, Prod.snd_sub] at h3
  obtain ⟨⟨h4,h5⟩,⟨h6,h7⟩⟩ := twoCoords h3 (by linarith)
  have he : b = b' := by
    by_contra hne
    have hf := hu b hb b' hb' hne
    unfold gridD at hf
    have h8 : -(T/2) ≤ (b.1:ℝ) - b'.1 ∧ (b.1:ℝ) - b'.1 ≤ T/2 := by
      constructor <;> linarith
    have h9 : -(T/2) ≤ (b.2:ℝ) - b'.2 ∧ (b.2:ℝ) - b'.2 ≤ T/2 := by
      constructor <;> linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h8.1) (sub_nonneg.mpr h8.2),
      mul_nonneg (sub_nonneg.mpr h9.1) (sub_nonneg.mpr h9.2)]
  subst b'
  have he' : x = y := by
    by_contra hne
    have hf := hi x hx y hy hne
    simp only [distSq, Prod.fst_sub, Prod.snd_sub] at hf
    simp only [sub_self, zero_add] at h1 h2
    nlinarith [mul_pos (sub_pos.mpr h1.1) (sub_pos.mpr h1.2),
      mul_pos (sub_pos.mpr h2.1) (sub_pos.mpr h2.2)]
  exact Prod.ext rfl he'

def tag (n : ℤ) : Fin 5 := ⟨(n % 5).toNat, by omega⟩
def bucket (w : Grid) : Fin 5 × Fin 5 := (tag w.1,tag w.2)

theorem gateSame {x y u v : ℝ} (h : -3 ≤ (x+y)-(u+v) ∧ (x+y)-(u+v) ≤ 3)
    (he : tag (⌊x⌋ + ⌊y⌋) = tag (⌊u⌋ + ⌊v⌋)) :
    ⌊x⌋ + ⌊y⌋ = ⌊u⌋ + ⌊v⌋ := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have h5 := Int.floor_le u
  have h6 := Int.lt_floor_add_one u
  have h7 := Int.floor_le v
  have h8 := Int.lt_floor_add_one v
  have h9 : (-5:ℝ) < ((⌊x⌋:ℝ)+⌊y⌋)-((⌊u⌋:ℝ)+⌊v⌋) ∧
      ((⌊x⌋:ℝ)+⌊y⌋)-((⌊u⌋:ℝ)+⌊v⌋) < 5 := by
    constructor <;> linarith
  have h10 : -5 < ⌊x⌋ + ⌊y⌋ - (⌊u⌋ + ⌊v⌋) ∧
      ⌊x⌋ + ⌊y⌋ - (⌊u⌋ + ⌊v⌋) < 5 := by exact_mod_cast h9
  have he' := congrArg Fin.val he
  dsimp [tag] at he'
  omega

/-- A single true class, with Euclidean diameter at most 2√2, can
give no more than 25 grid sums even though the floors are separate. -/
theorem classCard (A : Finset (Plane × Plane))
    (h : ∀ x ∈ A, ∀ y ∈ A, distSq (x.1+x.2) (y.1+y.2) ≤ 8) :
    #(A.image (fun x => cell x.1 + cell x.2)) ≤ 25 := by
  have hinj : Set.InjOn bucket ↑(A.image (fun x => cell x.1 + cell x.2)) := by
    intro p hp q hq he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    have h0 : distSq (x.1+x.2) (y.1+y.2) ≤ (3:ℝ)^2 := by linarith [h x hx y hy]
    simp only [distSq, Prod.fst_add, Prod.snd_add] at h0
    obtain ⟨h1,h2⟩ := twoCoords h0 (by norm_num)
    exact Prod.ext (gateSame h1 (congrArg Prod.fst he))
      (gateSame h2 (congrArg Prod.snd he))
  have hsize := card_le_card_of_injOn (t := univ) bucket
    (by intro p _; exact mem_univ _) hinj
  simpa using hsize

/-- Milestone: hypotheses are on genuine plane representatives, two rotations,
and one finite integer sumset. No signed-rotation union is assumed small. -/
theorem clusterBound {I : Type*} {B : Finset Plane} {C : Finset I}
    {p q : I → Plane} {V : Finset Grid} {T : ℝ} (ht : 8 ≤ T)
    (hb : B.Nonempty) (hv : #B ≤ #V)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 4*T^2 < distSq b b')
    (hp : ∀ c ∈ C, cell (p c) ∈ V) (hq : ∀ c ∈ C, cell (q c) ∈ V)
    (hi : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 16 < distSq (p x - q x) (p y - q y))
    (ho : ∀ x ∈ C, ∀ y ∈ C, distSq (p x - q x) (p y - q y) ≤ (T/4)^2) :
    (#C : ℝ) ≤ ((#(B.image cell + V) : ℝ) / #B)^4 := by
  have hu : ∀ b ∈ B.image cell, ∀ b' ∈ B.image cell, b ≠ b' → T^2 < gridD b b' := by
    intro b hb' b' hb'' hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb''
    exact gridSeparated ht (hB x hx y hy (fun e => hne (congrArg cell e)))
  have hcard := imageSize ht hB
  have hbound := transfer (hb.image _) (hcard.le.trans hv) C
    (fun c => cell (p c)) (fun c => cell (q c)) hp hq (clusterInj ht hu hi ho)
  rwa [hcard] at hbound

noncomputable def spin (r x : Plane) : Plane :=
  (r.1*x.1 - r.2*x.2, r.2*x.1+r.1*x.2)

/-- Two rotations on the same point, differenced. -/
theorem spinGap (p q x y : Plane) :
    distSq (spin p x - spin q x) (spin p y - spin q y) =
    distSq p q * distSq x y := by
  simp only [distSq, spin, Prod.fst_sub, Prod.snd_sub]
  ring

theorem lowerGap {p q x y : Plane} {T : ℝ}
    (hg : 4 < distSq p q * T^2) (hxy : 4*T^2 < distSq x y) :
    16 < distSq (spin p x - spin q x) (spin p y - spin q y) := by
  rw [spinGap]
  have hn : 0 ≤ distSq p q := by unfold distSq; positivity
  nlinarith [mul_le_mul_of_nonneg_left hxy.le hn]

theorem upperGap {p q x y : Plane} {T d : ℝ}
    (hg : distSq p q ≤ d^2) (hd : 0 < d)
    (hxy : distSq x y ≤ (T/(4*d))^2) :
    distSq (spin p x - spin q x) (spin p y - spin q y) ≤ (T/4)^2 := by
  rw [spinGap]
  have hn : 0 ≤ distSq x y := by unfold distSq; positivity
  calc
    _ ≤ d^2 * (T/(4*d))^2 := by gcongr
    _ = _ := by field_simp

/-- Numerical core of a failed three-block amplification. Here N is
representatives per alias block, M is the mixed sumset size, K the patch size. -/
theorem budgetBound {r h N M K T : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hn : 0 < N) (ht : 0 < T)
    (hm : 0 ≤ M)
    (hN : h^5*T ≤ 2^62*r*N)
    (hM : M*r ≤ 1000*T)
    (hpatch : N*(h^5*r)^2 ≤ 2^68*T*K)
    (htrans : K ≤ (M/N)^4) :
    r*h^35 ≤ 2^418 := by
  have hc : h^15*r ≤ 2^130*K := by
    apply le_of_mul_le_mul_right _ (show 0 < T*r by positivity)
    calc
      _ = (h^5*T) * (h^5*r)^2 := by ring
      _ ≤ (2^62*r*N) * (h^5*r)^2 := by gcongr
      _ = (2^62*r) * (N*(h^5*r)^2) := by ring
      _ ≤ (2^62*r) * (2^68*T*K) := by gcongr
      _ = _ := by ring
  have hrati : M/N*h^5 ≤ 2^72 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    apply le_of_mul_le_mul_right _ (show 0 < r*T by positivity)
    calc
      _ = (M*r)*(h^5*T) := by ring
      _ ≤ (1000*T)*(2^62*r*N) := by gcongr
      _ ≤ 2^10*T*(2^62*r*N) := by gcongr; norm_num
      _ = _ := by ring
  calc
    _ = (h^15*r)*h^20 := by ring
    _ ≤ (2^130*K)*h^20 := by gcongr
    _ ≤ (2^130*(M/N)^4)*h^20 := by gcongr
    _ = 2^130*(M/N*h^5)^4 := by ring
    _ ≤ 2^130*(2^72)^4 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add]

set_option maxRecDepth 4096 in
theorem geometricContradiction (j : ℕ) {r h : ℝ}
    (hsize : (2:ℝ)^(748+40*j) ≤ r)
    (hfloor : 1 ≤ h*2^(j+9)) :
    (2:ℝ)^418 < r*h^35 := by
  refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ (2:ℝ)^((j+9)*35) by positivity)
  calc
    _ = (2:ℝ)^(418+(j+9)*35) := by rw [pow_add]
    _ < (2:ℝ)^(748+40*j) := by
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ r := hsize
    _ ≤ r*(h*2^(j+9))^35 := by
      have hr : 0 < r := lt_of_lt_of_le (by positivity) hsize
      exact le_mul_of_one_le_right hr.le (one_le_pow₀ hfloor)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

set_option maxRecDepth 4096 in
/-- The real-point geometry, finite sumset bound, and explicit numerical
budget cannot all hold at a bad round. No assumption of a theorem about
the controller is hidden here: its path-to-geometry reduction is written. -/
theorem failedRoundImpossible {I : Type*} {B : Finset Plane} {C : Finset I}
    {p q : I → Plane} {V : Finset Grid} {T h r : ℝ} (j : ℕ)
    (ht : 8 ≤ T) (hh : 0 < h) (hr : 0 < r)
    (hsize : (2:ℝ)^(748+40*j) ≤ r) (hfloor : 1 ≤ h*2^(j+9))
    (hb : B.Nonempty) (hv : #B ≤ #V)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 4*T^2 < distSq b b')
    (hp : ∀ c ∈ C, cell (p c) ∈ V) (hq : ∀ c ∈ C, cell (q c) ∈ V)
    (hi : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 16 < distSq (p x - q x) (p y - q y))
    (ho : ∀ x ∈ C, ∀ y ∈ C, distSq (p x - q x) (p y - q y) ≤ (T/4)^2)
    (hN : h^5*T ≤ 2^62*r*#B)
    (hM : (#(B.image cell + V):ℝ)*r ≤ 1000*T)
    (hpatch : (#B:ℝ)*(h^5*r)^2 ≤ 2^68*T*#C) : False := by
  have htrans := clusterBound ht hb hv hB hp hq hi ho
  have hn : (0:ℝ) < #B := by exact_mod_cast hb.card_pos
  have hk := budgetBound hr hh hn (by linarith : 0 < T)
    (by positivity) hN hM hpatch htrans
  exact (geometricContradiction j hsize hfloor).not_ge hk

set_option exponentiation.threshold 1024 in
/-- Tracking the forced growth only until the chosen threshold is reached. -/
theorem finiteBootstrap {R : ℕ → ℕ} {S J : ℕ}
    (hseed : 2^748 ≤ R 0)
    (hstep : ∀ j < J, R j < S → 2^40 * R j ≤ R (j+1))
    (hstop : S ≤ 2^(748+40*J)) :
    ∃ j ≤ J, S ≤ R j := by
  by_contra! hn
  have grow : ∀ j ≤ J, 2^(748+40*j) ≤ R j := by
    intro j
    induction j with
    | zero => intro _; exact hseed
    | succ j ih =>
      intro hj
      have hlt : j < J := hj
      have hs := hstep j hlt (hn j hlt.le)
      rw [show 748+40*(j+1) = 40+(748+40*j) by omega, pow_add]
      exact (Nat.mul_le_mul_left _ (ih hlt.le)).trans hs
  exact (hn J le_rfl).not_ge (hstop.trans (grow J le_rfl))

#print axioms mixedSumset
#print axioms transfer
#print axioms twoCoords
#print axioms gateNear
#print axioms gridSeparated
#print axioms imageSize
#print axioms clusterInj
#print axioms gateSame
#print axioms classCard
#print axioms clusterBound
#print axioms spinGap
#print axioms lowerGap
#print axioms upperGap
#print axioms budgetBound
#print axioms geometricContradiction
#print axioms failedRoundImpossible
#print axioms finiteBootstrap
end ClockBootstrap
