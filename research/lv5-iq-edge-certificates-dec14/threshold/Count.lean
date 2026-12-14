import Std

/-!
Fixed-gain count lemmas in common-scale arithmetic. A seam is at tick 0.
The left and right occupancy changes at i are min(i,0) and max(i,0).
Think g=G, h=R*2ε, c=R*min(W,2η₀,2η₁). A scaled pedestal is denoted b.
u,v are distances to the earliest and latest candidate from the seam.
-/
namespace Count

def levelCount (g h c : Int) := min (2*((h+c)/g)) ((2*h+c)/g)
def Fit (g h a d i b : Int) :=
  a ≤ b + g*min i 0 ∧ b + g*min i 0 ≤ a+h ∧
  d ≤ b + g*max i 0 ∧ b + g*max i 0 ≤ d+h

def dist (i : Int) := max i (-i)
def compress (u m i : Int) := if i < 0 then u+i else u+i-m
def extra (g h k : Int) := max 0 (k*g-h)

theorem two_rows {g h c a d u v x y : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : Fit g h a d (-u) x) (hl : Fit g h a d v y) (hw : x-y ≤ c) :
    u*g ≤ h+c ∧ v*g ≤ h+c := by
  unfold Fit at he hl
  rw [show min (-u) 0 = -u by omega, show max (-u) 0 = 0 by omega] at he
  rw [show min v 0 = 0 by omega, show max v 0 = v by omega] at hl
  grind

theorem three_rows {g h c a d u v x y i b : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : Fit g h a d (-u) x) (hl : Fit g h a d v y) (hw : x-y ≤ c)
    (hm : Fit g h a d i b) :
    (u+v-dist i)*g ≤ 2*h+c := by
  unfold Fit at he hl hm
  rw [show min (-u) 0 = -u by omega, show max (-u) 0 = 0 by omega] at he
  rw [show min v 0 = 0 by omega, show max v 0 = v by omega] at hl
  unfold dist
  by_cases hi : 0 ≤ i
  · rw [show min i 0 = 0 by omega, show max i 0 = i by omega] at hm
    rw [show max i (-i) = i by omega]
    grind
  · rw [show min i 0 = i by omega, show max i 0 = 0 by omega] at hm
    rw [show max i (-i) = -i by omega]
    grind

theorem compress_order {u m i j : Int} (hm : m ≤ dist j) (lt : i < j) :
    compress u m i < compress u m j := by
  unfold compress
  unfold dist at hm
  split <;> split <;> omega

theorem compress_range {u v m i : Int} (hu : 0 ≤ u) (hm : m ≤ v)
    (lo : -u ≤ i) (hi : i ≤ v) (gap : m ≤ dist i) :
    0 ≤ compress u m i ∧ compress u m i ≤ u+v-m := by
  unfold compress
  unfold dist at gap
  split <;> omega

theorem level_bound {g h c a d u v x y i b : Int} (hg : 0 < g)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : Fit g h a d (-u) x) (hl : Fit g h a d v y) (hw : x-y ≤ c)
    (hm : Fit g h a d i b) :
    u+v-dist i ≤ levelCount g h c := by
  obtain ⟨L,R⟩ := two_rows hu hv he hl hw
  have T := three_rows hu hv he hl hw hm
  have U := (Int.le_ediv_iff_mul_le hg).mpr L
  have V := (Int.le_ediv_iff_mul_le hg).mpr R
  have W := (Int.le_ediv_iff_mul_le hg).mpr T
  unfold levelCount dist at *
  omega

theorem level_nonneg {g h c : Int} (hg : 0 < g) (hh : 0 ≤ h) (hc : 0 ≤ c) :
    0 ≤ levelCount g h c := by
  have l := Int.ediv_nonneg (show 0 ≤ h+c by omega) (Int.le_of_lt hg)
  have r := Int.ediv_nonneg (show 0 ≤ 2*h+c by omega) (Int.le_of_lt hg)
  unfold levelCount
  omega

theorem balanced_spread {g h c u v : Int} (hg : 0 < g) (hc : 0 ≤ c)
    (left : u ≤ (h+c)/g) (right : v ≤ (h+c)/g) (total : u+v ≤ (2*h+c)/g) :
    extra g h u + extra g h v ≤ c := by
  have l := (Int.le_ediv_iff_mul_le hg).mp left
  have r := (Int.le_ediv_iff_mul_le hg).mp right
  have t := (Int.le_ediv_iff_mul_le hg).mp total
  rw [Int.add_mul] at t
  unfold extra
  omega

theorem attain {g h c u v i : Int} (hg : 0 < g)
    (hc : c ≤ h) (spread : extra g h u + extra g h v ≤ c)
    (lo : -u ≤ i) (hi : i ≤ v) :
    ∃ b, -extra g h v ≤ b ∧ b ≤ extra g h u ∧ Fit g h (-h) 0 i b := by
  have left := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt hg)
  have right := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt hg)
  unfold extra Fit at *
  by_cases hz : 0 ≤ i
  · refine ⟨-max 0 (i*g-h), ?_⟩
    rw [show min i 0 = 0 by omega, show max i 0 = i by omega,
        Int.mul_zero, Int.mul_comm g i]
    have := Int.mul_nonneg hz (Int.le_of_lt hg)
    omega
  · refine ⟨max 0 (-(i*g)-h), ?_⟩
    rw [show min i 0 = i by omega, show max i 0 = 0 by omega,
        Int.mul_zero, Int.mul_comm g i]
    have := Int.mul_nonneg (show 0 ≤ -i by omega) (Int.le_of_lt hg)
    rw [Int.neg_mul] at this
    rw [Int.neg_mul] at left
    omega

theorem balanced_attainment {g h c : Int} (hg : 0 < g) (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hs : c ≤ h) :
    ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ (h+c)/g ∧ v ≤ (h+c)/g ∧
      u+v = levelCount g h c ∧ extra g h u + extra g h v ≤ c ∧
      ∀ i, -u ≤ i → i ≤ v →
         ∃ b, -extra g h v ≤ b ∧ b ≤ extra g h u ∧ Fit g h (-h) 0 i b := by
  have n := level_nonneg hg hh hc
  let u := levelCount g h c / 2
  let v := levelCount g h c - u
  have t : u+v = levelCount g h c := by unfold v; omega
  have l : u ≤ (h+c)/g := by unfold u levelCount; omega
  have r : v ≤ (h+c)/g := by unfold v u levelCount; omega
  have a : u+v ≤ (2*h+c)/g := by rw [t]; unfold levelCount; omega
  have w := balanced_spread hg hc l r a
  exact ⟨u,v,by unfold u; omega,by unfold v u; omega,l,r,t,w,
         fun _ lo hi => attain hg hs w lo hi⟩

end Count
