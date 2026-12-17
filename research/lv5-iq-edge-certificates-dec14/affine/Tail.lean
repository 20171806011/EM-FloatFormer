import Std
/-!
Exact arithmetic for the intersection of two affine occupancy observation boxes.
Use a common denominator for physical levels. H, A, B are TWICE the row,
zero-reference and full-reference error radii, respectively.
All signatures x,y are integer ticks out of R. The predicate Confuse uses
box intersection, not noisy observations rounded to the same integer grid.
-/
namespace Tail

structure Law where
  R : Int
  G : Int
  V : Int
  W : Int
  H : Int
  A : Int
  B : Int
  row : 0 < R
  gain : 0 < G
  spread : 0 ≤ V
  width : 0 ≤ W
  zero : 0 ≤ A
  full : 0 ≤ B
  zbound : A ≤ H
  fbound : B ≤ H

variable (p : Law)

def cap0 := min (min p.W p.A) (p.B + p.V)
def cap1 := min p.B (min p.W p.A + p.V)
def lim (x : Int) := (p.R - x) * cap0 p + x * cap1 p
def Compatible (x y : Int) :=
  p.G * (y-x) ≤ p.R*p.H + lim p x ∧
  p.G * (y-x) ≤ p.R*p.H + lim p y

def Near (r a b : Int) := a-b ≤ r ∧ b-a ≤ r

def Admissible (b g d k : Int) :=
  0 ≤ b ∧ b ≤ p.W ∧ 0 ≤ d ∧ d ≤ p.W ∧
  p.G ≤ g ∧ g ≤ p.G+p.V ∧ p.G ≤ k ∧ k ≤ p.G+p.V ∧
  Near p.A b d ∧ Near p.B (b+g) (d+k)

def Row (x y b g d k : Int) :=
  Near (p.R*p.H) (p.R*b + g*x) (p.R*d + k*y)

def Confuse {I : Type} (x y : I → Int) :=
  ∃ b g d k, Admissible p b g d k ∧ ∀ i, Row p (x i) (y i) b g d k

theorem cap_bounds :
    0 ≤ cap0 p ∧ cap0 p ≤ p.W ∧ cap0 p ≤ p.A ∧
    0 ≤ cap1 p ∧ cap1 p ≤ p.B ∧
    cap0 p - cap1 p ≤ p.V ∧ cap1 p - cap0 p ≤ p.V := by
  have := p.zero
  have := p.full
  have := p.width
  have := p.spread
  unfold cap0 cap1
  omega

theorem anchor_caps {b g d k : Int} (h : Admissible p b g d k) :
    b-d ≤ cap0 p ∧ b+g-(d+k) ≤ cap1 p := by
  unfold Admissible Near at h
  unfold cap0 cap1
  omega

theorem interpolation {x b g d k : Int} (hl : 0 ≤ x) (hu : x ≤ p.R)
    (h : Admissible p b g d k) :
    p.R*b + g*x - (p.R*d + k*x) ≤ lim p x := by
  obtain ⟨h0,h1⟩ := anchor_caps p h
  have t0 := Int.mul_le_mul_of_nonneg_left h0 (Int.sub_nonneg.mpr hu)
  have t1 := Int.mul_le_mul_of_nonneg_left h1 hl
  unfold lim
  grind

theorem necessary {x y b g d k : Int}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.R)
    (h : Admissible p b g d k) (r : Row p x y b g d k) :
    Compatible p x y := by
  have L := interpolation p hx (Int.le_trans hxy hy) h
  have U := interpolation p (Int.le_trans hx hxy) hy h
  have kg : p.G ≤ k := h.2.2.2.2.2.2.1
  have gg : p.G ≤ g := h.2.2.2.2.1
  have L' := Int.mul_le_mul_of_nonneg_right kg (Int.sub_nonneg.mpr hxy)
  have U' := Int.mul_le_mul_of_nonneg_right gg (Int.sub_nonneg.mpr hxy)
  unfold Row Near at r
  unfold Compatible
  grind

def earlierGain := p.G + max 0 (cap1 p - cap0 p)
def laterGain := p.G + max 0 (cap0 p - cap1 p)

theorem witness_calibration :
    Admissible p (cap0 p) (earlierGain p) 0 (laterGain p) := by
  have := cap_bounds p
  have := p.width
  have := p.spread
  unfold Admissible Near earlierGain laterGain
  omega

theorem interpolation_upper {x : Int} (hx : 0 ≤ x) (hu : x ≤ p.R) :
    lim p x ≤ p.R*p.H := by
  have c := cap_bounds p
  have h0 : cap0 p ≤ p.H := Int.le_trans c.2.2.1 p.zbound
  have h1 : cap1 p ≤ p.H := Int.le_trans c.2.2.2.2.1 p.fbound
  have t0 := Int.mul_le_mul_of_nonneg_left h0 (Int.sub_nonneg.mpr hu)
  have t1 := Int.mul_le_mul_of_nonneg_left h1 hx
  unfold lim
  grind

theorem witness_row {x y : Int}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.R)
    (h : Compatible p x y) :
    Row p x y (cap0 p) (earlierGain p) 0 (laterGain p) := by
  have L := interpolation_upper p hx (Int.le_trans hxy hy)
  have U := interpolation_upper p (Int.le_trans hx hxy) hy
  have D := Int.mul_nonneg (Int.le_of_lt p.gain) (Int.sub_nonneg.mpr hxy)
  unfold Compatible lim at h
  unfold lim at L U
  unfold Row Near earlierGain laterGain
  by_cases hC : cap0 p ≤ cap1 p
  · rw [show max 0 (cap1 p - cap0 p) = cap1 p - cap0 p by omega,
        show max 0 (cap0 p - cap1 p) = 0 by omega]
    grind
  · rw [show max 0 (cap1 p - cap0 p) = 0 by omega,
        show max 0 (cap0 p - cap1 p) = cap0 p - cap1 p by omega]
    grind

theorem confuse_iff {I : Type} {x y : I → Int}
    (h : ∀ i, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ p.R) :
    Confuse p x y ↔ ∀ i, Compatible p (x i) (y i) := by
  constructor
  · rintro ⟨b,g,d,k,box,rows⟩ i
    exact necessary p (h i).1 (h i).2.1 (h i).2.2 box (rows i)
  · intro rows
    exact ⟨_,_,_,_,witness_calibration p,fun i =>
      witness_row p (h i).1 (h i).2.1 (h i).2.2 (rows i)⟩

def rise := max 0 (cap1 p - cap0 p)
def fall := max 0 (cap0 p - cap1 p)
def suffixCap (z : Int) := (p.R*p.H + lim p z) / (p.G + rise p)
def prefixCap := (p.R*(p.H + cap0 p)) / (p.G + fall p)
def initialCap (s : Int) := min (p.R - s - 1) (suffixCap p (p.R - s))
def span (s : Int) := prefixCap p + max (suffixCap p p.R) (initialCap p s)

theorem div_pos : 0 < p.G + rise p ∧ 0 < p.G + fall p := by
  have := p.gain
  unfold rise fall
  omega

theorem suffix_iff {x y : Int} (h : x ≤ y) :
    Compatible p x y ↔ y-x ≤ suffixCap p y := by
  unfold suffixCap
  rw [Int.le_ediv_iff_mul_le (div_pos p).1]
  unfold Compatible lim rise
  by_cases hc : cap0 p ≤ cap1 p
  · have d := Int.mul_nonneg (Int.sub_nonneg.mpr hc) (Int.sub_nonneg.mpr h)
    rw [show max 0 (cap1 p - cap0 p) = cap1 p - cap0 p by omega]
    grind
  · have d := Int.mul_nonneg (Int.sub_nonneg.mpr (show cap1 p ≤ cap0 p by omega))
        (Int.sub_nonneg.mpr h)
    rw [show max 0 (cap1 p - cap0 p) = 0 by omega]
    grind

theorem prefix_iff {k : Int} (hk : 0 ≤ k) :
    Compatible p 0 k ↔ k ≤ prefixCap p := by
  unfold prefixCap
  rw [Int.le_ediv_iff_mul_le (div_pos p).2]
  unfold Compatible lim fall
  by_cases hc : cap0 p ≤ cap1 p
  · have d := Int.mul_nonneg (Int.sub_nonneg.mpr hc) hk
    rw [show max 0 (cap0 p - cap1 p) = 0 by omega]
    grind
  · have d := Int.mul_nonneg (Int.sub_nonneg.mpr (show cap1 p ≤ cap0 p by omega)) hk
    rw [show max 0 (cap0 p - cap1 p) = cap0 p - cap1 p by omega]
    grind

theorem same {x : Int} (h : 0 ≤ x) (h' : x ≤ p.R) : Compatible p x x := by
  have c := cap_bounds p
  have d0 := Int.mul_nonneg (Int.sub_nonneg.mpr h') c.1
  have d1 := Int.mul_nonneg h c.2.2.2.1
  have dh := Int.mul_nonneg (Int.le_of_lt p.row) (Int.le_trans p.zero p.zbound)
  unfold Compatible lim
  grind

theorem cap_nonneg {z : Int} (h : 0 ≤ z) (h' : z ≤ p.R) :
    0 ≤ suffixCap p z := by
  have t := (suffix_iff p (Int.le_refl z)).mp (same p h h')
  omega

theorem prefix_nonneg : 0 ≤ prefixCap p :=
  (prefix_iff p (Int.le_refl 0)).mp (same p (Int.le_refl 0) (Int.le_of_lt p.row))

theorem row_span {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.R)
    (h : Compatible p x y) :
    y-x ≤ max (prefixCap p) (suffixCap p p.R) := by
  by_cases hc : cap0 p ≤ cap1 p
  · have hh := (suffix_iff p hxy).mp h
    have inc := Int.mul_nonneg (Int.sub_nonneg.mpr hc) (Int.sub_nonneg.mpr hy)
    have le : y-x ≤ suffixCap p p.R := by
      unfold suffixCap at hh ⊢
      rw [Int.le_ediv_iff_mul_le (div_pos p).1] at hh ⊢
      unfold lim at hh ⊢
      grind
    omega
  · have dec := Int.mul_nonneg (Int.sub_nonneg.mpr (show cap1 p ≤ cap0 p by omega)) hx
    have le : y-x ≤ prefixCap p := by
      apply (prefix_iff p (Int.sub_nonneg.mpr hxy)).mp
      unfold Compatible lim at h ⊢
      grind
    omega

theorem narrow_iff :
    p.R ≤ prefixCap p ↔ p.G ≤ p.H + min (cap0 p) (cap1 p) := by
  rw [← prefix_iff p (Int.le_of_lt p.row)]
  unfold Compatible lim
  have L : ∀ c : Int, p.G * p.R ≤ p.R * p.H + p.R*c ↔ p.G ≤ p.H+c := by
    intro c
    constructor
    · intro h
      apply Int.le_of_mul_le_mul_left _ p.row
      grind
    · intro h
      have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p.row)
      grind
  have e : p.R * p.H + ((p.R - 0)*cap0 p + 0*cap1 p) = p.R*p.H+p.R*cap0 p := by grind
  have f : p.R * p.H + ((p.R - p.R)*cap0 p + p.R*cap1 p) = p.R*p.H+p.R*cap1 p := by grind
  rw [e,f,Int.sub_zero,L,L]
  omega

theorem cap_link : p.R ≤ suffixCap p p.R ↔ p.R ≤ prefixCap p := by
  have e := suffix_iff p (Int.le_of_lt p.row)
  rw [Int.sub_zero] at e
  exact e.symm.trans (prefix_iff p (Int.le_of_lt p.row))

theorem broad {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.R)
    (hb : p.G ≤ p.H + min (cap0 p) (cap1 p)) : Compatible p x y := by
  have T := Int.mul_le_mul_of_nonneg_left (show y - x ≤ p.R by omega) (Int.le_of_lt p.gain)
  have K := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt p.row)
  have lo : ∀ z, 0 ≤ z → z ≤ p.R → p.R * min (cap0 p) (cap1 p) ≤ lim p z := by
    intro z hz hz'
    have t0 := Int.mul_le_mul_of_nonneg_left
      (show min (cap0 p) (cap1 p) ≤ cap0 p by omega) (Int.sub_nonneg.mpr hz')
    have t1 := Int.mul_le_mul_of_nonneg_left
      (show min (cap0 p) (cap1 p) ≤ cap1 p by omega) hz
    unfold lim
    grind
  have L := lo x hx (Int.le_trans hxy hy)
  have U := lo y (Int.le_trans hx hxy) hy
  unfold Compatible
  grind
-- Legal row indices may run over all integers: outer rows have zero occupancy.
def clip (t : Int) := min p.R (max 0 t)
def occ (s e i : Int) := clip p (e - i*p.R) - clip p (s - i*p.R)

theorem ordered {s e f : Int} (he : s < e) (hf : e ≤ f) (i : Int) :
    0 ≤ occ p s e i ∧ occ p s e i ≤ occ p s f i ∧ occ p s f i ≤ p.R := by
  have := p.row
  unfold occ clip
  omega

theorem left_row {e : Int} (he : 0 < e) :
    ∃ j : Int, 0 ≤ j ∧ j*p.R < e ∧ e ≤ j*p.R + p.R := by
  let j := (e-1)/p.R
  have hj : 0 ≤ j := Int.ediv_nonneg (by omega) (Int.le_of_lt p.row)
  have h1 : j*p.R ≤ e-1 := Int.ediv_mul_le _ (Int.ne_of_gt p.row)
  have h2 : ¬ (j+1)*p.R ≤ e-1 := by
    intro bad
    have ht : j+1 ≤ j := (Int.le_ediv_iff_mul_le p.row).mpr bad
    omega
  rw [Int.add_mul,Int.one_mul] at h2
  exact ⟨j,hj,by omega,by omega⟩

theorem cap_range {s : Int} (hs : 0 ≤ s) (hs' : s < p.R) :
    0 ≤ prefixCap p ∧ 0 ≤ suffixCap p p.R ∧ 0 ≤ initialCap p s := by
  have := prefix_nonneg p
  have := cap_nonneg p (Int.le_of_lt p.row) (Int.le_refl _)
  have := cap_nonneg p (show 0 ≤ p.R-s by omega) (by omega)
  unfold initialCap
  omega

theorem span_upper {s e f : Int} (hs : 0 ≤ s) (hs' : s < p.R)
    (he : s < e) (hf : e ≤ f) (thin : prefixCap p < p.R)
    (conf : Confuse p (occ p s e) (occ p s f)) : f-e ≤ span p s := by
  obtain ⟨j,hj,lo,hi⟩ := left_row p (show 0 < e by omega)
  have all := (confuse_iff p (ordered p he hf)).mp conf
  have one := all j
  have c := cap_range p hs hs'
  unfold span
  by_cases endHere : f ≤ j*p.R + p.R
  · obtain ⟨h0,h1,h2⟩ := ordered p he hf j
    have bound := row_span p h0 h1 h2 one
    unfold occ clip at bound
    omega
  · have two := all (j+1)
    have next : f - (j*p.R + p.R) ≤ prefixCap p := by
      have nz := Int.mul_nonneg hj (Int.le_of_lt p.row)
      rw [show occ p s e (j+1) = 0 by
            unfold occ clip; rw [Int.add_mul,Int.one_mul]; omega,
          show occ p s f (j+1) = min p.R (f - (j*p.R + p.R)) by
            unfold occ clip; rw [Int.add_mul,Int.one_mul]; omega] at two
      have := (prefix_iff p (by omega)).mp two
      omega
    have b := (suffix_iff p (ordered p he hf j).2.1).mp one
    by_cases first : j = 0
    · subst j
      rw [show occ p s f 0 = p.R-s by
            unfold occ clip; rw [Int.zero_mul]; rw [Int.zero_mul] at endHere; omega,
          show occ p s e 0 = e-s by
            unfold occ clip; rw [Int.zero_mul]; rw [Int.zero_mul] at hi; omega] at b
      rw [Int.zero_mul] at next
      unfold initialCap
      omega
    · have jbig := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (Int.le_of_lt p.row)
      rw [Int.one_mul] at jbig
      rw [show occ p s f j = p.R by unfold occ clip; omega,
          show occ p s e j = e-j*p.R by unfold occ clip; omega] at b
      omega

theorem boundary_witness {s j h k : Int}
    (hs : 0 ≤ s) (hs' : s < p.R) (hj : 0 ≤ j) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hshort : h < p.R - max 0 (s - j*p.R))
    (kshort : k < p.R)
    (lhs : h ≤ suffixCap p (p.R - max 0 (s - j*p.R)))
    (rhs : k ≤ prefixCap p) :
    Confuse p (occ p s (j*p.R+p.R-h)) (occ p s (j*p.R+p.R+k)) := by
  have hj0 := Int.mul_nonneg hj (Int.le_of_lt p.row)
  have he : s < j*p.R+p.R-h := by omega
  have hf : j*p.R+p.R-h ≤ j*p.R+p.R+k := by omega
  apply (confuse_iff p (ordered p he hf)).mpr
  intro i
  by_cases left : i = j
  · subst i
    apply (suffix_iff p (ordered p he hf j).2.1).mpr
    rw [show occ p s (j*p.R+p.R+k) j = p.R - max 0 (s - j*p.R) by
          unfold occ clip; omega]
    unfold occ clip
    omega
  by_cases right : i = j+1
  · subst i
    rw [show occ p s (j*p.R+p.R-h) (j+1) = 0 by
          unfold occ clip; rw [Int.add_mul,Int.one_mul]; omega,
        show occ p s (j*p.R+p.R+k) (j+1) = k by
          unfold occ clip; rw [Int.add_mul,Int.one_mul]; omega]
    exact (prefix_iff p hk).mpr rhs
  have eq : occ p s (j*p.R+p.R-h) i = occ p s (j*p.R+p.R+k) i := by
    unfold occ clip
    by_cases before : i < j
    · have u := Int.mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) (Int.le_of_lt p.row)
      rw [Int.add_mul, Int.one_mul] at u
      omega
    · have u := Int.mul_le_mul_of_nonneg_right (show j+2 ≤ i by omega) (Int.le_of_lt p.row)
      rw [Int.add_mul, Int.two_mul] at u
      omega
  rw [eq]
  obtain ⟨h0,h1,h2⟩ := ordered p he hf i
  exact same p (Int.le_trans h0 h1) h2

theorem span_attained {s N : Int} (hs : 0 ≤ s) (hs' : s < p.R)
    (room : 3*p.R ≤ N) (thin : prefixCap p < p.R) :
    ∃ e f, s < e ∧ e ≤ f ∧ f ≤ N ∧ f-e = span p s ∧
      Confuse p (occ p s e) (occ p s f) := by
  have h := cap_range p hs hs'
  have hR := cap_link p
  unfold span
  by_cases hc : suffixCap p p.R ≤ initialCap p s
  · have l : initialCap p s < p.R - s := by unfold initialCap; omega
    have q : initialCap p s ≤ suffixCap p (p.R-s) := by unfold initialCap; omega
    have t := boundary_witness p hs hs' (Int.le_refl 0) h.2.2 h.1
      (by rw [Int.zero_mul]; omega) thin
      (by rw [Int.zero_mul, show max 0 (s-0) = s by omega]; exact q)
      (Int.le_refl _)
    rw [Int.zero_mul] at t
    exact ⟨_,_,by omega,by omega,by omega,by omega,t⟩
  · have t := boundary_witness p hs hs' (show (0:Int) ≤ 1 by omega) h.2.1 h.1
      (by rw [Int.one_mul]; omega) thin
      (by rw [Int.one_mul, show max 0 (s-p.R) = 0 by omega,Int.sub_zero]; exact Int.le_refl _)
      (Int.le_refl _)
    rw [Int.one_mul] at t
    exact ⟨_,_,by omega,by omega,by omega,by omega,t⟩

theorem broad_all {s e f : Int} (he : s < e) (hf : e ≤ f)
    (hb : p.G ≤ p.H + min (cap0 p) (cap1 p)) :
    Confuse p (occ p s e) (occ p s f) := by
  apply (confuse_iff p (ordered p he hf)).mpr
  intro i
  obtain ⟨h0,h1,h2⟩ := ordered p he hf i
  exact broad p h0 h1 h2 hb

def price := p.R*p.H + (p.R-1)*max (cap0 p) (cap1 p) + min (cap0 p) (cap1 p)

theorem price_iff :
    p.G ≤ price p ↔ 1 ≤ prefixCap p ∨ 1 ≤ suffixCap p p.R := by
  have r := p.row
  unfold prefixCap suffixCap
  rw [Int.le_ediv_iff_mul_le (div_pos p).2, Int.le_ediv_iff_mul_le (div_pos p).1]
  unfold price lim rise fall
  by_cases hc : cap0 p ≤ cap1 p
  · rw [show max (cap0 p) (cap1 p) = cap1 p by omega,
        show min (cap0 p) (cap1 p) = cap0 p by omega,
        show max 0 (cap1 p - cap0 p) = cap1 p - cap0 p by omega,
        show max 0 (cap0 p - cap1 p) = 0 by omega]
    have := Int.mul_nonneg (show 0 ≤ p.R-1 by omega) (Int.sub_nonneg.mpr hc)
    grind
  · rw [show max (cap0 p) (cap1 p) = cap0 p by omega,
        show min (cap0 p) (cap1 p) = cap1 p by omega,
        show max 0 (cap1 p - cap0 p) = 0 by omega,
        show max 0 (cap0 p - cap1 p) = cap0 p - cap1 p by omega]
    have := Int.mul_nonneg (show 0 ≤ p.R-1 by omega) (show 0 ≤ cap0 p - cap1 p by omega)
    grind

theorem initial_le {s : Int} (hs : 0 ≤ s) (hs' : s < p.R) :
    initialCap p s ≤ max (prefixCap p) (suffixCap p p.R) := by
  have nz := (cap_range p hs hs').2.2
  let z := p.R-s
  have h0 : 0 ≤ z-initialCap p s := by unfold initialCap z; omega
  have h1 : z-initialCap p s ≤ z := by omega
  have h2 : z ≤ p.R := by unfold z; omega
  have h3 : Compatible p (z-initialCap p s) z := by
    apply (suffix_iff p h1).mpr
    unfold initialCap z
    omega
  have := row_span p h0 h1 h2 h3
  omega

theorem exact_threshold {s N : Int} (hs : 0 ≤ s) (hs' : s < p.R)
    (room : 3*p.R ≤ N) :
    (∀ e f, s < e → e ≤ f → f ≤ N → Confuse p (occ p s e) (occ p s f) → e = f)
      ↔ price p < p.G := by
  have z := cap_range p hs hs'
  have q := price_iff p
  constructor
  · intro unique
    by_cases thin : prefixCap p < p.R
    · obtain ⟨e,f,he,hf,hN,hd,conf⟩ := span_attained p hs hs' room thin
      have := unique e f he hf hN conf
      unfold span at hd
      omega
    · have b := (narrow_iff p).mp (by omega)
      have t := unique (s+1) (s+2) (by omega) (by omega) (by omega)
        (broad_all p (by omega) (by omega) b)
      omega
  · intro good e f he hf _ conf
    have h := initial_le p hs hs'
    have d := span_upper p hs hs' he hf (by omega) conf
    unfold span at d
    omega

-- At the unit-gain 1/512 ambiguity boundary the middle integer can be infeasible.
-- Observations are multiplied by 512, with the two anchor readings at 0 and 512.
def holeFit (e b : Int) :=
  Near 1 b 0 ∧ Near 1 (b+512) 512 ∧
  Near 1 (b+4*min 128 e) 510 ∧ Near 1 (b+4*max 0 (e-128)) 2

theorem hole_iff (e : Int) :
    (∃ b : Int, holeFit e b) ↔ e = 127 ∨ e = 129 := by
  unfold holeFit Near
  constructor
  · rintro ⟨b,h⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨1,by omega⟩
    · exact ⟨-1,by omega⟩

end Tail

