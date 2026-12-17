import Std

namespace DriftGuard

structure Receipt where
  clock : Int
  lo : Int
  hi : Int

def signedLag (late early : Int) : Int := max 0 (late-early)

def lowerTerm (L : Int) (p : Receipt) (t : Int) : Int :=
  p.lo - L*signedLag p.clock t

def upperTerm (L : Int) (p : Receipt) (t : Int) : Int :=
  p.hi + L*signedLag t p.clock

def low (L : Int) (base : Receipt) (xs : List Receipt) (t : Int) : Int :=
  xs.foldr (fun p a => max (lowerTerm L p t) a) (lowerTerm L base t)

def high (L : Int) (base : Receipt) (xs : List Receipt) (t : Int) : Int :=
  xs.foldr (fun p a => min (upperTerm L p t) a) (upperTerm L base t)

def Fits (d : Int → Int) (p : Receipt) : Prop :=
  p.lo ≤ d p.clock ∧ d p.clock ≤ p.hi

def Rise (L : Int) (d : Int → Int) : Prop :=
  ∀ s t, s ≤ t → d s ≤ d t ∧ d t - d s ≤ L*(t-s)

theorem lowerLag_bounds (a s t : Int) (h : s ≤ t) :
    0 ≤ signedLag a s - signedLag a t ∧
      signedLag a s - signedLag a t ≤ t-s := by
  unfold signedLag
  omega

theorem upperLag_bounds (a s t : Int) (h : s ≤ t) :
    0 ≤ signedLag t a - signedLag s a ∧
      signedLag t a - signedLag s a ≤ t-s := by
  unfold signedLag
  omega

theorem lowerTerm_rise (L : Int) (Lp : 0 ≤ L) (p : Receipt) :
    Rise L (lowerTerm L p) := by
  intro s t hs
  obtain ⟨h1,h2⟩ := lowerLag_bounds p.clock s t hs
  have p1 := Int.mul_le_mul_of_nonneg_left h1 Lp
  have p2 := Int.mul_le_mul_of_nonneg_left h2 Lp
  simp only [Int.mul_zero, Int.mul_sub] at p1 p2
  simp only [lowerTerm, Int.mul_sub]
  omega

theorem upperTerm_rise (L : Int) (Lp : 0 ≤ L) (p : Receipt) :
    Rise L (upperTerm L p) := by
  intro s t hs
  obtain ⟨h1,h2⟩ := upperLag_bounds p.clock s t hs
  have p1 := Int.mul_le_mul_of_nonneg_left h1 Lp
  have p2 := Int.mul_le_mul_of_nonneg_left h2 Lp
  simp only [Int.mul_zero, Int.mul_sub] at p1 p2
  simp only [upperTerm, Int.mul_sub]
  omega

theorem bounded_max (L : Int) (f g : Int → Int) (h : Rise L f) (h' : Rise L g) :
    Rise L (fun t => max (f t) (g t)) := by
  intro s t hs
  have h1 := h s t hs
  have h2 := h' s t hs
  dsimp
  omega

theorem bounded_min (L : Int) (f g : Int → Int) (h : Rise L f) (h' : Rise L g) :
    Rise L (fun t => min (f t) (g t)) := by
  intro s t hs
  have h1 := h s t hs
  have h2 := h' s t hs
  dsimp
  omega

theorem low_rises (L : Int) (Lp : 0 ≤ L) (base : Receipt) (xs : List Receipt) :
    Rise L (low L base xs) := by
  induction xs with
  | nil => exact lowerTerm_rise L Lp base
  | cons p ps ih => exact bounded_max L _ _ (lowerTerm_rise L Lp p) ih

theorem high_rises (L : Int) (Lp : 0 ≤ L) (base : Receipt) (xs : List Receipt) :
    Rise L (high L base xs) := by
  induction xs with
  | nil => exact upperTerm_rise L Lp base
  | cons p ps ih => exact bounded_min L _ _ (upperTerm_rise L Lp p) ih

theorem single_lower_below_low (L : Int) (base : Receipt) (xs : List Receipt)
    (t : Int) (p : Receipt) (mem : p ∈ base :: xs) :
    lowerTerm L p t ≤ low L base xs t := by
  induction xs with
  | nil =>
    have eq : p = base := by simpa using mem
    subst p
    exact Int.le_refl _
  | cons b bs ih =>
    have hmem : p = b ∨ p ∈ base :: bs := by
      rcases List.mem_cons.mp mem with eq | mm
      · exact Or.inr (by simp [eq])
      · rcases List.mem_cons.mp mm with eq | tt
        · exact Or.inl eq
        · exact Or.inr (by simp [tt])
    change lowerTerm L p t ≤ max (lowerTerm L b t) (low L base bs t)
    rcases hmem with eq | hm
    · subst p
      omega
    · have h0 := ih hm
      omega

theorem high_below_single_upper (L : Int) (base : Receipt) (xs : List Receipt)
    (t : Int) (p : Receipt) (mem : p ∈ base :: xs) :
    high L base xs t ≤ upperTerm L p t := by
  induction xs with
  | nil =>
    have eq : p = base := by simpa using mem
    subst p
    exact Int.le_refl _
  | cons b bs ih =>
    have hmem : p = b ∨ p ∈ base :: bs := by
      rcases List.mem_cons.mp mem with eq | mm
      · exact Or.inr (by simp [eq])
      · rcases List.mem_cons.mp mm with eq | tt
        · exact Or.inl eq
        · exact Or.inr (by simp [tt])
    change min (upperTerm L b t) (high L base bs t) ≤ upperTerm L p t
    rcases hmem with eq | hm
    · subst p
      omega
    · have h0 := ih hm
      omega

theorem low_le_iff (L : Int) (base : Receipt) (xs : List Receipt) (t k : Int) :
    low L base xs t ≤ k ↔
      ∀ p, p ∈ base :: xs → lowerTerm L p t ≤ k := by
  constructor
  · intro h p hp
    exact Int.le_trans (single_lower_below_low L base xs t p hp) h
  · intro h
    induction xs with
    | nil => exact h base (by simp)
    | cons p ps ih =>
      have hp := h p (by simp)
      have hn := ih (fun q hq => h q (by
        rcases List.mem_cons.mp hq with e | hh
        · simp [e]
        · simp [hh]))
      change max (lowerTerm L p t) (low L base ps t) ≤ k
      omega

theorem le_high_iff (L : Int) (base : Receipt) (xs : List Receipt) (t k : Int) :
    k ≤ high L base xs t ↔
      ∀ p, p ∈ base :: xs → k ≤ upperTerm L p t := by
  constructor
  · intro h p hp
    exact Int.le_trans h (high_below_single_upper L base xs t p hp)
  · intro h
    induction xs with
    | nil => exact h base (by simp)
    | cons p ps ih =>
      have hp := h p (by simp)
      have hn := ih (fun q hq => h q (by
        rcases List.mem_cons.mp hq with e | hh
        · simp [e]
        · simp [hh]))
      change k ≤ min (upperTerm L p t) (high L base ps t)
      omega

def NoConflict (L : Int) (base : Receipt) (xs : List Receipt) : Prop :=
  ∀ p q, p ∈ base :: xs → q ∈ base :: xs →
    p.lo - L*signedLag p.clock q.clock ≤ q.hi

theorem lower_receipts_fit (L : Int) (base : Receipt) (xs : List Receipt)
    (h : NoConflict L base xs) :
    ∀ q, q ∈ base :: xs → Fits (low L base xs) q := by
  intro q mq
  constructor
  · have chk := single_lower_below_low L base xs q.clock q mq
    simp [lowerTerm, signedLag] at chk
    exact chk
  · exact (low_le_iff L base xs q.clock q.hi).mpr (fun p mp => h p q mp mq)

theorem upper_receipts_fit (L : Int) (base : Receipt) (xs : List Receipt)
    (h : NoConflict L base xs) :
    ∀ q, q ∈ base :: xs → Fits (high L base xs) q := by
  intro q mq
  constructor
  · apply (le_high_iff L base xs q.clock q.lo).mpr
    intro p mp
    have chk := h q p mq mp
    simp only [upperTerm]
    omega
  · have chk := high_below_single_upper L base xs q.clock q mq
    simp [upperTerm, signedLag] at chk
    exact chk

theorem directional_growth (L : Int) (d : Int → Int) (h : Rise L d) (s t : Int) :
    d t - d s ≤ L*signedLag t s := by
  by_cases hs : s ≤ t
  · have h0 : signedLag t s = t-s := by unfold signedLag; omega
    rw [h0]
    exact (h s t hs).2
  · have hh := (h t s (by omega)).1
    have h0 : signedLag t s = 0 := by unfold signedLag; omega
    simp [h0]
    omega

theorem fits_between_envelopes (L : Int) (d : Int → Int) (rise : Rise L d)
    (base : Receipt) (xs : List Receipt) (fit : ∀ p, p ∈ base :: xs → Fits d p)
    (t : Int) : low L base xs t ≤ d t ∧ d t ≤ high L base xs t := by
  constructor
  · apply (low_le_iff L base xs t (d t)).mpr
    intro p hp
    have f := (fit p hp).1
    have h := directional_growth L d rise t p.clock
    simp only [lowerTerm]
    omega
  · apply (le_high_iff L base xs t (d t)).mpr
    intro p hp
    have f := (fit p hp).2
    have h := directional_growth L d rise p.clock t
    simp only [upperTerm]
    omega

theorem envelopes_consistency (L : Int) (Lp : 0 ≤ L) (base : Receipt) (xs : List Receipt) :
    (∃ d, Rise L d ∧ ∀ p, p ∈ base :: xs → Fits d p) ↔ NoConflict L base xs := by
  constructor
  · rintro ⟨d,dr,df⟩ p q mp mq
    have l := (df p mp).1
    have u := (df q mq).2
    have h := directional_growth L d dr q.clock p.clock
    omega
  · intro h
    exact ⟨low L base xs, low_rises L Lp base xs, lower_receipts_fit L base xs h⟩

theorem constant_rises (L value : Int) (Lp : 0 ≤ L) :
    Rise L (fun _ => value) := by
  intro s t st
  simp only [Int.le_refl, Int.sub_self, true_and]
  exact Int.mul_nonneg Lp (by omega)

theorem each_endpoint_and_interior_possible (L : Int) (Lp : 0 ≤ L)
    (base : Receipt) (xs : List Receipt) (ok : NoConflict L base xs) (t v : Int) :
    (∃ d, Rise L d ∧ (∀ p, p ∈ base :: xs → Fits d p) ∧ d t = v) ↔
      low L base xs t ≤ v ∧ v ≤ high L base xs t := by
  constructor
  · rintro ⟨d,r,f,e⟩
    rw [←e]
    exact fits_between_envelopes L d r base xs f t
  · intro b
    let d : Int → Int := fun u => max (low L base xs u) (min (high L base xs u) v)
    have dr : Rise L d := bounded_max L _ _ (low_rises L Lp base xs)
      (bounded_min L _ _ (high_rises L Lp base xs) (constant_rises L v Lp))
    refine ⟨d, dr, ?_, ?_⟩
    · intro p hp
      have l := lower_receipts_fit L base xs ok p hp
      have h := upper_receipts_fit L base xs ok p hp
      unfold Fits at l h ⊢
      dsimp [d]
      omega
    · dsimp [d]
      omega

theorem lower_past (L : Int) (p : Receipt) (t : Int) (h : p.clock≤t) :
    lowerTerm L p t = p.lo := by
  have h0 : signedLag p.clock t = 0 := by unfold signedLag; omega
  simp [lowerTerm,h0]

theorem upper_past (L : Int) (p : Receipt) (t : Int) (h : p.clock≤t) :
    upperTerm L p t = L*t + (p.hi-L*p.clock) := by
  have h0 : signedLag t p.clock = t-p.clock := by unfold signedLag; omega
  simp [upperTerm,h0,Int.mul_sub]
  omega

theorem hard_pair_gap (upper τ γ grow : Int) (h : τ+γ-grow ≤ upper) :
    max (min upper τ) (τ+γ-grow) - min upper τ = max 0 (γ-grow) := by
  omega

theorem common_report_at_overlap (safe stale e : Int) (he : 0 ≤ e)
    (ord : safe ≤ stale) (gap : stale-safe ≤ 2*e) :
    ∃ z : Int, safe-e ≤ z ∧ z ≤ safe+e ∧ stale-e ≤ z ∧ z ≤ stale+e := by
  refine ⟨max safe (stale-e), ?_⟩
  omega

theorem one_bit_guard (τ γ grow e safeReport staleReport : Int)
    (budget : grow+2*e < γ) (lo : safeReport ≤ τ+e)
    (hi : τ+γ-grow-e ≤ staleReport) :
    2*safeReport < 2*τ+γ-grow ∧ 2*τ+γ-grow < 2*staleReport := by
  omega

theorem shared_offset_cancels (old now bias oldError newError u v : Int)
    (ho : old = u+bias+oldError) (hn : now = v+bias+newError) :
    now-old = v-u+(newError-oldError) := by
  omega

def status (l u q : Int) : Int :=
  if u ≤ q then 0 else if q < l then 1 else 2

theorem status_safe_iff (l u q : Int) : status l u q = 0 ↔ u ≤ q := by
  unfold status
  split
  · omega
  · split <;> omega

theorem status_stale_iff (l u q : Int) (h : l ≤ u) :
    status l u q = 1 ↔ q < l := by
  unfold status
  split
  · omega
  · split <;> omega

theorem freshness_statuses_identify_endpoints (l u l' u' : Int)
    (ok : l ≤ u) (ok' : l' ≤ u') (eq : ∀ q, status l u q = status l' u' q) :
    l = l' ∧ u = u' := by
  have eU (q : Int) : (u ≤ q) ↔ (u' ≤ q) := by
    rw [← status_safe_iff l u q, ← status_safe_iff l' u' q, eq q]
  have eL (q : Int) : (q < l) ↔ (q < l') := by
    rw [← status_stale_iff l u q ok, ← status_stale_iff l' u' q ok', eq q]
  have h1 := (eU u).mp (Int.le_refl u)
  have h2 := (eU u').mpr (Int.le_refl u')
  have h3 (h : l < l') := (eL l).mpr h
  have h4 (h : l' < l) := (eL l').mp h
  constructor <;> omega

#print axioms lowerLag_bounds
#print axioms upperLag_bounds
#print axioms lowerTerm_rise
#print axioms upperTerm_rise
#print axioms bounded_max
#print axioms bounded_min
#print axioms low_rises
#print axioms high_rises
#print axioms single_lower_below_low
#print axioms high_below_single_upper
#print axioms low_le_iff
#print axioms le_high_iff
#print axioms lower_receipts_fit
#print axioms upper_receipts_fit
#print axioms directional_growth
#print axioms fits_between_envelopes
#print axioms envelopes_consistency
#print axioms constant_rises
#print axioms each_endpoint_and_interior_possible
#print axioms lower_past
#print axioms upper_past
#print axioms hard_pair_gap
#print axioms common_report_at_overlap
#print axioms one_bit_guard
#print axioms shared_offset_cancels
#print axioms status_safe_iff
#print axioms status_stale_iff
#print axioms freshness_statuses_identify_endpoints

end DriftGuard

