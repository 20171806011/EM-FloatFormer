import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp absolute-error test for arbitrary reachable sets; no topology or
measurability on X, and both noise endpoints are allowed. -/

noncomputable section
namespace Receipt

variable {X Q A : Type}

/-- The sensor score before additive noise and the scalar answer may differ. -/
def Works (S : Set X) (a q : X → ℝ) (σ ε : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ r : ℝ, |r - a x| ≤ σ → |g r - q x| ≤ ε

def Safe (S : Set X) (a q : X → ℝ) (σ ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |a x - a y| ≤ 2 * σ → |q x - q y| ≤ 2 * ε

def Compatible (S : Set X) (a q : X → ℝ) (σ r : ℝ) : Set ℝ :=
  {v | ∃ x ∈ S, |r - a x| ≤ σ ∧ q x = v}

def center (F : Set ℝ) : ℝ := (sSup F + sInf F) / 2

def decode (S : Set X) (a q : X → ℝ) (σ r : ℝ) : ℝ :=
  center (Compatible S a q σ r)

/-- Adjoin zero so the same definition works for an empty, unreachable row. -/
def gaps (S : Set X) (a q : X → ℝ) (σ : ℝ) : Set ℝ :=
  {d | d = 0 ∨ ∃ x ∈ S, ∃ y ∈ S, |a x - a y| ≤ 2 * σ ∧ |q x - q y| = d}

def D (S : Set X) (a q : X → ℝ) (σ : ℝ) : ℝ := sSup (gaps S a q σ)

variable {S : Set X} {a q : X → ℝ} {σ ε : ℝ} {g : ℝ → ℝ}

theorem overlap {x y : ℝ} :
    (∃ r : ℝ, |r - x| ≤ σ ∧ |r - y| ≤ σ) ↔ |x - y| ≤ 2 * σ := by
  constructor
  · rintro ⟨r, hr, hs⟩
    rw [abs_sub_comm] at hr
    linarith [abs_sub_le x r y]
  · intro h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    refine ⟨(x + y) / 2, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem sound (h : Works S a q σ ε g) : Safe S a q σ ε := by
  intro x hx y hy hxy
  obtain ⟨r, hx', hy'⟩ := overlap.mpr hxy
  exact overlap.mp ⟨g r, h x hx r hx', h y hy r hy'⟩

/-- Even for nonclosed nonmeasurable fibers, the actual infimum and supremum
give a single radius-ε answer; no extremizing witnesses are needed. -/
theorem center_bound {F : Set ℝ} {z : ℝ} (hz : z ∈ F)
    (h : ∀ v ∈ F, ∀ w ∈ F, |v - w| ≤ 2 * ε) : |center F - z| ≤ ε := by
  have hU : BddAbove F := by
    refine ⟨z + 2 * ε, ?_⟩
    intro v hv
    linarith [(abs_le.mp (h v hv z hz)).2]
  have hL : BddBelow F := by
    refine ⟨z - 2 * ε, ?_⟩
    intro v hv
    linarith [(abs_le.mp (h v hv z hz)).1]
  have span : sSup F ≤ sInf F + 2 * ε := by
    apply csSup_le ⟨z,hz⟩
    intro v hv
    have H : v - 2 * ε ≤ sInf F := by
      apply le_csInf ⟨z,hz⟩
      intro w hw
      linarith [(abs_le.mp (h v hv w hw)).2]
    linarith
  unfold center
  rw [abs_le]
  constructor <;> linarith [csInf_le hL hz, le_csSup hU hz]

theorem midpoint (h : Safe S a q σ ε) : Works S a q σ ε (decode S a q σ) := by
  intro x hx r hr
  apply center_bound (F := Compatible S a q σ r) ⟨x, hx, hr, rfl⟩
  rintro v ⟨x',hx',hr', rfl⟩ w ⟨y',hy',hs',rfl⟩
  exact h x' hx' y' hy' (overlap.mp ⟨r,hr',hs'⟩)

theorem safe_iff :
    (∃ g, Works S a q σ ε g) ↔ Safe S a q σ ε :=
  ⟨fun ⟨_,h⟩ => sound h, fun h => ⟨_,midpoint h⟩⟩

theorem gaps_bounded (hb : ∃ M : ℝ, ∀ x ∈ S, |q x| ≤ M) :
    BddAbove (gaps S a q σ) := by
  obtain ⟨M,h⟩ := hb
  refine ⟨max 0 (2 * M), ?_⟩
  rintro d (rfl | ⟨x,hx,y,hy,_,rfl⟩)
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    rw [abs_le]
    obtain ⟨hx1,hx2⟩ := abs_le.mp (h x hx)
    obtain ⟨hy1,hy2⟩ := abs_le.mp (h y hy)
    constructor <;> linarith

theorem radius_nonneg (hb : ∃ M : ℝ, ∀ x ∈ S, |q x| ≤ M) :
    0 ≤ D S a q σ / 2 := by
  have h : 0 ≤ D S a q σ := le_csSup (gaps_bounded hb) (Or.inl rfl)
  linarith

theorem sharp (hb : ∃ M : ℝ, ∀ x ∈ S, |q x| ≤ M) (he : 0 ≤ ε) :
    (∃ g, Works S a q σ ε g) ↔ D S a q σ / 2 ≤ ε := by
  rw [safe_iff]
  constructor
  · intro h
    have hD : D S a q σ ≤ 2 * ε := by
      apply csSup_le ⟨0,Or.inl rfl⟩
      rintro d (rfl | ⟨x,hx,y,hy,hxy,rfl⟩)
      · linarith
      · exact h x hx y hy hxy
    linarith
  · intro h x hx y hy hxy
    have b : |q x - q y| ≤ D S a q σ :=
      le_csSup (gaps_bounded hb) (Or.inr ⟨x,hx,y,hy,hxy,rfl⟩)
    linarith

theorem optimum (hb : ∃ M : ℝ, ∀ x ∈ S, |q x| ≤ M) :
    Works S a q σ (D S a q σ / 2) (decode S a q σ) :=
  midpoint (safe_iff.mp ((sharp hb (radius_nonneg hb)).mpr le_rfl))

section Menu
variable [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q]

def small {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty f

def large {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem small_le (f : A → ℝ) : small f ≤ ε ↔ ∃ a, f a ≤ ε := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i,hi⟩
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans hi

theorem large_le (f : Q → ℝ) : large f ≤ ε ↔ ∀ i, f i ≤ ε := by
  constructor
  · intro h i
    exact (Finset.le_sup' _ (Finset.mem_univ i)).trans h
  · intro h
    exact Finset.sup'_le _ _ (fun i _ => h i)

variable (probe : A → X → ℝ) (ask : Q → X → ℝ)

/-- One action must work for every challenge, with that action fixed
before the challenge but one common decoder table indexed by it. -/
theorem pre (hb : ∀ j, ∃ M : ℝ, ∀ x ∈ S, |ask j x| ≤ M) (he : 0 ≤ ε) :
    (∃ i : A, ∃ g : Q → ℝ → ℝ, ∀ j, Works S (probe i) (ask j) σ ε (g j)) ↔
      small (fun i => large (fun j => D S (probe i) (ask j) σ / 2)) ≤ ε := by
  rw [small_le]
  constructor
  · rintro ⟨i,g,h⟩
    exact ⟨i, (large_le _).mpr fun j => (sharp (hb j) he).mp ⟨g j, h j⟩⟩
  · rintro ⟨i,h⟩
    refine ⟨i, fun j => decode S (probe i) (ask j) σ, ?_⟩
    intro j
    exact midpoint (safe_iff.mp ((sharp (hb j) he).mpr ((large_le _).mp h j)))

/-- The action may use the challenge, but never a hidden history. -/
theorem post (hb : ∀ j, ∃ M : ℝ, ∀ x ∈ S, |ask j x| ≤ M) (he : 0 ≤ ε) :
    (∃ s : Q → A, ∃ g : Q → ℝ → ℝ, ∀ j, Works S (probe (s j)) (ask j) σ ε (g j)) ↔
      large (fun j => small (fun i => D S (probe i) (ask j) σ / 2)) ≤ ε := by
  rw [large_le]
  constructor
  · rintro ⟨s,g,h⟩ j
    exact (small_le _).mpr ⟨s j, (sharp (hb j) he).mp ⟨g j,h j⟩⟩
  · intro h
    have sel : ∀ j, ∃ i, D S (probe i) (ask j) σ / 2 ≤ ε :=
      fun j => (small_le _).mp (h j)
    choose s hs using sel
    refine ⟨s, fun j => decode S (probe (s j)) (ask j) σ, ?_⟩
    intro j
    exact midpoint (safe_iff.mp ((sharp (hb j) he).mpr (hs j)))

end Menu
end Receipt

#print axioms Receipt.overlap
#print axioms Receipt.sound
#print axioms Receipt.center_bound
#print axioms Receipt.midpoint
#print axioms Receipt.safe_iff
#print axioms Receipt.gaps_bounded
#print axioms Receipt.radius_nonneg
#print axioms Receipt.sharp
#print axioms Receipt.optimum
#print axioms Receipt.small_le
#print axioms Receipt.large_le
#print axioms Receipt.pre
#print axioms Receipt.post

