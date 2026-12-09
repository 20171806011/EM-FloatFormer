import Std
namespace NoisyBridge

/-- Three relevant lifts; used only on differences of canonical or short-arc reps. -/
def Near (m e d : Int) : Prop :=
  (-e ≤ d ∧ d ≤ e) ∨ (-e ≤ d-m ∧ d-m ≤ e) ∨ (-e ≤ d+m ∧ d+m ≤ e)

def misses {α : Type} (good : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if good x then 0 else 1) + misses good xs

theorem two_cover {α : Type} (u v : α → Bool) (rows : List α)
    (h : ∀ x ∈ rows, ¬(u x = true ∧ v x = true)) :
    rows.length ≤ misses u rows + misses v rows := by
  induction rows with
  | nil => simp [misses]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (by intro t ht; exact h t (by simp [ht]))
    cases hx : u x <;> cases hy : v x <;> simp_all [misses] <;> omega

theorem three_cover {α : Type} (u v w : α → Bool) (rows : List α)
    (h : ∀ x ∈ rows, ¬(u x = true ∧ v x = true ∧ w x = true)) :
    rows.length ≤ misses u rows + misses v rows + misses w rows := by
  induction rows with
  | nil => simp [misses]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (by intro t ht; exact h t (by simp [ht]))
    cases hx : u x <;> cases hy : v x <;> cases hz : w x <;>
      simp_all [misses] <;> omega

theorem common_pair {α : Type} (u v : α → Bool) (rows : List α) (f : Nat)
    (hu : misses u rows ≤ f) (hv : misses v rows ≤ f) (hq : 2*f < rows.length) :
    ∃ x ∈ rows, u x = true ∧ v x = true := by
  apply Classical.byContradiction
  intro h
  have c := two_cover u v rows (by intro x hx tuv; exact h ⟨x,hx,tuv⟩)
  omega

theorem common_triple {α : Type} (u v w : α → Bool) (rows : List α) (f : Nat)
    (hu : misses u rows ≤ f) (hv : misses v rows ≤ f) (hw : misses w rows ≤ f)
    (hq : 3*f < rows.length) :
    ∃ x ∈ rows, u x = true ∧ v x = true ∧ w x = true := by
  apply Classical.byContradiction
  intro h
  have c := three_cover u v w rows (by intro x hx tuv; exact h ⟨x,hx,tuv⟩)
  omega

/-- Anchor is 0; a,b are the extreme lifts in [-2e,2e]. -/
theorem majority_span (m e a b : Int) (hm : 6*e < m)
    (ha : -2*e ≤ a ∧ a ≤ 0) (hb : 0 ≤ b ∧ b ≤ 2*e)
    (hd : Near m (2*e) (b-a)) : b-a ≤ 2*e := by
  unfold Near at hd
  omega

/-- t is a shared good report for 0,a,b, lifted within e of 0. -/
theorem strong_majority_span (m e a b t : Int) (hm : 4*e < m)
    (ht : -e ≤ t ∧ t ≤ e) (ha : -2*e ≤ a ∧ a ≤ 0) (hb : 0 ≤ b ∧ b ≤ 2*e)
    (h1 : Near m e (a-t)) (h2 : Near m e (b-t)) : b-a ≤ 2*e := by
  unfold Near at h1 h2
  omega

theorem integer_center (e a b x : Int) (hab : b-a ≤ 2*e) (hx : a ≤ x ∧ x ≤ b) :
    -e ≤ x-(a+e) ∧ x-(a+e) ≤ e := by omega

/-- Exact erosion of a proper modular integer interval [0,w] by [-e,e]. -/
theorem proper_arc_erosion (m e w u : Int) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hm : w+1 < m) (hu : 0 ≤ u ∧ u < m) :
    (∀ v : Int, -e ≤ v → v ≤ e → (u+v)%m ≤ w) ↔ (e ≤ u ∧ u ≤ w-e) := by
  constructor
  · intro h
    have h0 := h 0 (by omega) he
    rw [Int.add_zero, Int.emod_eq_of_lt hu.1 hu.2] at h0
    constructor
    · apply Classical.byContradiction
      intro hn
      have hneg := h (-u-1) (by omega) (by omega)
      have hmul : (-1:Int)%m = m-1 := by
        have hh := Int.add_emod (-1) m m
        rw [Int.emod_self, Int.add_zero, Int.emod_emod] at hh
        rw [Int.emod_eq_of_lt (by omega : 0 ≤ (-1:Int)+m) (by omega : (-1:Int)+m < m)] at hh
        omega
      rw [show u+(-u-1) = -1 by omega, hmul] at hneg
      omega
    · apply Classical.byContradiction
      intro hn
      have hpos := h (w+1-u) (by omega) (by omega)
      rw [show u+(w+1-u) = w+1 by omega,
          Int.emod_eq_of_lt (by omega : 0 ≤ w+1) hm] at hpos
      omega
  · intro h v hv1 hv2
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ u+v) (by omega : u+v < m)]
    omega

/-- Quantize old x and estimated bridge t, not the true new phase. -/
theorem noisy_interval_code (r e loA hiA loB hiB x t y : Int)
    (hx : loA ≤ x ∧ x ≤ hiA) (ht : loB ≤ t ∧ t ≤ hiB)
    (hy : -e ≤ y-t ∧ y-t ≤ e) (hs : (hiA-loA)+(hiB-loB) ≤ 2*(r-e)) :
    -r ≤ x+y-(loA+loB+r-e) ∧ x+y-(loA+loB+r-e) ≤ r := by omega

/-- No integer decoder radius R<2e covers the three witness truths on the 6e-circle. -/
theorem three_truth_obstruction (e t R : Int)
    (ht : 0 ≤ t ∧ t < 6*e) (hr : R < 2*e) :
    ¬(Near (6*e) R t ∧ Near (6*e) R (t-2*e) ∧ Near (6*e) R (t-4*e)) := by
  unfold Near
  omega

theorem three_truth_upper (e : Int) (he : 0 ≤ e) :
    Near (6*e) (2*e) 0 ∧ Near (6*e) (2*e) (0-2*e) ∧ Near (6*e) (2*e) (0-4*e) := by
  unfold Near
  omega

/-- Groups of f,f,q-2f copies of e,3e,5e. Each truth rejects only one group. -/
theorem group_counts (q f : Nat) (h1 : 2*f < q) (h2 : q ≤ 3*f) :
    0 < q-2*f ∧ q-2*f ≤ f ∧ f+f+(q-2*f)=q := by omega

/-- Geometry of the 3x3 witness matrix, rows truths (0,2e,4e), columns reports (e,3e,5e). -/
theorem witness_incidence (e : Int) (he : 0 < e) :
    (Near (6*e) e e ∧ ¬Near (6*e) e (3*e) ∧ Near (6*e) e (5*e)) ∧
    (Near (6*e) e (e-2*e) ∧ Near (6*e) e (3*e-2*e) ∧ ¬Near (6*e) e (5*e-2*e)) ∧
    (¬Near (6*e) e (e-4*e) ∧ Near (6*e) e (3*e-4*e) ∧ Near (6*e) e (5*e-4*e)) := by
  unfold Near
  omega

/-- Circular radius-r target; integer representatives need not be canonical. -/
def Ball (m r x c : Int) : Prop := (x-(c-r))%m ≤ 2*r

theorem right_residue (m a b : Int) : (a%m+b)%m = (a+b)%m := by
  rw [Int.add_emod (a%m) b, Int.emod_emod, ← Int.add_emod a b]

/-- Receiving only a center with an unknown bounded shared bias costs exactly e ticks. -/
theorem erode_ball (m r e x c : Int) (hr : 0 ≤ r) (he : 0 ≤ e) (hm : 2*r+1 < m) :
    (∀ v, -e ≤ v → v ≤ e → Ball m r (x+v) c) ↔
      (e ≤ r ∧ Ball m (r-e) x c) := by
  let u := (x-(c-r))%m
  have hu : 0 ≤ u ∧ u < m :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have eqv (v : Int) : (u+v)%m = ((x+v)-(c-r))%m := by
    dsimp [u]
    rw [right_residue]
    congr 1
    omega
  have dec : (∀ v, -e ≤ v → v ≤ e → Ball m r (x+v) c) ↔ (e ≤ u ∧ u ≤ 2*r-e) := by
    rw [← proper_arc_erosion m e (2*r) u he (by omega) hm hu]
    simp only [eqv,Ball]
  rw [dec]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    unfold Ball
    have eq1 : (x-(c-(r-e)))%m = (u+(-e))%m := by
      rw [eqv]; congr 1; omega
    rw [eq1, Int.emod_eq_of_lt (by omega : 0 ≤ u+ -e) (by omega : u+ -e < m)]
    omega
  · rintro ⟨h1,h2⟩
    unfold Ball at h2
    let k := (x-(c-(r-e)))%m
    have hk : 0 ≤ k := Int.emod_nonneg _ (by omega)
    have hk2 : k ≤ 2*(r-e) := h2
    have ku : u = (k+e)%m := by
      dsimp [u,k]; rw [right_residue]; congr 1; omega
    rw [ku, Int.emod_eq_of_lt (by omega : 0 ≤ k+e) (by omega : k+e < m)]
    omega

theorem residue_transport (m r x y t c : Int) (h : y%m = t%m) :
    Ball m r (x+y) c ↔ Ball m r (x+t) c := by
  unfold Ball
  rw [Int.sub_emod (x+y), Int.sub_emod (x+t), Int.add_emod x y, Int.add_emod x t, h]

/-- A full reduction at the protocol level, conditional only on the diagonal and a
measurable radius-e estimator. X,Y are arbitrary old/bridge message alphabets.
Inputs are integer representatives of phase; the guaranteed performance is cyclic. -/
theorem separated_reduction {X Y O : Type} (m r e : Int) (hr : 0 ≤ r)
    (he : 0 ≤ e) (hm : 2*r+1 < m) (Valid : O → Int → Prop)
    (diag : Int → O) (est : O → Int)
    (hd : ∀ z v, -e ≤ v → v ≤ e → Valid (diag z) (z+v))
    (hs : ∀ o y, Valid o y → ∃ v, -e ≤ v ∧ v ≤ e ∧ y%m = (est o+v)%m) :
    (∃ (a : Int → X) (b : O → Y) (d : X → Y → Int),
      ∀ x o y, Valid o y → Ball m r (x+y) (d (a x) (b o))) ↔
    (e ≤ r ∧ ∃ (a : Int → X) (b : Int → Y) (d : X → Y → Int),
      ∀ x z, Ball m (r-e) (x+z) (d (a x) (b z))) := by
  constructor
  · rintro ⟨a,b,d,h⟩
    have hx (x z : Int) := (erode_ball m r e (x+z) (d (a x) (b (diag z))) hr he hm).mp
      (by intro v v1 v2
          rw [Int.add_assoc]
          exact h x (diag z) (z+v) (hd z v v1 v2))
    exact ⟨(hx 0 0).1, a, (fun z => b (diag z)), d, fun x z => (hx x z).2⟩
  · rintro ⟨hle,a,b,d,h⟩
    refine ⟨a, (fun o => b (est o)), d, ?_⟩
    intro x o y hv
    obtain ⟨v,v1,v2,hy⟩ := hs o y hv
    apply (residue_transport m r x y (est o+v) _ hy).mpr
    rw [← Int.add_assoc]
    exact (erode_ball m r e (x+est o) _ hr he hm).mpr ⟨hle, h x (est o)⟩ v v1 v2

/-- At M=6e an overlong feasible span must attain both extreme lifts. -/
theorem boundary_extremes (e a b : Int) (ha : -2*e ≤ a ∧ a ≤ 0)
    (hb : 0 ≤ b ∧ b ≤ 2*e) (h : 2*e < b-a) (hp : Near (6*e) (2*e) (b-a)) :
    a = -2*e ∧ b = 2*e := by unfold Near at hp; omega

/-- No fourth residue can accompany the three marked positions in a diameter-2e set. -/
theorem boundary_triple_only (e u : Int) (hu : 0 ≤ u ∧ u < 6*e)
    (h0 : Near (6*e) (2*e) u) (h2 : Near (6*e) (2*e) (u-2*e))
    (h4 : Near (6*e) (2*e) (u-4*e)) : u=0 ∨ u=2*e ∨ u=4*e := by
  unfold Near at *
  omega

/-- Relative to the start of [0,4e], a coset with first tick v in [0,2e)
fits iff v=0. Consequently one acceptance arc accommodates just one bad coset. -/
theorem aligned_coset (e v : Int) (hv : 0 ≤ v ∧ v < 2*e) :
    (v ≤ 4*e ∧ v+2*e ≤ 4*e ∧ v+4*e ≤ 4*e) ↔ v=0 := by omega

/-- Three distinct residue classes seed a cover of all possible center ticks, for e≥2. -/
theorem three_seed_gaps (e : Int) (he : 2 ≤ e) :
    (0 < 2*e+1 ∧ 2*e+1 < 4*e+2 ∧ 4*e+2 < 6*e) ∧
    (4*e+2)-(2*e+1) ≤ 2*e+1 ∧ 6*e-(4*e+2) ≤ 2*e+1 ∧ 2 < 2*e := by omega

#print axioms boundary_extremes
#print axioms boundary_triple_only
#print axioms aligned_coset
#print axioms three_seed_gaps

#print axioms right_residue
#print axioms erode_ball
#print axioms residue_transport
#print axioms separated_reduction

#print axioms two_cover
#print axioms three_cover
#print axioms common_pair
#print axioms common_triple
#print axioms majority_span
#print axioms strong_majority_span
#print axioms integer_center
#print axioms proper_arc_erosion
#print axioms noisy_interval_code
#print axioms three_truth_obstruction
#print axioms three_truth_upper
#print axioms group_counts
#print axioms witness_incidence
end NoisyBridge
