import Cut

/- Closed-loop weighted transitions and moment preservation. All sums finite. -/
namespace CausalGate
set_option maxHeartbeats 3000000

def avg {α : Type} (xs : List α) (p f : α → Rat) : Rat :=
  tot xs (fun x => p x * f x)

def law {α : Type} (xs : List α) (p : α → Rat) : Prop :=
  (∀ x ∈ xs, 0 ≤ p x) ∧ tot xs p = 1

theorem avg_const {α : Type} (xs : List α) (p : α → Rat) (r : Rat)
    (hp : law xs p) : avg xs p (fun _ => r) = r := by
  have hh := hp.2
  unfold avg
  have ht := tot_congr xs (fun x => p x * r) (fun x => r * p x) (fun _ _ => by grind)
  rw [ht,tot_scale,hh]; grind

theorem avg_mono {α : Type} (xs : List α) (p f g : α → Rat) (hp : law xs p)
    (h : ∀ x ∈ xs, f x ≤ g x) : avg xs p f ≤ avg xs p g := by
  exact tot_mono xs _ _ (fun x hx => Rat.mul_le_mul_of_nonneg_left (h x hx) (hp.1 x hx))

theorem avg_add {α : Type} (xs : List α) (p f g : α → Rat) :
    avg xs p (fun x => f x + g x) = avg xs p f + avg xs p g := by
  induction xs with
  | nil => unfold avg; simp only [tot]; grind
  | cons x xs ih => unfold avg at *; simp only [tot]; grind

theorem avg_affine {α : Type} (xs : List α) (p f : α → Rat) (a b : Rat)
    (hp : law xs p) :
    avg xs p (fun x => a + b * f x) = a + b * avg xs p f := by
  rw [avg_add,avg_const _ _ _ hp]
  have h := tot_congr xs (fun x => p x*(b*f x)) (fun x => b*(p x*f x)) (fun _ _ => by grind)
  unfold avg
  rw [h,tot_scale]

theorem avg_range {α : Type} (xs : List α) (p f : α → Rat) (hp : law xs p)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg xs p f ∧ avg xs p f ≤ 1 := by
  have h₁ := avg_mono xs p (fun _ => 0) f hp (fun x _ => (h x).1)
  have h₂ := avg_mono xs p f (fun _ => 1) hp (fun x _ => (h x).2)
  rw [avg_const _ _ _ hp] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem avg_shift {α : Type} (xs : List α) (p f g : α → Rat) (r : Rat)
    (hp : law xs p) (h : ∀ x, f x ≤ g x + r) :
    avg xs p f ≤ avg xs p g + r := by
  have hb := avg_mono xs p f (fun x => g x + r) hp (fun x _ => h x)
  rw [avg_add,avg_const _ _ _ hp] at hb
  exact hb

/-- A port moment vector is contracted against an arbitrary list of latent coefficients. -/
theorem moment_gate {D J : Type} (degrees : List D) (ports : List J)
    (coeff : J → D → Rat) (m n : J → D → Rat)
    (h : ∀ j ∈ ports, ∀ k ∈ degrees, m j k = n j k) :
    tot ports (fun j => tot degrees (fun k => coeff j k * m j k)) =
    tot ports (fun j => tot degrees (fun k => coeff j k * n j k)) := by
  apply tot_congr
  intro j hj
  apply tot_congr
  intro k hk
  rw [h j hj k hk]

theorem port_budget {J : Type} (ports : List J) (a b : J → Rat) (e : Rat)
    (h : ∀ j ∈ ports, a j - b j ≤ e) :
    tot ports a - tot ports b ≤ tot ports (fun _ => e) := by
  rw [← tot_sub]
  exact tot_mono _ _ _ h

structure PairStep (X : Type) where
  nodes : List X
  source : X → X → Rat
  target : X → X → Rat
  srcLaw : ∀ x, law nodes (source x)
  tgtLaw : ∀ x, law nodes (target x)
  err : Rat
  cover : ∀ (x : X) (v : X → Rat), (∀ z, 0 ≤ v z ∧ v z ≤ 1) →
    avg nodes (source x) v ≤ avg nodes (target x) v + err

def rollout {X : Type} (which : Bool) (f : X → Rat) (xs : List (PairStep X)) (x : X) : Rat :=
  match xs with
  | [] => f x
  | a::as => avg a.nodes (if which then a.source x else a.target x) (rollout which f as)

theorem rollout_bound {X : Type} (which : Bool) (f : X → Rat)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (xs : List (PairStep X)) :
    ∀ x, 0 ≤ rollout which f xs x ∧ rollout which f xs x ≤ 1 := by
  induction xs with
  | nil => exact hf
  | cons a as ih =>
    intro x
    simp only [rollout]
    apply avg_range _ _ _ _ ih
    cases which
    · exact a.tgtLaw x
    · exact a.srcLaw x

theorem causal_transfer {X : Type} (f : X → Rat)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (xs : List (PairStep X)) :
    ∀ x, rollout true f xs x ≤ rollout false f xs x + tot xs PairStep.err := by
  induction xs with
  | nil => intro x; simp only [rollout,tot]; grind
  | cons a as ih =>
    intro x
    have hs := avg_shift a.nodes (a.source x) _ _ _ (a.srcLaw x) ih
    have ht := a.cover x _ (rollout_bound false f hf as)
    simp only [rollout,tot,↓reduceIte,Bool.false_eq_true]
    grind

/-- A grid controller evaluates on the same true law. The benchmark's own
    advantage contributes on one side only. -/
theorem grid_regret (loss ref fineRef e : Rat)
    (h : ref ≤ fineRef) (h' : fineRef ≤ ref + e) :
    loss - fineRef ≤ loss - ref ∧ loss - ref ≤ loss - fineRef + e := by grind

theorem compiled_regret (loss gridLoss ref gridRef d : Rat)
    (h : ref ≤ gridRef) (h' : gridLoss ≤ loss + d) :
    gridLoss - gridRef ≤ loss - ref + d := by grind

/-- Matching both strictly noisy affine laws forces equal mass and a zero first moment. -/
theorem both_signs (u v target rho : Rat) (hr : 0 < rho)
    (hp : u + rho*v = target) (hm : u - rho*v = target) :
    u = target ∧ v = 0 := by
  have : rho*v = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with h|h
  · grind
  · grind

theorem one_piece (l r : Rat) (hl : l < r) (hm : r*r-l*l = 0) :
    l+r = 0 := by
  have h : (r-l)*(l+r) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h with t|t
  · grind
  · exact t

theorem disjoint_centers (l r s t : Rat) (hl : l < r) (hs : s < t)
    (hd : r ≤ s) (hm : r*r-l*l=0) (hn : t*t-s*s=0) : False := by
  have := one_piece l r hl hm
  have := one_piece s t hs hn
  grind

theorem pieces_minimum (single multiple pieces q : Nat)
    (h : single ≤ 1) (hp : single + 2*multiple ≤ pieces)
    (hq : q = single + multiple) : 2*q-1 ≤ pieces := by omega

/-- Splitting any common refinement cell into symmetric annuli keeps its
    centroid, independent of the fractional mass assigned. -/
theorem annulus (x a b : Rat) :
    ((x-a)^2-(x-b)^2) + ((x+b)^2-(x+a)^2) = 4*x*(b-a) := by grind

theorem symmetric_partition (x a b : Rat) :
    ((x-a)-(x-b)) + ((x+b)-(x+a)) = 2*(b-a) := by grind

end CausalGate
