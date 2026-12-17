import Receipt

/-! Joint loading certificate. "slot t" is public time t, or a constant for
an autonomous machine. The quantifier for n is OUTSIDE the quantifier for t. -/

namespace Joint
open Receipt

variable {X M U K Q A : Type}

inductive Path (x₀ : X) (m₀ : M) (step : ℕ → U → X → X)
    (slot : ℕ → K) (F : K → M → U → M) : ℕ → M → X → Prop where
  | start : Path x₀ m₀ step slot F 0 m₀ x₀
  | next {t m x} (h : Path x₀ m₀ step slot F t m x) (u : U) :
      Path x₀ m₀ step slot F (t+1) (F (slot t) m u) (step t u x)

/-- X is the physical prefix, invisible to the policy. Free transitions or
a physical write graph are allowed. P enforces the timing/menu globally. -/
structure Game (X M U K Q A : Type) where
  x₀ : X
  m₀ : M
  T : ℕ
  step : ℕ → U → X → X
  slot : ℕ → K
  legal : ℕ → M → U → M → Prop
  P : (M → Q → A) → Prop
  probe : A → X → ℝ
  ask : Q → X → ℝ

variable (G : Game X M U K Q A)

def reached (F : K → M → U → M) (t : ℕ) (m : M) : Set X :=
  {x | Path G.x₀ G.m₀ G.step G.slot F t m x}

def wins (σ ε : ℝ) : Prop :=
  ∃ (F : K → M → U → M) (p : M → Q → A) (g : M → Q → ℝ → ℝ),
    G.P p ∧
    (∀ t, t < G.T → ∀ m, ∀ x ∈ reached G F t m, ∀ u, G.legal t m u (F (G.slot t) m u)) ∧
    ∀ m q, Works (reached G F G.T m) (G.probe (p m q)) (G.ask q) σ ε (g m q)

def certificate (σ ε : ℝ) : Prop :=
  ∃ (S : ℕ → M → Set X) (p : M → Q → A),
    G.P p ∧ G.x₀ ∈ S 0 G.m₀ ∧
    (∀ k m u, ∃ n, ∀ t, t < G.T → G.slot t = k →
      ∀ x ∈ S t m, G.legal t m u n ∧ G.step t u x ∈ S (t+1) n) ∧
    ∀ m q, Safe (S G.T m) (G.probe (p m q)) (G.ask q) σ ε

theorem joint_iff (σ ε : ℝ) : wins G σ ε ↔ certificate G σ ε := by
  constructor
  · rintro ⟨F,p,g,hp,hw,ht⟩
    refine ⟨reached G F,p,hp,Path.start,?_,fun m q => sound (ht m q)⟩
    intro k m u
    refine ⟨F k m u, ?_⟩
    rintro t hT rfl x hx
    exact ⟨hw t hT m x hx u, Path.next hx u⟩
  · rintro ⟨S,p,hp,h0,tr,term⟩
    choose F hF using tr
    have safeReach : ∀ t m x, x ∈ reached G F t m → t ≤ G.T → x ∈ S t m := by
      intro t m x h
      change Path G.x₀ G.m₀ G.step G.slot F t m x at h
      induction h with
      | start => exact fun _ => h0
      | @next t m x h u ih =>
        intro hT
        exact (hF (G.slot t) m u t hT rfl x (ih (Nat.le_of_succ_le hT))).2
    refine ⟨F,p,fun m q => decode (S G.T m) (G.probe (p m q)) (G.ask q) σ,hp,?_,?_⟩
    · intro t ht m x hx u
      exact (hF (G.slot t) m u t ht rfl x (safeReach t m x hx (Nat.le_of_lt ht))).1
    · intro m q x hx r hr
      exact midpoint (term m q) x (safeReach _ m x hx le_rfl) r hr

end Joint

#print axioms Joint.joint_iff

