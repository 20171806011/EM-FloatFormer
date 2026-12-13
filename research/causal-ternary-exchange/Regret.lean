import Witness
noncomputable section
namespace Tri

def Ticket := {A : Event 4 // size A=27}

def L : Ticket := ⟨leftTree,left_counts.1⟩
def M : Ticket := ⟨middleTree,middle_counts.1⟩
def R : Ticket := ⟨rightTree,right_counts.1⟩

def before (u : ℝ) (A : Ticket) := prob u 1 0 A.val - prob u 1 0 leftTree
def after (u : ℝ) (A : Ticket) := prob u 0 1 A.val - prob u 0 1 rightTree
def risk (u : ℝ) (A : Ticket) := max (before u A) (after u A)

variable {u : ℝ}

theorem normalized (a : 0 ≤ u) (A : Ticket) :
    before u A=u*((pre A.val:ℝ)-42)/81 ∧ after u A=u*((post A.val:ℝ)-60)/81 := by
  unfold before after
  rw [(first_price a _).1,(first_price a leftTree).1,
    (first_price a _).2,(first_price a rightTree).2,A.property,left_counts.1,
    left_counts.2.1,right_counts.1,right_counts.2.2]
  norm_num
  constructor <;> ring

theorem samples (a : 0 ≤ u) :
    (before u L=0 ∧ after u L=u/27) ∧
    (before u M=u/27 ∧ after u M=u/81) ∧
    (before u R=2*u/27 ∧ after u R=0) := by
  rw [(normalized a L).1,(normalized a L).2,(normalized a M).1,
    (normalized a M).2,(normalized a R).1,(normalized a R).2]
  simp only [L,M,R,left_counts.2.1,left_counts.2.2,middle_counts.2.1,middle_counts.2.2,
    right_counts.2.1,right_counts.2.2]
  norm_num
  constructor <;> ring

theorem regret_pair (a : 0 ≤ u) (A : Ticket) :
    (0 ≤ before u A ∧ u/27 ≤ after u A) ∨
    (u/27 ≤ before u A ∧ u/81 ≤ after u A) ∨
    (2*u/27 ≤ before u A ∧ 0 ≤ after u A) := by
  rw [(normalized a A).1,(normalized a A).2]
  rcases frontier A.val A.property with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have f : (42:ℝ) ≤ pre A.val := by exact_mod_cast p
    have g : (63:ℝ) ≤ post A.val := by exact_mod_cast q
    exact Or.inl ⟨by nlinarith,by nlinarith⟩
  · have f : (45:ℝ) ≤ pre A.val := by exact_mod_cast p
    have g : (61:ℝ) ≤ post A.val := by exact_mod_cast q
    exact Or.inr (Or.inl ⟨by nlinarith,by nlinarith⟩)
  have f : (48:ℝ) ≤ pre A.val := by exact_mod_cast p
  have g : (60:ℝ) ≤ post A.val := by exact_mod_cast q
  exact Or.inr (Or.inr ⟨by nlinarith,by nlinarith⟩)

theorem late_floor (a : 0 ≤ u) (A : Ticket) : u/27 ≤ risk u A := by
  rw [risk,le_max_iff]
  rcases regret_pair a A with ⟨_,q⟩|⟨p,_⟩|⟨p,_⟩
  · exact Or.inr q
  · exact Or.inl p
  exact Or.inl (by linarith)

theorem dual_floor (a : 0 ≤ u) (A : Ticket) :
    u/9 ≤ 2*before u A + 3*after u A := by
  rcases regret_pair a A with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> linarith

theorem late_exact (a : 0 ≤ u) :
    (∀ A, u/27 ≤ risk u A) ∧ ∃ A, risk u A=u/27 := by
  exact ⟨late_floor a, L,by rw [risk,(samples a).1.1,(samples a).1.2,max_eq_right (by linarith)]⟩

-- An arbitrary finite probability mixture, represented as a convex tree.
inductive Mix where
  | pure (A : Ticket)
  | blend (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (X Y : Mix)

def ev (f : Ticket → ℝ) : Mix → ℝ
  | .pure A => f A
  | .blend p _ _ X Y => trial p (ev f Y) (ev f X)

def lottery : Mix := .blend (2/5) (by norm_num) (by norm_num) (.pure L) (.pure M)

theorem mix_late_floor (a : 0 ≤ u) (X : Mix) : u/27 ≤ ev (risk u) X := by
  induction X with
  | pure A => exact late_floor a _
  | blend p l h X Y x y =>
    have v := trial_mono l h y x
    rw [ev]
    refine le_trans (le_of_eq ?_) v
    unfold trial
    ring

theorem mix_dual (a : 0 ≤ u) (X : Mix) :
    u/9 ≤ 2*ev (before u) X + 3*ev (after u) X := by
  induction X with
  | pure A => exact dual_floor a A
  | blend p l h X Y x y =>
    have v := trial_mono l h y x
    rw [ev,ev]
    unfold trial at *
    linarith only [v]

theorem early_floor (a : 0 ≤ u) (X : Mix) :
    u/45 ≤ max (ev (before u) X) (ev (after u) X) := by
  have l := mix_dual a X
  rcases le_total (ev (before u) X) (ev (after u) X) with g|g
  · rw [max_eq_right g];linarith
  rw [max_eq_left g];linarith

theorem early_exact (a : 0 ≤ u) :
    (∀ X, u/45 ≤ max (ev (before u) X) (ev (after u) X)) ∧
      ev (before u) lottery=u/45 ∧ ev (after u) lottery=u/45 := by
  refine ⟨early_floor a,?_⟩
  simp only [lottery,ev,trial,(samples a).1.1,(samples a).1.2,
    (samples a).2.1.1,(samples a).2.1.2]
  constructor <;> ring

end Tri
end

#print axioms Tri.normalized
#print axioms Tri.samples
#print axioms Tri.regret_pair
#print axioms Tri.late_floor
#print axioms Tri.dual_floor
#print axioms Tri.late_exact
#print axioms Tri.mix_late_floor
#print axioms Tri.mix_dual
#print axioms Tri.early_floor
#print axioms Tri.early_exact
