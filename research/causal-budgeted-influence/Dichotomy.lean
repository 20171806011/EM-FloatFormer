import Rigid
import One
import Quorum
noncomputable section
namespace Tilt

variable {u : ℝ} {n : ℕ}

theorem first_tidy (a : 0 < u) (A : Event n)
    (t : value u 1 0 A=mass A+u/2) : Tidy A := by
  induction A with
  | leaf z => trivial
  | @split m L R l r =>
    have q₀ := first_tight a _ t
    rw [mass] at q₀
    refine ⟨Or.inr (Or.inl q₀),?_⟩
    rw [one_rec,mass] at t
    have p := first_cap a.le L
    have q := first_cap a.le R
    have g := mass_unit L
    have h := mass_unit R
    have v := le_of_eq t.symm
    rw [le_max_iff,le_max_iff] at v
    unfold avg aim at v
    rcases v with v|v|v
    · exact ⟨l (by linarith),r (by linarith)⟩
    · have f : 1 ≤ mass L - mass R := by
        apply le_of_mul_le_mul_left _ a
        linarith only [v]
      rw [deterministic L true (by simp;linarith),deterministic R false (by simp;linarith)]
      exact ⟨deterministic_tidy _ _,deterministic_tidy _ _⟩
    have f : 1 ≤ mass R - mass L := by
      apply le_of_mul_le_mul_left _ a
      linarith only [v]
    rw [deterministic L false (by simp;linarith),deterministic R true (by simp;linarith)]
    exact ⟨deterministic_tidy _ _,deterministic_tidy _ _⟩

theorem tie (u : ℝ) (r s : ℕ) (X Y : ℝ)
    (k : X ≤ (1+u)/2) (l : Y ≤ (1+u)/2) :
    choosePre u r (avg (after u s ((1+u)/2) X X) (after u s ((1+u)/2) X X)) Y Y =
      (1+u)/2 := by
  simp [choosePre,after,aim_id,avg_id,max_eq_left k,max_eq_left l]

theorem tidy_exact (a : 0 ≤ u) (A : Event n) (h : Tidy A) (e : mass A=1/2)
    (r s : ℕ) (z : 0 < r+s) : value u r s A=(1+u)/2 := by
  induction A generalizing r s with
  | leaf b => cases b <;> norm_num [mass] at e
  | @split t L R l m =>
    rw [Tidy] at h
    rw [mass] at e
    rcases shape (tidy_root _ h.2.1) (tidy_root _ h.2.2) e with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
    · rw [deterministic L false p,deterministic R true q]
      exact coordinate_value a _ _ _ z
    · rw [value_swap,deterministic L true p,deterministic R false q]
      exact coordinate_value a _ _ _ z
    have rest (i j : ℕ) : value u i j L=value u i j R ∧ value u i j L ≤ (1+u)/2 := by
      by_cases w : 0 < i+j
      · rw [l h.2.1 p i j w,m h.2.2 q i j w]
        exact ⟨rfl,le_rfl⟩
      obtain ⟨rfl,rfl⟩ := (show i=0 ∧ j=0 by omega)
      rw [idle,idle,p,q]
      exact ⟨rfl,by linarith⟩
    rw [value,l h.2.1 p r s z,m h.2.2 q r s z,← (rest r (s-1)).1,← (rest (r-1) s).1]
    exact tie u r s _ _ (rest _ _).2 (rest _ _).2

theorem dichotomy (a : 0 < u) (b : u < 1) (A : Event n) (e : mass A=1/2) :
    (Tidy A ∧ ∀ r s, 0 < r+s → value u r s A=(1+u)/2) ∨
    (¬ Tidy A ∧ value u 1 0 A < (1+u)/2 ∧
      ∀ r s, n ≤ r+s → (1+u)/2 < value u r s A) := by
  by_cases z : Tidy A
  · exact Or.inl ⟨z,tidy_exact a.le A z e⟩
  right
  refine ⟨z,?_,?_⟩
  · have h := first_cap a.le A
    by_contra! g
    exact z (first_tidy a A (by linarith))
  intro r s w
  rw [saturated a.le A r s w]
  have h := free_floor a.le b.le A
  have q : angle u (mass A)=(1+u)/2 := by rw [e];norm_num [angle,tent];ring
  by_contra! g
  exact z (free_tidy a b A (by linarith))

theorem smaller (a : 0 < u) (b : u < 1) (n : ℕ) :
    ∃ A : Event (n+3), mass A=1/2 ∧ value u 1 0 A < (1+u)/2 := by
  induction n with
  | zero =>
    refine ⟨quorum 3 2,quorum_odd 1,?_⟩
    rw [quorum_pre a.le b.le]
    norm_num [cap,extra,counts,hit,step,aim]
    linarith
  | succ n ih =>
    obtain ⟨A,h,p⟩ := ih
    exact ⟨pad A,by rw [pad_mass,h],by rw [pad_value];exact p⟩

def Hardest (u : ℝ) (r s : ℕ) (A : Event n) :=
  mass A=1/2 ∧ ∀ B : Event n, mass B=1/2 → value u r s A ≤ value u r s B

theorem no_common_optimizer (a : 0 < u) (b : u < 1) (n r s : ℕ) (e : n+3 ≤ r+s) :
    ¬ ∃ A : Event (n+3), Hardest u 1 0 A ∧ Hardest u r s A := by
  rintro ⟨A,q,g⟩
  obtain ⟨B,h,t⟩ := smaller a b n
  rcases dichotomy a b A q.1 with ⟨_,m⟩|⟨_,_,m⟩
  · exact not_le.mpr t ((m 1 0 (by norm_num)).symm.le.trans (q.2 B h))
  have v := g.2 (coordinate (n+2)) (coordinate_mass _)
  rw [coordinate_value a.le _ _ _ (by omega)] at v
  exact not_le.mpr (m r s e) v

end Tilt
end

#print axioms Tilt.first_tidy
#print axioms Tilt.tie
#print axioms Tilt.tidy_exact
#print axioms Tilt.dichotomy
#print axioms Tilt.smaller
#print axioms Tilt.no_common_optimizer
