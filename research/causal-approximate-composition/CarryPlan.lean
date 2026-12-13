import CarryRisk

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Finite grammar of admissible schedules. fork is a choice made at that
point, once prior outcomes are available. A fixed order has no forks. -/
inductive Plan (J : Type) [Fintype J] where
  | stop
  | take (box : Pair J) (rest : Plan J)
  | fork (left right : Plan J)

/-- An actual outcome tree. A terminal score is common to both sides. -/
inductive Play (I : Type) [Fintype I] where
  | stop (score : ℝ)
  | see (row : Pair I) (next : I → Play I)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def pointmax (V W : Risk) : Risk := fun u v => max (V u v) (W u v)

def limit : Plan J → Risk
  | .stop => endRisk
  | .take A t => step A (limit t)
  | .fork l r => pointmax (limit l) (limit r)

def Ready : Plan J → Prop
  | .stop => True
  | .take A t => Shared A ∧ Ready t
  | .fork l r => Ready l ∧ Ready r

def Valid (ok : Pair I → Pair J → Prop) : Plan J → Play I → Prop
  | .stop, .stop s => 0 ≤ s ∧ s ≤ 1
  | .stop, .see _ _ => False
  | .take _ _, .stop _ => False
  | .take B t, .see A f => ok A B ∧ ∀ i, Valid ok t (f i)
  | .fork l r, w => Valid ok l w ∨ Valid ok r w

def Certified (A : Pair I) (B : Pair J) := Shared A ∧ Weaker A B

def leftLoss : Play I → ℝ
  | .stop s => s
  | .see A f => value A.left fun i => leftLoss (f i)

def rightLoss : Play I → ℝ
  | .stop s => s
  | .see A f => value A.right fun i => rightLoss (f i)

def price (w : Play I) (u v : ℝ) := u*leftLoss w - v*rightLoss w

theorem price_roll (A : Pair I) (f : I → Play I) (u v : ℝ) :
    price (.see A f) u v = ∑ i, price (f i) (u*A.left.p i) (v*A.right.p i) := by
  simp only [price,leftLoss,rightLoss,value,mul_sum,← sum_sub_distrib,mul_assoc]

theorem fork_shape {V W : Risk} (a : Shape V) (b : Shape W) : Shape (pointmax V W) := by
  unfold pointmax
  constructor
  · intro w u v n
    rw [a.scale w u v n,b.scale w u v n]
    rcases le_total (V u v) (W u v) with k|k
    · rw [max_eq_right k,max_eq_right (mul_le_mul_of_nonneg_left k n)]
    · rw [max_eq_left k,max_eq_left (mul_le_mul_of_nonneg_left k n)]
  · intro u v x y
    exact max_le ((a.join _ _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((b.join _ _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  exact fun _ _ _ g => max_le_max (a.grow _ _ _ g) (b.grow _ _ _ g)

theorem plan_shape (t : Plan J) : Shape (limit t) := by
  induction t with
  | stop => exact end_shape
  | take B _ ih => exact step_shape B ih
  | fork _ _ a b => exact fork_shape a b

theorem terminal_le {s : ℝ} (l : 0 ≤ s) (h : s ≤ 1) (u v : ℝ) :
    u*s-v*s ≤ pp (u-v) := by
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (pp_large _) l).trans (mul_le_of_le_one_right (pp_nonneg _) h)

/-- A local certificate suffices for every adaptive choice allowed by the
schedule, including choices that see more than the physical controller. -/
theorem plan_bound {t : Plan J} {w : Play I} (r : Ready t) (h : Valid Certified t w)
    {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) : price w u v ≤ limit t u v := by
  induction t generalizing w u v with
  | stop =>
    cases w with
    | stop s => exact terminal_le h.1 h.2 u v
    | see => exact False.elim h
  | take B t ih =>
    cases w with
    | stop => exact False.elim h
    | see A f =>
      change (Shared A ∧ Weaker A B) ∧ ∀ i, Valid Certified t (f i) at h
      rw [price_roll,limit]
      apply le_trans _ (step_mono h.1.1 r.1 h.1.2 (plan_shape t) nu v)
      exact sum_le_sum fun i _ => ih r.2 (h.2 i) (mul_nonneg nu (A.left.nn i))
        (mul_nonneg nv (A.right.nn i))
  | fork l q a b =>
    rw [limit,pointmax]
    rcases h with h|h
    · exact le_max_of_le_left (a r.1 h nu nv)
    · exact le_max_of_le_right (b r.2 h nu nv)

theorem identity_certified {t : Plan J} {w : Play J} (r : Ready t) (h : Valid Eq t w) :
    Valid Certified t w := by
  induction t generalizing w with
  | stop => cases w <;> exact h
  | take B t ih =>
    cases w with
    | stop => exact False.elim h
    | see A f =>
      change A = B ∧ ∀ i, Valid Eq t (f i) at h
      obtain ⟨rfl,k⟩ := h
      exact ⟨⟨r.1,fun _ _ => le_rfl⟩,fun i => ih r.2 (k i)⟩
  | fork l q a b =>
    rcases h with h|h
    · exact Or.inl (a r.1 h)
    · exact Or.inr (b r.2 h)

/-- A deterministic routing tree attains every weighted optimum. There is no
randomization across an unremembered initial controller choice. -/
theorem attain (t : Plan J) (u v : ℝ) :
    ∃ w : Play J, Valid Eq t w ∧ price w u v = limit t u v := by
  induction t generalizing u v with
  | stop =>
    rcases le_total u v with h|h
    · exact ⟨.stop 0,⟨le_rfl,zero_le_one⟩,by simp [price,leftLoss,rightLoss,limit,endRisk,
          pp_zero _ (sub_nonpos.mpr h)]⟩
    · exact ⟨.stop 1,⟨zero_le_one,le_rfl⟩,by simp [price,leftLoss,rightLoss,limit,endRisk,
          pp_id _ (sub_nonneg.mpr h)]⟩
  | take A t ih =>
    have g (i : J) := ih (u*A.left.p i) (v*A.right.p i)
    choose f hf eq using g
    refine ⟨.see A f,⟨rfl,hf⟩,?_⟩
    rw [limit,step,price_roll]
    exact sum_congr rfl fun i _ => eq i
  | fork l q a b =>
    rw [limit,pointmax]
    rcases le_total (limit l u v) (limit q u v) with h|h
    · obtain ⟨w,k,e⟩ := b u v
      exact ⟨w,Or.inr k,e.trans (max_eq_right h).symm⟩
    · obtain ⟨w,k,e⟩ := a u v
      exact ⟨w,Or.inl k,e.trans (max_eq_left h).symm⟩

theorem best_possible (t : Plan J) (r : Ready t) {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) (k : ℝ) :
    (∀ (I : Type) [Fintype I] (w : Play I), Valid Certified t w → price w u v ≤ k) ↔
      limit t u v ≤ k := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := attain t u v
    exact e ▸ h J w (identity_certified r hw)
  · exact fun h _ _ _ vld => (plan_bound r vld nu nv).trans h

end Carry

#print axioms Carry.price_roll
#print axioms Carry.fork_shape
#print axioms Carry.plan_shape
#print axioms Carry.terminal_le
#print axioms Carry.plan_bound
#print axioms Carry.identity_certified
#print axioms Carry.attain
#print axioms Carry.best_possible
