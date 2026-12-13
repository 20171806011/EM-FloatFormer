import Event
noncomputable section
namespace Tilt

-- A post decision depends on the proposed bit. P b continues after
-- keeping b, Q b after an attempted flip that succeeds. On a failed
-- attempt P b knows from the public record that the attempt failed.
inductive Rule : ℕ → Type
  | done : Rule 0
  | pre {n : ℕ} (right : Bool) (L R : Rule n) : Rule (n+1)
  | see {n : ℕ} (act : Bool → Bool) (P Q : Bool → Rule n) : Rule (n+1)

def legal : {n : ℕ} → ℕ → ℕ → Rule n → Prop
  | 0,_,_,.done => True
  | _+1,r,s,.pre _ L R => 0<r ∧ legal (r-1) s L ∧ legal (r-1) s R
  | _+1,r,s,.see act P Q =>
    ∀ b, if act b then 0<s ∧ legal r (s-1) (P b) ∧ legal r (s-1) (Q b)
        else legal r s (P b)

def trial (u : ℝ) (go : Bool) (stay flip : ℝ) :=
  if go then aim u flip stay else stay

def run (u : ℝ) : {n : ℕ} → Event n → Rule n → ℝ
  | 0,.leaf b,.done => if b then 1 else 0
  | _+1,.split L R,.pre true P Q => aim ((1+u)/2) (run u R Q) (run u L P)
  | _+1,.split L R,.pre false P Q => aim ((1+u)/2) (run u L P) (run u R Q)
  | _+1,.split L R,.see act P Q =>
    avg (trial u (act false) (run u L (P false)) (run u R (Q false)))
        (trial u (act true) (run u R (P true)) (run u L (Q true)))

def after (u : ℝ) (s : ℕ) (a b c : ℝ) := if 0<s then max a (aim u c b) else a

def choosePre (u : ℝ) (r : ℕ) (d x y : ℝ) :=
  if 0<r then max d (max (aim ((1+u)/2) x y) (aim ((1+u)/2) y x)) else d

def value (u : ℝ) : {n : ℕ} → ℕ → ℕ → Event n → ℝ
  | 0,_,_,.leaf b => if b then 1 else 0
  | _+1,r,s,.split L R =>
    choosePre u r
      (avg (after u s (value u r s L) (value u r (s-1) L) (value u r (s-1) R))
           (after u s (value u r s R) (value u r (s-1) R) (value u r (s-1) L)))
      (value u (r-1) s L) (value u (r-1) s R)

variable {n : ℕ} {u : ℝ} {r s : ℕ} {x y z : ℝ}

theorem after_keep : x ≤ after u s x y z := by
  unfold after; split
  · exact le_max_left _ _
  exact le_rfl

theorem after_go (h : 0<s) : aim u z y ≤ after u s x y z := by
  rw [after,ite_eq_left h]
  exact le_max_right _ _

theorem pre_pass : x ≤ choosePre u r x y z := by
  unfold choosePre; split
  · exact le_max_left _ _
  exact le_rfl

theorem wait_bound (u : ℝ) (r s : ℕ) (L R : Event n) :
    avg (value u r s L) (value u r s R) ≤ value u r s (.split L R) := by
  rw [value]
  exact (avg_mono after_keep after_keep).trans pre_pass

theorem pre_bound (u : ℝ) (r s : ℕ) (L R : Event n) (p : 0<r) :
    max (aim ((1+u)/2) (value u (r-1) s L) (value u (r-1) s R))
        (aim ((1+u)/2) (value u (r-1) s R) (value u (r-1) s L)) ≤
    value u r s (.split L R) := by
  rw [value,choosePre,ite_eq_left p]
  exact le_max_right _ _

theorem post_bound (u : ℝ) (r s : ℕ) (L R : Event n) (p : 0<s) :
    avg (value u r s L) (aim u (value u r (s-1) L) (value u r (s-1) R)) ≤
       value u r s (.split L R) ∧
    avg (aim u (value u r (s-1) R) (value u r (s-1) L)) (value u r s R) ≤
       value u r s (.split L R) := by
  rw [value]
  exact ⟨(avg_mono after_keep (after_go p)).trans pre_pass,
    (avg_mono (after_go p) after_keep).trans pre_pass⟩

theorem pre_only (u : ℝ) (r : ℕ) (A : Event n) :
    value u r 0 A=best ((1+u)/2) r A := by
  induction A generalizing r with
  | leaf b => rfl
  | split L R i j =>
    cases r <;> simp [value,best,after,choosePre,i,j]

theorem idle (u : ℝ) (A : Event n) : value u 0 0 A=mass A := by
  rw [pre_only,best_zero]

end Tilt
end

#print axioms Tilt.after_keep
#print axioms Tilt.after_go
#print axioms Tilt.pre_pass
#print axioms Tilt.wait_bound
#print axioms Tilt.pre_bound
#print axioms Tilt.post_bound
#print axioms Tilt.pre_only
#print axioms Tilt.idle
