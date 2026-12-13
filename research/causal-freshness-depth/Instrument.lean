import Lines
noncomputable section
namespace Revision

variable {n r : ℕ} (g : 0 < r ∧ r < n)

abbrev Tag (n r : ℕ) := Fin (depth n r)
abbrev Observation (n r : ℕ) := Option (Tag n r)

def Valid (x : Vec n) := x 0=1 ∧ ∀ i, -1 ≤ x i ∧ x i ≤ 1
def front (g : 0 < r ∧ r < n) (k : ℕ) (x : Vec n) :=
  x 0 + if (stage g k).2=0 then 0 else x (stage g k).1/4
def back (g : 0 < r ∧ r < n) (k : ℕ) (x : Vec n) :=
  front g k x + if (stage g k).2=0 then x (stage g k).1/4 else x (stage g k).2/4

def payload (g : 0 < r ∧ r < n) (k : ℕ) (x : Vec n) :=
  (back g k x/(front g k x+back g k x))/8
def tagProb (g : 0 < r ∧ r < n) (k : Tag n r) (x : Vec n) :=
  (front g k.val x+back g k.val x)/(4*depth n r)
def chance (g : 0 < r ∧ r < n) (x : Vec n) : Observation n r → ℝ
  | none => x 0 - ∑ k, tagProb g k x
  | some k => tagProb g k x

def update (g : 0 < r ∧ r < n) (x : Vec n) : Observation n r → Vec n
  | none => line g (depth n r) 0
  | some k => line g (k.val+1) (payload g k.val x)
def construct (g : 0 < r ∧ r < n) (x : Vec n) : Observation n r → Vec n
  | none => physical g (depth n r) 0
  | some k => physical g (k.val+1) (payload g k.val x)

theorem valid_moment {z : Vec n} (e : Belief z) : Valid (moment z) :=
  ⟨by simp [moment,e.2],moment_bound e⟩

theorem valid_atom (i : Ix n) : Valid (moment (atom i)) := by
  refine ⟨by simp [moment,indicator],?_⟩
  intro j
  rw [moment,indicator]
  have f (h : Ix n) : 0 ≤ atom i h ∧ atom i h ≤ 1 := by
    unfold atom; split <;> norm_num
  split_ifs <;> constructor <;> linarith [f 0,f j]

theorem calibrated {x : Vec n} (v : Valid x) (k : ℕ) :
    0 < front g k x ∧ 0 < back g k x ∧ front g k x+back g k x ≤ 3 := by
  have a := v.2 (stage g k).1
  have b := v.2 (stage g k).2
  unfold back front
  rw [v.1]; split <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem payload_range {x : Vec n} (v : Valid x) (k : ℕ) :
    0 ≤ payload g k x ∧ payload g k x ≤ 1/8 := by
  obtain ⟨a,b,_⟩ := calibrated g v k
  unfold payload
  constructor
  · positivity
  have z : back g k x/(front g k x+back g k x) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem chance_positive {x : Vec n} (v : Valid x) (o : Observation n r) :
    0 < chance g x o := by
  have q := depth_positive g.2
  cases o with
  | some k =>
    obtain ⟨a,b,_⟩ := calibrated g v k.val
    change 0 < tagProb g k x
    unfold tagProb; positivity
  | none =>
    have l : ∑ k, tagProb g k x ≤ ∑ _ : Tag n r, (3:ℝ)/(4*depth n r) :=
      Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right
        (calibrated g v i.val).2.2 (by positivity))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at l
    rw [show (depth n r:ℝ)*(3/(4*depth n r))=3/4 by field_simp] at l
    rw [chance,v.1]
    linarith

theorem chance_sum {x : Vec n} (v : Valid x) :
    chance g x none+(∑ k, chance g x (some k))=1 := by
  simp [chance,v.1]

theorem positive_posterior {x : Vec n} (v : Valid x) (o : Observation n r) :
    Belief (construct g x o) := by
  cases o with
  | none => exact physical_belief g _ le_rfl (by norm_num)
  | some k => exact physical_belief g _ (payload_range g v k.val).1 (payload_range g v k.val).2

theorem actual_moment (x : Vec n) (o : Observation n r) :
    moment (construct g x o) = update g x o := by
  cases o <;> exact line_moments g _ _

theorem valid_step {x : Vec n} (v : Valid x) (o : Observation n r) :
    Valid (update g x o) := by
  rw [← actual_moment]; exact valid_moment (positive_posterior g v o)

end Revision

#print axioms Revision.valid_moment
#print axioms Revision.valid_atom
#print axioms Revision.calibrated
#print axioms Revision.payload_range
#print axioms Revision.chance_positive
#print axioms Revision.chance_sum
#print axioms Revision.positive_posterior
#print axioms Revision.actual_moment
#print axioms Revision.valid_step
