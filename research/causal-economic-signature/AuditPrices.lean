import Statistics
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


def trial (S : Set H) (t : Tree H A O W) (P : Tariff A O) :=
  ∃ π, ∀ h ∈ S, wins h t P π

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

def contest (h k : H) (P : Tariff A O) (a : A) :=
  isolate P a ((max 0 (amount r l n h P a)+max 0 (amount r l n k P a))/2)

def bump (h : H) (a : A) (o : O) : ℝ :=
  min (cap r l n h a) (gain h (n a o) free)/2

theorem contrast {S : Set H} {h k : H} (x : h ∈ S) (y : k ∈ S)
    (P : Tariff A O) (a : A)
    (w : trial S (.ask r l n) (contest r l n h k P a)) :
    max 0 (amount r l n h P a)=max 0 (amount r l n k P a) := by
  let b := (max 0 (amount r l n h P a)+max 0 (amount r l n k P a))/2
  obtain ⟨π,e⟩ := w
  have z : 0 ≤ b := by unfold b; positivity
  rcases lt_trichotomy (max 0 (amount r l n h P a)) (max 0 (amount r l n k P a)) with u|u|u
  · have v : max 0 (amount r l n h P a)<b := by unfold b; linarith
    have p : b<max 0 (amount r l n k P a) := by unfold b; linarith
    have m := must_stop _ _ _ _ _ _ v (e h x)
    rw [must_buy _ _ _ _ _ _ z p (e k y)] at m
    contradiction
  · exact u
  have v : max 0 (amount r l n k P a)<b := by unfold b; linarith
  have p : b<max 0 (amount r l n h P a) := by unfold b; linarith
  have m := must_stop _ _ _ _ _ _ v (e k y)
  rw [must_buy _ _ _ _ _ _ z p (e h x)] at m
  contradiction

theorem pulse {S : Set H} {h k : H} (x : h ∈ S) (y : k ∈ S)
    (a : A) (o : O)
    (v : cap r l n h a=cap r l n k a)
    (u : gain h (n a o) free=gain k (n a o) free)
    (w : trial S (.ask r l n)
      (contest r l n h k (tax o (bump r l n h a o)) a)) :
    gate r l n h a o=gate r l n k a o := by
  unfold gate
  rw [← v,← u]
  split
  next e =>
    have z := lt_min e.1 e.2
    have p : 0 < bump r l n h a o := half_pos z
    obtain ⟨c,d⟩ := lt_min_iff.mp (half_lt_self z)
    have f := contrast r l n x y _ _ w
    rw [positive_tax _ _ _ h a o p c d.le,
      positive_tax _ _ _ k a o p (c.trans_eq v) (d.le.trans_eq u),v] at f
    exact mul_right_cancel₀ p.ne' (sub_right_inj.mp f)
  rfl

def battery (S : Set H) : Tree H A O W → Prop
  | .endAt s => trial S (.endAt s : Tree H A O W) (top 1)
  | .ask s q d =>
      trial S (.ask s q d) (top 1) ∧
      (∀ h ∈ S, ∀ k ∈ S, ∀ a,
        trial S (.ask s q d) (contest s q d h k free a) ∧
        ∀ o, trial S (.ask s q d) (contest s q d h k (tax o (bump s q d h a o)) a)) ∧
      (∀ a o, battery S (d a o))

end Recovery

#print axioms Recovery.contrast
#print axioms Recovery.pulse
