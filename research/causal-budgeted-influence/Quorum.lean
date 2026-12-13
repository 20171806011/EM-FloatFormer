import Counts
import Flood
noncomputable section
namespace Tilt

def quorum : (n : ℕ) → ℕ → Event n
  | 0,j => .leaf (decide (j=0))
  | t+1,j => .split (quorum t j) (quorum t (j-1))

def pad : {n : ℕ} → Event n → Event (n+1)
  | 0,.leaf b => .split (.leaf b) (.leaf b)
  | _+1,.split L R => .split (pad L) (pad R)

variable {n : ℕ} {u : ℝ}

theorem pad_mass (A : Event n) : mass (pad A)=mass A := by
  induction A with
  | leaf b => simp only [pad,mass,avg_id]
  | split L R i j => rw [pad,mass,i,j,mass]

theorem pad_value (A : Event n) (u : ℝ) (r s : ℕ) :
    value u r s (pad A)=value u r s A := by
  induction A generalizing r s with
  | leaf b => simp [pad,value,choosePre,after,aim_id,avg_id]
  | split L R i j => simp only [pad,value,i,j]

theorem quorum_zero (n : ℕ) : mass (quorum n 0)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [quorum,mass,Nat.zero_sub,ih,avg_id]

theorem quorum_high (n j : ℕ) (h : n < j) : mass (quorum n j)=0 := by
  induction n generalizing j with
  | zero => simp [quorum,mass,show j ≠ 0 by omega]
  | succ n ih =>
    rw [quorum,mass,ih _ (by omega),ih _ (by omega),avg_id]

theorem quorum_complement (n i j : ℕ) (h : i+j=n+1) :
    mass (quorum n i)+mass (quorum n j)=1 := by
  induction n generalizing i j with
  | zero =>
    rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [quorum,mass]
  | succ n ih =>
    by_cases e : i=0
    · rw [e,quorum_zero,quorum_high _ _ (by omega),add_zero]
    by_cases f : j=0
    · rw [f,quorum_zero,quorum_high _ _ (by omega),zero_add]
    have p := ih i (j-1) (by omega)
    have q := ih (i-1) j (by omega)
    rw [quorum,quorum,mass,mass]
    unfold avg
    linarith only [p,q]

theorem quorum_odd (n : ℕ) : mass (quorum (2*n+1) (n+1))=1/2 := by
  linarith only [quorum_complement (2*n+1) (n+1) (n+1) (by omega)]

theorem cap_incr (a : 0 ≤ u) (b : u ≤ 1) (n r s j : ℕ) :
    cap u n r s j ≤ cap u n r (s+1) j := by
  rw [cap_post]
  have h := cap_anti a b n r s (show j-1 ≤ j by omega)
  unfold aim
  nlinarith only [a,h]

theorem cap_base (a : 0 ≤ u) (b : u ≤ 1) (r s j : ℕ) :
    value u r s (quorum 0 j) ≤ cap u 0 r s j := by
  induction s with
  | zero => simp [value,quorum,cap,extra,counts,hit]
  | succ s ih =>
    change value u r s (quorum 0 j) ≤ _
    exact ih.trans (cap_incr a b _ _ _ _)

theorem quorum_upper (a : 0 ≤ u) (b : u ≤ 1) (n r s j : ℕ) :
    value u r s (quorum n j) ≤ cap u n r s j := by
  induction n generalizing r s j with
  | zero => exact cap_base a b _ _ _
  | succ n ih =>
    rw [quorum,value]
    have left :
        after u s (value u r s (quorum n j)) (value u r (s-1) (quorum n j))
          (value u r (s-1) (quorum n (j-1))) ≤ cap u n r s j := by
      cases s with
      | zero => exact ih r 0 j
      | succ s =>
        rw [after,ite_eq_left (by omega : 0 < s+1)]
        refine max_le (ih _ _ _) ?_
        rw [cap_post]
        exact aim_mono a b (ih _ _ _) (ih _ _ _)
    have right :
        after u s (value u r s (quorum n (j-1))) (value u r (s-1) (quorum n (j-1)))
          (value u r (s-1) (quorum n j)) ≤ cap u n r s (j-1) := by
      cases s with
      | zero => exact ih r 0 (j-1)
      | succ s =>
        rw [after,ite_eq_left (by omega : 0 < s+1)]
        refine max_le (ih _ _ _) ?_
        have e := cap_anti a b n r s (show j-1 ≤ j by omega)
        have l := aim_mono a b ((ih r s j).trans e) (ih r s (j-1))
        rw [aim_id] at l
        exact l.trans (cap_incr a b _ _ _ _)
    have d := (avg_mono left right).trans (cap_wait a b _ _ _ _)
    cases r with
    | zero => exact d
    | succ r =>
      rw [choosePre,ite_eq_left (by omega : 0 < r+1)]
      refine max_le d (max_le ?_ ?_)
      · rw [cap_pre]
        exact (aim_mono (by linarith) (by linarith) (ih r s j) (ih r s (j-1))).trans
          (aim_sort (by linarith) (cap_anti a b n r s (show j-1 ≤ j by omega)))
      rw [cap_pre]
      exact aim_mono (by linarith) (by linarith) (ih _ _ _) (ih _ _ _)

theorem quorum_pre (a : 0 ≤ u) (b : u ≤ 1) (n r j : ℕ) :
    value u r 0 (quorum n j) = cap u n r 0 j := by
  refine le_antisymm (quorum_upper a b _ _ _ _) ?_
  induction n generalizing r j with
  | zero => simp [value,quorum,cap,extra,counts,hit]
  | succ n ih =>
    rw [quorum]
    cases r with
    | zero =>
      refine le_trans ?_ (wait_bound u 0 0 _ _)
      have h := avg_mono (ih 0 j) (ih 0 (j-1))
      refine le_trans (le_of_eq ?_) h
      simp only [cap,extra,counts,step,avg,aim]
      ring
    | succ r =>
      rw [cap_pre]
      have z := pre_bound u (r+1) 0 (quorum n j) (quorum n (j-1)) (by omega)
      have e := aim_mono (p:=(1+u)/2) (by linarith) (by linarith) (ih r (j-1)) (ih r j)
      exact le_trans e ((le_max_right _ _).trans z)

theorem upper_pair (a : 0 ≤ u) (b : u ≤ 1) (n r s : ℕ) (h : 0 < r+s) :
    ∃ A : Event (2*n+1), mass A=1/2 ∧
      value u r s A ≤ min ((1+u)/2) (cap u (2*n+1) r s (n+1)) := by
  rcases le_total ((1+u)/2) (cap u (2*n+1) r s (n+1)) with e|e
  · exact ⟨coordinate (2*n),coordinate_mass _,by rw [coordinate_value a _ _ _ h,min_eq_left e]⟩
  exact ⟨quorum (2*n+1) (n+1),quorum_odd n,by rw [min_eq_right e]; exact quorum_upper a b _ _ _ _⟩

end Tilt
end

#print axioms Tilt.pad_mass
#print axioms Tilt.pad_value
#print axioms Tilt.quorum_zero
#print axioms Tilt.quorum_high
#print axioms Tilt.quorum_complement
#print axioms Tilt.quorum_odd
#print axioms Tilt.cap_incr
#print axioms Tilt.cap_base
#print axioms Tilt.quorum_upper
#print axioms Tilt.quorum_pre
#print axioms Tilt.upper_pair
