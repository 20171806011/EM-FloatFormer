import Geometric
/- Exact arithmetic after clearing a common denominator. All cuts at time t
   must use a common expected read profile, including across future deadlines.
   u(t) is a demand at seal t; r(t) is an acquisition ending at seal t. -/
namespace Interface
set_option maxHeartbeats 1800000

def prefixCost (r : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r (t+1) + prefixCost r (t+1) n

def reserve (u r : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => u t
  | n+1 => max (u t) (reserve u r (t+1) n - r (t+1))

theorem reserve_here (u r : Nat → Nat) (t n : Nat) :
    u t ≤ reserve u r t n := by
  cases n <;> rw [reserve] <;> omega

theorem reserve_later (u r : Nat → Nat) (t n : Nat) :
    reserve u r (t+1) n ≤ reserve u r t (n+1) + r (t+1) := by
  rw [reserve]; omega

theorem reserve_witness (u r : Nat → Nat) (t n : Nat) :
    ∃ d, d ≤ n ∧ reserve u r t n = u (t+d) - prefixCost r t d := by
  induction n generalizing t with
  | zero => exact ⟨0,by omega,by simp [reserve,prefixCost]⟩
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih (t+1)
    by_cases h : reserve u r (t+1) n - r (t+1) ≤ u t
    · exact ⟨0,by omega,by rw [reserve,Nat.max_eq_left h];simp [prefixCost]⟩
    · refine ⟨d+1,by omega,?_⟩
      rw [reserve,Nat.max_eq_right (by omega),he,prefixCost,show t+(d+1)=t+1+d by omega]
      omega

theorem reserve_all (u r : Nat → Nat) (t n d : Nat) (hd : d ≤ n) :
    u (t+d) - prefixCost r t d ≤ reserve u r t n := by
  induction n generalizing t d with
  | zero =>
    have he : d=0 := by omega
    simp [he,reserve,prefixCost]
  | succ n ih =>
    cases d with
    | zero => simpa [prefixCost] using reserve_here u r t (n+1)
    | succ d =>
      have h := ih (t+1) d (by omega)
      rw [reserve,prefixCost,show t+(d+1)=t+1+d by omega];omega

theorem reserve_least (u r f : Nat → Nat) (T : Nat)
    (hcover : ∀ s, s ≤ T → u s ≤ f s)
    (hstore : ∀ s, s < T → f (s+1) ≤ f s + r (s+1))
    (t n : Nat) (ht : t+n ≤ T) : reserve u r t n ≤ f t := by
  induction n generalizing t with
  | zero => exact hcover t (by omega)
  | succ n ih =>
    have hnow := hcover t (by omega)
    have hstep := hstore t (by omega)
    have hlater := ih (t+1) (by omega)
    rw [reserve]; omega

theorem sum_mono {I : Type} (is : List I) (g h : I → Nat)
    (hs : ∀ i, g i ≤ h i) : (is.map g).sum ≤ (is.map h).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hs _) ih

variable {I : Type}
abbrev Table (I : Type) := I → Nat → Nat

def Cover (is : List I) (T D : Nat) (c : Nat → Nat) (u r f : Table I) :=
  (∀ i t, t ≤ T → u i t ≤ f i t ∧ f i t ≤ D) ∧
  (∀ i t, t < T → f i (t+1) ≤ f i t + r i (t+1)) ∧
  (∀ t, t ≤ T → (is.map (fun i => f i t)).sum ≤ c t)

def DeadlineCuts (is : List I) (T : Nat) (c : Nat → Nat) (u r : Table I) :=
  ∀ t, t ≤ T → ∀ d : I → Nat, (∀ i, t+d i ≤ T) →
    (is.map (fun i => u i (t+d i) - prefixCost (r i) t (d i))).sum ≤ c t

def bank (T : Nat) (u r : Table I) : Table I :=
  fun i t => reserve (u i) (r i) t (T-t)

theorem common_inventory (is : List I) (T D : Nat) (c : Nat → Nat)
    (u r : Table I) (hd : ∀ i t, t ≤ T → u i t ≤ D)
    (h : DeadlineCuts is T c u r) : Cover is T D c u r (bank T u r) := by
  refine ⟨?_,?_,?_⟩
  · intro i t ht
    obtain ⟨d,he,hw⟩ := reserve_witness (u i) (r i) t (T-t)
    have hu := hd i (t+d) (by omega)
    exact ⟨reserve_here _ _ _ _,by unfold bank;omega⟩
  · intro i t ht
    unfold bank; rw [show T-t=T-(t+1)+1 by omega]
    exact reserve_later _ _ _ _
  · intro t ht
    let hk := fun i => reserve_witness (u i) (r i) t (T-t)
    let d := fun i => Classical.choose (hk i)
    have hs : ∀ i, t+d i ≤ T := by
      intro i
      have hdi : d i ≤ T-t := (Classical.choose_spec (hk i)).1
      omega
    apply Nat.le_trans _ (h t ht d hs)
    apply sum_mono
    intro i
    exact Nat.le_of_eq (Classical.choose_spec (hk i)).2

theorem necessary_cuts (is : List I) (T D : Nat) (c : Nat → Nat)
    (u r f : Table I) (h : Cover is T D c u r f) :
    DeadlineCuts is T c u r := by
  intro t ht d hd
  apply Nat.le_trans _ (h.2.2 t ht); apply sum_mono
  intro i
  have hi := hd i
  exact Nat.le_trans (reserve_all _ _ _ (T-t) (d i) (by omega))
    (reserve_least (u i) (r i) (f i) T (fun s hs => (h.1 i s hs).1)
      (h.2.1 i) t _ (by omega))

theorem sharp_cut_test (is : List I) (T D : Nat) (c : Nat → Nat)
    (u : Table I) (hd : ∀ i t, t ≤ T → u i t ≤ D) (access : Table I → Prop) :
    (∃ r, access r ∧ DeadlineCuts is T c u r) ↔
      ∃ r f, access r ∧ Cover is T D c u r f := by
  constructor
  · rintro ⟨r,ha,h⟩
    exact ⟨r,bank T u r,ha,common_inventory is T D c u r hd h⟩
  · rintro ⟨r,f,ha,h⟩
    exact ⟨r,ha,necessary_cuts is T D c u r f h⟩

end Interface
