import Std

/-! For one action, a history has start j and a private rank in Fin (n j).
Distinct histories with the same or consecutive starts need distinct labels.
The row supplies may vanish, including at j=0. No finite search is required. -/
namespace M5.Loads

/-- Distinct elements of Fin m occupying a list of possible slots. -/
private theorem slot_bound {S : Type} [DecidableEq S] {m : Nat}
    (slots : List S) (f : Fin m → S) (inside : ∀ i, f i ∈ slots)
    (inj : ∀ i r, f i = f r → i = r) : m ≤ slots.length := by
  induction m generalizing slots with
  | zero => omega
  | succ m ih =>
    let g (i : Fin m) := f i.succ
    have room (i : Fin m) : g i ∈ slots.erase (f 0) := by
      have ne : g i ≠ f 0 := by
        intro e
        have h := congrArg Fin.val (inj _ _ e)
        change i.val+1 = 0 at h
        omega
      exact (List.mem_erase_of_ne ne).mpr (inside _)
    have smaller := ih (slots.erase (f 0)) g room (by
      intro i r e
      apply Fin.ext
      have h := congrArg Fin.val (inj _ _ e)
      change i.val+1 = r.val+1 at h
      omega)
    rw [List.length_erase_of_mem (inside 0)] at smaller
    have positive := List.length_pos_iff_exists_mem.mpr ⟨_, inside 0⟩
    omega

private theorem finite_bound {m k : Nat} (f : Fin m → Fin k)
    (inj : ∀ i r, f i = f r → i = r) : m ≤ k := by
  have bound := slot_bound (List.range k) (fun i => (f i).val)
    (fun i => List.mem_range.mpr (f i).isLt)
    (fun i r e => inj i r (Fin.ext e))
  simpa using bound

/-- The adjacent clique consists of two disjoint blocks of labeled ranks. -/
private theorem two_row_bound {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k)
    (hf : ∀ i r, f i = f r → i = r) (hg : ∀ i r, g i = g r → i = r)
    (disjoint : ∀ i r, f i ≠ g r) : m + n ≤ k := by
  let join (i : Fin (m+n)) : Fin k :=
    if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val-m, by have := i.isLt; omega⟩
  apply finite_bound join
  intro i r e
  dsimp [join] at e
  split at e <;> split at e
  · exact Fin.ext (congrArg (fun x : Fin m => x.val) (hf _ _ e))
  · exact False.elim (disjoint _ _ e)
  · exact False.elim (disjoint _ _ e.symm)
  · have h := congrArg Fin.val (hg _ _ e)
    change i.val-m = r.val-m at h
    apply Fin.ext
    omega

/-- The same-start and consecutive-start conflicts for a specified palette. -/
def Valid {J : Type} (next : J → J) (n : J → Nat) {k : Nat}
    (col : (j : J) → Fin (n j) → Fin k) : Prop :=
  (∀ j i r, col j i = col j r → i = r) ∧
  (∀ j i r, col j i ≠ col (next j) r)

/-- Bottom rows use [0,n); top rows use [k-n,k). The input bound protects
    both the subtraction and the Fin conversion, including empty rows. -/
def palette {J : Type} (top : J → Bool) (n : J → Nat) (k : Nat)
    (room : ∀ j, n j ≤ k) (j : J) (r : Fin (n j)) : Fin k :=
  ⟨if top j then k - n j + r.val else r.val, by
    have := r.isLt
    have := room j
    split <;> omega⟩

/-- Consecutive loads fitting in capacity make the alternating palettes valid. -/
theorem palette_valid {J : Type} (next : J → J) (top : J → Bool)
    (flip : ∀ j, top (next j) = !(top j)) (n : J → Nat) (k : Nat)
    (cap : ∀ j, n j + n (next j) ≤ k) :
    Valid next n (palette top n k (fun j => Nat.le_trans (Nat.le_add_right _ _) (cap j))) := by
  constructor
  · intro j i r e
    have hv := congrArg Fin.val e
    cases h : top j <;> simp [palette, h] at hv <;> exact Fin.ext hv
  · intro j i r e
    have h := cap j
    have hnext := cap (next j)
    have hi := i.isLt
    have hr := r.isLt
    have hv := congrArg Fin.val e
    cases htop : top j <;> simp [palette, flip j, htop] at hv <;> omega

/-- A clique lower bound at *each* adjacent pair, even if labels are assigned
    arbitrarily and are reused many times at remote starts. -/
theorem loads_necessary {J : Type} {next : J → J} {n : J → Nat} {k : Nat}
    {col : (j : J) → Fin (n j) → Fin k} (v : Valid next n col) :
    ∀ j, n j + n (next j) ≤ k :=
  fun j => two_row_bound (col j) (col (next j)) (v.1 j) (v.1 (next j)) (v.2 j)

/-- The exact criterion for a single action. No predecessor or positive-start
    assumption occurs, so the first row of a one-sided mesh is covered. -/
theorem load_iff {J : Type} (next : J → J) (top : J → Bool)
    (flip : ∀ j, top (next j) = !(top j)) (n : J → Nat) (k : Nat) :
    (∃ col : (j : J) → Fin (n j) → Fin k, Valid next n col) ↔
      ∀ j, n j + n (next j) ≤ k := by
  constructor
  · rintro ⟨col, v⟩
    exact loads_necessary v
  · intro cap
    exact ⟨_, palette_valid next top flip n k cap⟩

/-- After assigning histories to actions, labels of distinct actions belong
    to distinct palettes. These inequalities are necessary and sufficient
    simultaneously for all prescribed action budgets. -/
theorem action_load_iff {A J : Type} (next : J → J) (top : J → Bool)
    (flip : ∀ j, top (next j) = !(top j)) (n : A → J → Nat) (k : A → Nat) :
    (∃ col : (a : A) → (j : J) → Fin (n a j) → Fin (k a),
      ∀ a, Valid next (n a) (col a)) ↔ ∀ a j, n a j + n a (next j) ≤ k a := by
  constructor
  · rintro ⟨col, v⟩ a
    exact loads_necessary (v a)
  · intro cap
    exact ⟨_, fun a => palette_valid next top flip (n a) (k a) (cap a)⟩

/-- Parity alternates on nonnegative integer starts, including 0 -> 1. -/
theorem nat_parity (j : Nat) : decide ((j+1)%2=1) = !(decide (j%2=1)) := by
  by_cases h : j%2=1
  · have h' : (j+1)%2≠1 := by omega
    simp [h,h']
  · have h' : (j+1)%2=1 := by omega
    simp [h,h']

/-- Integer starts may also be negative. -/
theorem int_parity (j : Int) : decide ((j+1)%2=1) = !(decide (j%2=1)) := by
  by_cases h : j%2=1
  · have h' : (j+1)%2≠1 := by omega
    simp [h,h']
  · have h' : (j+1)%2=1 := by omega
    simp [h,h']

/-- Explicit aggregate criterion on the integer line. `n a j` counts histories
    which chose action a and have integer start j. -/
theorem integer_action_load_iff {A : Type} (n : A → Int → Nat) (k : A → Nat) :
    (∃ col : (a : A) → (j : Int) → Fin (n a j) → Fin (k a),
      ∀ a, Valid (fun j => j+1) (n a) (col a)) ↔
      ∀ a j, n a j + n a (j+1) ≤ k a :=
  action_load_iff (fun j => j+1) (fun j => decide (j%2=1)) int_parity n k

/-- The nonnegative mesh variant needs no dummy history on the exterior. -/
theorem nat_action_load_iff {A : Type} (n : A → Nat → Nat) (k : A → Nat) :
    (∃ col : (a : A) → (j : Nat) → Fin (n a j) → Fin (k a),
      ∀ a, Valid (fun j => j+1) (n a) (col a)) ↔
      ∀ a j, n a j + n a (j+1) ≤ k a :=
  action_load_iff (fun j => j+1) (fun j => decide (j%2=1)) nat_parity n k

/-- At zero noise with disjoint start bins, there are only same-start
    conflicts. Each private rank itself can serve as the label. -/
theorem zero_load_iff {J : Type} (n : J → Nat) (k : Nat) :
    (∃ col : (j : J) → Fin (n j) → Fin k,
      ∀ j i r, col j i = col j r → i = r) ↔ ∀ j, n j ≤ k := by
  constructor
  · rintro ⟨col, inj⟩ j
    exact finite_bound (col j) (inj j)
  · intro cap
    exact ⟨fun j r => ⟨r.val, Nat.lt_of_lt_of_le r.isLt (cap j)⟩,
      fun _ _ _ e => Fin.ext (congrArg (fun x : Fin k => x.val) e)⟩

#print axioms palette_valid
#print axioms loads_necessary
#print axioms load_iff
#print axioms action_load_iff
#print axioms nat_parity
#print axioms int_parity
#print axioms integer_action_load_iff
#print axioms nat_action_load_iff
#print axioms zero_load_iff

#print axioms slot_bound
#print axioms finite_bound
#print axioms two_row_bound

end M5.Loads
