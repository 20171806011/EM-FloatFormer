import Std
namespace TaskInteraction

/-- A distinct list of target tuples fitting a decoder image cannot exceed
the decoder's list of available outputs, even if that list has duplicates. -/
theorem distinct_cover_bound {α : Type} [DecidableEq α]
    (xs ys : List α) (nd : xs.Nodup) (cover : ∀ x∈xs, x∈ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tail ih =>
    have ha := cover a (by simp)
    have nPos : 0 < ys.length := by
      cases ys with
      | nil => simp at ha
      | cons b ys => simp
    have hef := List.length_erase_of_mem ha
    have nt := List.nodup_cons.mp nd
    have ht : ∀ x∈tail, x∈ys.erase a := by
      intro x hx
      have hn : x ≠ a := by
        intro he
        subst x
        exact nt.1 hx
      exact (List.mem_erase_of_ne hn).mpr (cover x (by simp [hx]))
    have hh := ih (ys.erase a) nt.2 ht
    simp only [List.length_cons]
    omega

theorem filter_split_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

def correctList {α : Type} [DecidableEq α] {k : Nat}
    (src : List α) (enc : α → Fin k) (dec : Fin k → α) : List α :=
  src.filter (fun x => decide (dec (enc x) = x))
def wrongList {α : Type} [DecidableEq α] {k : Nat}
    (src : List α) (enc : α → Fin k) (dec : Fin k → α) : List α :=
  src.filter (fun x => !(decide (dec (enc x) = x)))

theorem at_most_k_exact_tuples {α : Type} [DecidableEq α] {k : Nat}
    (src : List α) (nd : src.Nodup) (enc : α → Fin k) (dec : Fin k → α) :
    (correctList src enc dec).length ≤ k := by
  let image := List.ofFn dec
  have cover : ∀ x∈correctList src enc dec, x∈image := by
    intro x hx
    have h : dec (enc x) = x := of_decide_eq_true (List.mem_filter.mp hx).2
    exact List.mem_ofFn.mpr ⟨enc x,h⟩
  have nImg : image.length = k := by simp [image]
  have nOk : (correctList src enc dec).Nodup :=
    List.Nodup.sublist List.filter_sublist nd
  have hl := distinct_cover_bound _ _ nOk cover
  rwa [nImg] at hl

theorem failure_count_floor {α : Type} [DecidableEq α] {k : Nat}
    (src : List α) (nd : src.Nodup) (enc : α → Fin k) (dec : Fin k → α) :
    src.length-k ≤ (wrongList src enc dec).length := by
  have ok := at_most_k_exact_tuples src nd enc dec
  have split : (correctList src enc dec).length + (wrongList src enc dec).length
      = src.length := filter_split_length src _
  omega

theorem mass_floor {α : Type} (xs : List α) (mass : α → Nat) (a : Nat)
    (h : ∀ x∈xs, a ≤ mass x) : xs.length*a ≤ (xs.map mass).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (by intro z hz; exact h z (by simp [hz]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem lower_mass_of_any_task_error {α : Type} [DecidableEq α] {k : Nat}
    (src : List α) (nd : src.Nodup) (enc : α → Fin k) (dec : Fin k → α)
    (mass : α → Nat) (a : Nat) (h : ∀ x∈src, a ≤ mass x) :
    (src.length-k)*a ≤ ((wrongList src enc dec).map mass).sum := by
  have h1 := Nat.mul_le_mul_right a (failure_count_floor src nd enc dec)
  exact Nat.le_trans h1 (mass_floor _ mass a (by
    intro x hx; exact h x (List.mem_filter.mp hx).1))

def bit (x : Fin 8) (i : Fin 3) : Bool := (x.val / 2^i.val) % 2 == 1
def odd (x : Fin 8) : Bool := Bool.xor (bit x 0) (Bool.xor (bit x 1) (bit x 2))
def triple : List (Fin 8) := List.finRange 8
def jointCell (i j : Fin 3) (b c : Bool) : List (Fin 8) :=
  triple.filter (fun x => (bit x i == b) && (bit x j == c))

/-- Every fixed pair report contains exactly one atom of each parity. -/
theorem proper_pair_cylinder_balanced : ∀ i j : Fin 3, i ≠ j → ∀ b c : Bool,
    ((jointCell i j b c).filter odd).length = 1 ∧
    ((jointCell i j b c).filter (fun x => !(odd x))).length = 1 := by decide

def complement (x : Fin 8) : Fin 8 := ⟨7-x.val, by omega⟩
def toggle (x : Fin 8) (i : Fin 3) : Fin 8 :=
  ⟨ (Nat.xor x.val (2^i.val)) % 8, by exact Nat.mod_lt _ (by decide) ⟩

theorem toggle_changes_only_selected_bit : ∀ (x : Fin 8) (i j : Fin 3),
    bit (toggle x i) j = (if i=j then !(bit x j) else bit x j) := by decide

theorem toggle_to_other_parity : ∀ (x : Fin 8) (i : Fin 3),
    odd (toggle x i) = !(odd x) := by decide

theorem complement_symmetry : ∀ (x : Fin 8) (i : Fin 3),
    bit (complement x) i = !(bit x i) ∧ odd (complement x) = !(odd x) := by decide

/-- Four times the fair three-sign absolute weighted score, using sorted
nonnegative integer weights and valid without a dominance assumption. -/
theorem three_weight_absolute (a b c : Nat) (hab : b ≤ a) (hbc : c ≤ b) :
    (a+b+c)+(a+b-c)+(a-b+c)+((a-(b+c))+(b+c-a)) =
      max (4*a) (2*(a+b+c)) := by omega

#print axioms distinct_cover_bound
#print axioms filter_split_length
#print axioms at_most_k_exact_tuples
#print axioms failure_count_floor
#print axioms mass_floor
#print axioms lower_mass_of_any_task_error
#print axioms proper_pair_cylinder_balanced
#print axioms toggle_changes_only_selected_bit
#print axioms toggle_to_other_parity
#print axioms complement_symmetry
#print axioms three_weight_absolute
end TaskInteraction
