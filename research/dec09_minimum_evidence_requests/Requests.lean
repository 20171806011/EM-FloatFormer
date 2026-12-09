import Std

namespace Requests

def parity {ι : Type} (need : List ι) (x : ι → Bool) : Bool :=
  match need with
  | [] => false
  | i :: tail => Bool.xor (x i) (parity tail x)

theorem parity_agree {ι : Type} (need : List ι) (x y : ι → Bool)
    (h : ∀ i, i ∈ need → x i = y i) :
    parity need x = parity need y := by
  induction need with
  | nil => rfl
  | cons i tail ih =>
    have hi := h i (by simp)
    have htail := ih (fun j hj => h j (by simp [hj]))
    simp only [parity, hi, htail]

theorem parity_flip {ι : Type} (need : List ι) (x y : ι → Bool) (j : ι)
    (nd : need.Nodup) (mem : j ∈ need) (diff : x j ≠ y j)
    (eqOther : ∀ i, i ≠ j → x i = y i) :
    parity need x ≠ parity need y := by
  induction need with
  | nil => simp at mem
  | cons i tail ih =>
    rw [List.nodup_cons] at nd
    by_cases h : i = j
    · subst i
      have ht : parity tail x = parity tail y :=
        parity_agree tail x y (fun k hk => eqOther k (by
          intro he
          subst k
          exact nd.1 hk))
      simp only [parity, ht]
      cases h0 : x j <;> cases h1 : y j <;> cases h2 : parity tail y <;>
        simp_all
    · have hj : j ∈ tail := by
        rcases List.mem_cons.mp mem with hi | hj
        · exact (h hi.symm).elim
        · exact hj
      have hd := ih nd.2 hj
      have hi := eqOther i h
      simp only [parity, hi]
      cases h0 : y i <;> cases h1 : parity tail x <;>
        cases h2 : parity tail y <;> simp_all

def flipOne {ι : Type} [DecidableEq ι] (x : ι → Bool) (j : ι) : ι → Bool :=
  fun i => if i = j then !(x i) else x i

theorem flipOne_here {ι : Type} [DecidableEq ι] (x : ι → Bool) (j : ι) :
    x j ≠ flipOne x j j := by
  cases h : x j <;> simp [flipOne, h]

theorem flipOne_else {ι : Type} [DecidableEq ι] (x : ι → Bool) (j i : ι)
    (h : i ≠ j) : x i = flipOne x j i := by
  simp [flipOne, h]

def Resolves {ι : Type} (f : (ι → Bool) → Bool) (r : ι → Prop) : Prop :=
  ∀ x y, (∀ i, r i → x i = y i) → f x = f y

theorem parity_resolves_iff {ι : Type} [DecidableEq ι] (need : List ι)
    (nd : need.Nodup) (r : ι → Prop) (offset : Bool) :
    Resolves (fun x => Bool.xor offset (parity need x)) r ↔
      ∀ i, i ∈ need → r i := by
  constructor
  · intro res i hi
    apply Classical.byContradiction
    intro hn
    let x : ι → Bool := fun _ => false
    let y := flipOne x i
    have same : ∀ j, r j → x j = y j := by
      intro j hj
      apply flipOne_else
      intro he
      subst j
      exact hn hj
    have contradict := parity_flip need x y i nd hi (flipOne_here x i)
      (fun j hj => flipOne_else x i j hj)
    have hr := res x y same
    cases offset <;> cases h0 : parity need x <;>
      cases h1 : parity need y <;> simp_all
  · intro covers x y same
    have hp := parity_agree need x y (fun i hi => same i (covers i hi))
    exact congrArg (Bool.xor offset) hp

theorem parity_zero {ι : Type} (need : List ι) :
    parity need (fun _ => false) = false := by
  induction need with
  | nil => rfl
  | cons _ tail ih => simp [parity, ih]

theorem required_coordinate_precludes_answer {ι : Type} [DecidableEq ι]
    (need : List ι) (nd : need.Nodup) (offset : Bool)
    (nonempty : ∃ i, i ∈ need) :
    ¬ Resolves (fun x => Bool.xor offset (parity need x)) (fun _ => False) := by
  intro h
  obtain ⟨i, hi⟩ := nonempty
  exact (parity_resolves_iff need nd (fun _ => False) offset).mp h i hi

inductive Tree (ι : Type)
  | stop (a : Bool)
  | probe (i : ι) (next : Bool → Tree ι)

def path {ι : Type} (x : ι → Bool) : Tree ι → List ι
  | .stop _ => []
  | .probe i next => i :: path x (next (x i))

def run {ι : Type} (x : ι → Bool) : Tree ι → Bool
  | .stop a => a
  | .probe i next => run x (next (x i))

theorem tree_agrees_on_path {ι : Type} (x y : ι → Bool) (t : Tree ι)
    (h : ∀ i, i ∈ path x t → x i = y i) :
    path x t = path y t ∧ run x t = run y t := by
  induction t with
  | stop a => exact ⟨rfl, rfl⟩
  | probe i next ih =>
    have he : x i = y i := h i (by simp [path])
    have hn := ih (x i) (fun j hj => h j (by simp [path, hj]))
    simp only [path, run]
    rw [← he]
    rw [hn.1, hn.2]
    exact ⟨rfl, rfl⟩

theorem exact_tree_reads_each_required_coordinate {ι : Type} [DecidableEq ι]
    (need : List ι) (nd : need.Nodup) (t : Tree ι) (offset : Bool)
    (correct : ∀ x, run x t = Bool.xor offset (parity need x)) (x : ι → Bool) :
    ∀ j, j ∈ need → j ∈ path x t := by
  intro j hj
  apply Classical.byContradiction
  intro hn
  let y := flipOne x j
  have hpath : ∀ i, i ∈ path x t → x i = y i := by
    intro i hi
    apply flipOne_else
    intro he
    subst i
    exact hn hi
  have same := (tree_agrees_on_path x y t hpath).2
  rw [correct x, correct y] at same
  have diff := parity_flip need x y j nd hj (flipOne_here x j)
    (fun i hi => flipOne_else x j i hi)
  cases offset <;> cases h0 : parity need x <;>
    cases h1 : parity need y <;> simp_all

theorem request_signature_injective {H Q I M : Type}
    (need : H → Q → I → Bool) (enc : H → M) (decode : M → Q → I → Bool)
    (exactOutput : ∀ h q, decode (enc h) q = need h q)
    (identifies : ∀ h h', (∀ q, need h q = need h' q) → h = h') :
    ∀ h h', enc h = enc h' → h = h' := by
  intro h h' e
  apply identifies h h'
  intro q
  rw [← exactOutput h q, ← exactOutput h' q, e]

theorem coordinate_requests_identify_columns {Q I : Type}
    (a a' : I → Q → Bool)
    (same : ∀ q i, a i q = a' i q) : a = a' := by
  funext i q
  exact same q i

theorem linear_character_pair (b x : Bool) :
    (Bool.xor b x = true ∧ Bool.xor b (!x) = false) ∨
      (Bool.xor b x = false ∧ Bool.xor b (!x) = true) := by
  cases b <;> cases x <;> decide

def fourColumnWitness : Fin 4 → Fin 4 → Bool := fun i j =>
  if i = 0 then j ≠ 3 else j = 3 ∨ j.val + 1 = i.val

theorem nine_edge_graph_no_rectangle :
    ∀ i i' j j' : Fin 4, i ≠ i' → j ≠ j' →
      (fourColumnWitness i j && fourColumnWitness i j' &&
       fourColumnWitness i' j && fourColumnWitness i' j') = false := by
  decide

theorem nine_edge_graph_has_nine_edges :
    ((List.finRange 4).flatMap fun i =>
       (List.finRange 4).filter fun j => fourColumnWitness i j).length = 9 := by
  decide

def rowPairs (d : Nat) : Nat :=
  match d with
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 6

theorem pair_budget_at_most_nine {a b c d : Nat}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4)
    (h : rowPairs a + rowPairs b + rowPairs c + rowPairs d ≤ 6) :
    a + b + c + d ≤ 9 := by
  have localBound : ∀ x ≤ 4, 2 * x ≤ rowPairs x + 3 := by
    intro x hx
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx' with h0|h1|h2|h3|h4 <;> subst x <;> decide
  have a' := localBound a ha
  have b' := localBound b hb
  have c' := localBound c hc
  have d' := localBound d hd
  omega

#print axioms parity_agree
#print axioms parity_flip
#print axioms flipOne_here
#print axioms flipOne_else
#print axioms parity_resolves_iff
#print axioms parity_zero
#print axioms required_coordinate_precludes_answer
#print axioms tree_agrees_on_path
#print axioms exact_tree_reads_each_required_coordinate
#print axioms request_signature_injective
#print axioms coordinate_requests_identify_columns
#print axioms linear_character_pair
#print axioms nine_edge_graph_no_rectangle
#print axioms nine_edge_graph_has_nine_edges
#print axioms pair_budget_at_most_nine

end Requests

