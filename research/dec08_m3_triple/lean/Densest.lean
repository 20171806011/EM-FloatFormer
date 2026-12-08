import LongWedges

namespace M3Densest
open M3Dec08Wedges

abbrev Graph := Nat → Nat → Bool
abbrev Box := List Nat × List Nat
def vertices (s : Box) := s.1.length + s.2.length
def mass (g : Graph) (s : Box) := edges s.1 s.2 g
def rowDegree (g : Graph) (s : Box) (i : Nat) := ws s.2 (fun j => bit (g i j))
def colDegree (g : Graph) (s : Box) (j : Nat) := ws s.1 (fun i => bit (g i j))

/-- All vertex-induced subgraphs, with the original orders and physical labels. -/
def within (s t : Box) : Prop := s.1.Sublist t.1 ∧ s.2.Sublist t.2
private def denom (s : Box) := max 1 (vertices s)
private def atMost (g : Graph) (s t : Box) :=
  mass g s * denom t ≤ mass g t * denom s

private theorem transitive {g : Graph} {s t u : Box}
    (h : atMost g s t) (j : atMost g t u) : atMost g s u := by
  unfold atMost at *
  apply Nat.le_of_mul_le_mul_right (c := denom t) _ (by unfold denom; omega)
  calc
    mass g s * denom u * denom t = (mass g s * denom t)*denom u := by grind
    _ ≤ (mass g t * denom s)*denom u := Nat.mul_le_mul_right _ h
    _ = (mass g t * denom u)*denom s := by grind
    _ ≤ (mass g u * denom t)*denom s := Nat.mul_le_mul_right _ j
    _ = _ := by grind

private def choices : List Nat → List (List Nat)
  | [] => [[]]
  | i :: is => choices is ++ (choices is).map (i :: ·)

private theorem mem_choices {l r : List Nat} : l ∈ choices r ↔ l.Sublist r := by
  constructor
  · induction r generalizing l with
    | nil => simp [choices]
    | cons x xs ih =>
      simp only [choices,List.mem_append,List.mem_map]
      rintro (h | ⟨s,hs,rfl⟩)
      · exact (ih h).cons x
      · exact (ih hs).cons_cons x
  · intro sub
    induction sub with
    | slnil => simp [choices]
    | cons a _ ih => simp [choices, ih]
    | cons_cons a _ ih => simp [choices, ih]

private def boxes (p : Box) : List Box :=
  (choices p.1).flatMap (fun xs => (choices p.2).map (xs, ·))

private theorem mem_boxes {q p : Box} : q ∈ boxes p ↔ within q p := by
  rcases q with ⟨r,c⟩
  simp [boxes,within,List.mem_flatMap,List.mem_map,mem_choices]

private theorem best (g : Graph) (start : Box) (candidates : List Box) :
    ∃ s, (s = start ∨ s ∈ candidates) ∧ atMost g start s ∧
          ∀ t ∈ candidates, atMost g t s := by
  induction candidates generalizing start with
  | nil => exact ⟨start,Or.inl rfl,Nat.le_refl _,by simp⟩
  | cons y ys ih =>
    by_cases h : atMost g start y
    · obtain ⟨s,mem,hs,hy⟩ := ih y
      refine ⟨s,?_,transitive h hs,?_⟩
      · rcases mem with rfl | mem <;> simp_all
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact hy _ ht
    · have flip : atMost g y start := by unfold atMost at *; omega
      obtain ⟨s,mem,hs,hy⟩ := ih start
      refine ⟨s,?_,hs,?_⟩
      · rcases mem with rfl | mem <;> simp_all
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact transitive flip hs
        · exact hy _ ht

private theorem bounds {g : Graph} {s : Box} (h : 0 < mass g s) :
    0 < s.1.length ∧ 0 < s.2.length := by
  rcases s with ⟨r,c⟩
  cases r with
  | nil => simp [mass,edges,ws] at h
  | cons x xs =>
    cases c with
    | nil =>
      have aux (us : List Nat) : (us.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
        induction us <;> simp_all
      simp [mass,edges,ws,aux] at h
    | cons y ys => simp

private theorem sum_erase (xs : List Nat) (i : Nat) (f : Nat → Nat) (hi : i ∈ xs) :
    ws (xs.erase i) f + f i = ws xs f := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases hx : x = i
    · subst x
      simp [ws,Nat.add_comm]
    · rw [List.erase_cons_tail (by simpa using hx)]
      have h := ih (by simpa [Ne.symm hx] using hi)
      change f x + ws (xs.erase i) f + f i = f x + ws xs f
      omega

private theorem sum_add (xs : List Nat) (f h : Nat → Nat) :
    ws xs f + ws xs h = ws xs (fun i => f i + h i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + ws xs f) + (h x + ws xs h) = (f x + h x) + ws xs _
    omega

private theorem sum_congr (xs : List Nat) {f h : Nat → Nat} (same : ∀ i, f i = h i) :
    ws xs f = ws xs h := by
  simp [ws, funext same]

private theorem degree_from_delete (E A d E' : Nat) (h : E'+d = E) (hA : 2 ≤ A)
    (maximal : E'*A ≤ E*(A-1)) : E ≤ d*A := by
  have h1 : E'*A + d*A = E*A := by rw [←Nat.add_mul,h]
  have h2 : E*(A-1)+E = E*A := by rw [←Nat.mul_succ]; congr 1; omega
  omega

/-- On any nonempty finite matrix there exists a positive induced submatrix
maximizing the exact edge/vertex ratio. Every listed vertex in this
submatrix has degree at least this same ratio. All statements use
cross multiplication of the actual counts and keep the original labels. -/
theorem densest (g : Graph) (p : Box) (nonempty : 0 < mass g p) :
    ∃ s : Box, within s p ∧ 0 < mass g s ∧
      (∀ t : Box, within t p →
        mass g t * vertices s ≤ mass g s * vertices t) ∧
      (∀ i ∈ s.1, mass g s ≤ rowDegree g s i * vertices s) ∧
      (∀ j ∈ s.2, mass g s ≤ colDegree g s j * vertices s) := by
  have parent : within p p := ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  obtain ⟨s,mem,base,all⟩ := best g p (boxes p)
  have inside : within s p := mem.elim (fun e => e ▸ parent) (fun h => mem_boxes.mp h)
  have mh : 0 < mass g s := by
    unfold atMost at base
    have h := Nat.mul_pos nonempty (show 0 < denom s by unfold denom; omega)
    by_cases hz : mass g s = 0
    · rw [hz,Nat.zero_mul] at base; omega
    · omega
  obtain ⟨rpos,cpos⟩ := bounds mh
  have A : 2 ≤ vertices s := by unfold vertices; omega
  have maxratio (t : Box) (ht : within t p) :
      mass g t * vertices s ≤ mass g s * vertices t := by
    have h := all t (mem_boxes.mpr ht)
    by_cases zero : mass g t = 0
    · simp [zero]
    · have ⟨r,c⟩ := bounds (show 0 < mass g t by omega)
      have At : 1 ≤ vertices t := by unfold vertices; omega
      simpa [atMost,denom,Nat.max_eq_right (by omega : 1 ≤ vertices s),
        Nat.max_eq_right At] using h
  refine ⟨s,inside,mh,maxratio,?_,?_⟩
  · intro i hi
    let t : Box := (s.1.erase i,s.2)
    have ht : within t p := ⟨List.erase_sublist.trans inside.1,inside.2⟩
    have d : mass g t + rowDegree g s i = mass g s := sum_erase s.1 i _ hi
    have size : vertices t = vertices s - 1 := by
      simp only [t,vertices,List.length_erase_of_mem hi]; omega
    have h := maxratio t ht
    rw [size] at h
    exact degree_from_delete _ _ _ _ d A h
  · intro j hj
    let t : Box := (s.1,s.2.erase j)
    have ht : within t p := ⟨inside.1,List.erase_sublist.trans inside.2⟩
    have d : mass g t + colDegree g s j = mass g s := by
      change ws s.1 (fun i => ws (s.2.erase j) (fun k => bit (g i k))) +
          ws s.1 (fun i => bit (g i j)) = _
      rw [sum_add]
      exact sum_congr _ (fun i => sum_erase s.2 j _ hj)
    have size : vertices t = vertices s - 1 := by
      simp only [t,vertices,List.length_erase_of_mem hj]; omega
    have h := maxratio t ht
    rw [size] at h
    exact degree_from_delete _ _ _ _ d A h

private theorem sum_sub {xs ys : List Nat} (h : xs.Sublist ys) (f : Nat → Nat) :
    ws xs f ≤ ws ys f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih =>
    exact Nat.le_trans ih (Nat.le_add_left _ (f x))
  | cons_cons x _ ih => exact Nat.add_le_add_left ih (f x)

private theorem sum_mono (xs : List Nat) (f h : Nat → Nat)
    (point : ∀ i ∈ xs, f i ≤ h i) : ws xs f ≤ ws xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (point x (by simp))
      (ih (fun i hi => point i (by simp [hi])))

/-- Deleting labels does not create edges. -/
theorem mass_sub {g : Graph} {s t : Box} (h : within s t) : mass g s ≤ mass g t := by
  apply Nat.le_trans (sum_sub h.1 _)
  apply sum_mono
  intro i _
  exact sum_sub h.2 _

/-- A maximizer also dominates graphs formed by deleting arbitrary original
edges, restricting comparison to the two lists of the competing subgraph.
In particular the selected matrix has at most the original number of edges. -/
theorem densest_subgraph (g : Graph) (p : Box) (nonempty : 0 < mass g p) :
    ∃ s : Box, within s p ∧ 0 < mass g s ∧ mass g s ≤ mass g p ∧
      (∀ (t : Box) (g' : Graph), within t p →
        (∀ i ∈ t.1, ∀ j ∈ t.2, g' i j = true → g i j = true) →
        mass g' t * vertices s ≤ mass g s * vertices t) ∧
      (∀ i ∈ s.1, mass g s ≤ rowDegree g s i * vertices s) ∧
      (∀ j ∈ s.2, mass g s ≤ colDegree g s j * vertices s) := by
  obtain ⟨s,inside,hE,mx,rows,cols⟩ := densest g p nonempty
  refine ⟨s,inside,hE,mass_sub inside,?_,rows,cols⟩
  intro t g' ht hmask
  have cap : mass g' t ≤ mass g t := by
    apply sum_mono
    intro i hi
    apply sum_mono
    intro j hj
    cases h : g' i j with
    | false => simp [bit]
    | true => simp [hmask i hi j hj h]
  exact Nat.le_trans (Nat.mul_le_mul_right _ cap) (mx t ht)

#print axioms densest
#print axioms mass_sub
#print axioms densest_subgraph
end M3Densest
