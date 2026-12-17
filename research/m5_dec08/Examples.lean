import Std

/-! Two selectable actions at each of two late queries, integer interval
starts, and five initial sheet identifiers. "Packed" quantifies one encoder
for all queries. Each column choice serves its entire message cell. -/
namespace M5Dec08.Examples

abbrev Row := Fin 5
abbrev Query := Bool
abbrev Action := Bool

def start (q : Query) (a : Action) (x : Row) : Nat :=
  (match q, a with
   | false, false => [1,0,3,5,2]
   | false, true  => [2,0,4,5,3]
   | true, false  => [0,1,5,3,2]
   | true, true   => [0,2,5,4,3] : List Nat)[x.val]!

def column (d : Nat) (s : Row → Bool) (q : Query) (a : Action) : Prop :=
  ∀ x y, x ≠ y → s x = true → s y = true →
    start q a x + d ≤ start q a y ∨ start q a y + d ≤ start q a x

def goodAt (d : Nat) (s : Row → Bool) (q : Query) : Prop :=
  column d s q false ∨ column d s q true

def good (d : Nat) (s : Row → Bool) : Prop := ∀ q, goodAt d s q

def packed (d : Nat) {k : Nat} (e : Row → Fin k) : Prop :=
  ∀ m, good d (fun x => decide (e x = m))

def allLeaves (s : Row → Bool) : Prop :=
  s 0 = true ∧ s 1 = true ∧ s 2 = true ∧ s 3 = true

def badStar (s : Row → Bool) : Prop :=
  s 4 = true ∧ (s 0 = true ∨ s 1 = true ∨ s 2 = true ∨ s 3 = true)

private def bits (b₀ b₁ b₂ b₃ b₄ : Bool) (x : Row) : Bool :=
  [b₀,b₁,b₂,b₃,b₄].get x

private theorem bits_eta (s : Row → Bool) : bits (s 0) (s 1) (s 2) (s 3) (s 4) = s := by
  funext x
  have all : ∀ z : Row, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have h := all x
  rcases h with h|h|h|h|h <;> subst x <;> rfl

private theorem all_bits {P : (Row → Bool) → Prop}
    (hp : ∀ a b c d e, P (bits a b c d e)) : ∀ s, P s := by
  intro s
  simpa only [bits_eta] using hp (s 0) (s 1) (s 2) (s 3) (s 4)

theorem injective_columns :
    ∀ q a x y, start q a x = start q a y → x = y := by decide

theorem zero_noise_one : good 1 (fun _ => true) := by unfold good goodAt column; decide

/-- Exact robust feasibility of every subset, including the empty set. -/
theorem whole_cell_iff (s : Row → Bool) : good 2 s ↔ ¬badStar s ∧ ¬allLeaves s := by
  apply all_bits (P := fun t => good 2 t ↔ ¬badStar t ∧ ¬allLeaves t) _ s
  unfold good goodAt column badStar allLeaves
  decide

/-- All proper subsets of the four leaves pass both late queries. The four
leaves themselves fail. -/
theorem minimal_quartet (s : Row → Bool) (noCenter : s 4 = false) :
    good 2 s ↔ ¬allLeaves s := by
  rw [whole_cell_iff]; simp [badStar, noCenter]

theorem joint_three : packed 2
    (fun x => ([0,0,0,1,2] : List (Fin 3)).get x) := by
  unfold packed good goodAt column; decide

/-- The two hard center-leaf pairs for each query separately can be split
with a single bit when that query is known at encoding time. -/
def singleCode (q : Query) (x : Row) : Bool :=
  match q with
  | false => ([true,false,true,false,false] : List Bool).get x
  | true  => ([false,true,false,true,false] : List Bool).get x

theorem single_two : ∀ q b, goodAt 2 (fun x => decide (singleCode q x = b)) q := by
  unfold goodAt column; decide

theorem single_no_one : ∀ q, ¬goodAt 2 (fun _ => true) q := by
  unfold goodAt column; decide

theorem joint_no_two (e : Row → Fin 2) : ¬packed 2 e := by
  intro h
  have opposing (i : Row) (hi : i.val < 4) : e i ≠ e 4 := by
    intro he
    have safe := ((whole_cell_iff _).mp (h (e 4))).1
    have choices : ∀ z : Row, z.val < 4 → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hchoices := choices i hi
    apply safe
    refine ⟨by simp, ?_⟩
    rcases hchoices with hr|hr|hr|hr <;> subst i <;> simp [he]
  have same (i : Row) (hi : i.val < 4) : e i = e 0 := by
    have ho := opposing i hi
    have hz := opposing 0 (by decide)
    omega
  have avoid := ((whole_cell_iff _).mp (h (e 0))).2
  apply avoid
  exact ⟨by simp, by simp [same 1 (by decide)], by simp [same 2 (by decide)],
    by simp [same 3 (by decide)]⟩

def light (s : Row → Bool) : Prop := ([s 0,s 1,s 2,s 3,s 4].count true) ≤ 3

/-- The center-versus-leaves binary encoding passes every test on at most
three rows in either cell. -/
theorem passes_all_triples (s : Row → Bool) :
    light s → (∀ x y, s x = true → s y = true → (x = 4 ↔ y = 4)) → good 2 s := by
  apply all_bits (P := fun t => light t →
    (∀ x y, t x = true → t y = true → (x = 4 ↔ y = 4)) → good 2 t) _ s
  simp only [whole_cell_iff]
  unfold light badStar allLeaves
  decide

theorem fails_even_pair :
    ¬good 2 (fun x => decide (x = 0 ∨ x = 4)) := by
  unfold good goodAt column; decide

/-- Abstract size lower bound. For at most four rows every proper subset
has at most three rows. On a set with two distinct elements, any binary
partition that passes tests on all proper monochromatic subsets yields a
genuinely feasible binary partition. Singleton inputs already pass a
three-row test on the whole input. -/
theorem binary_from_proper {X : Type} (u v : X) (uv : u ≠ v)
    (F : (X → Prop) → Prop) (e : X → Bool)
    (ok : ∀ (b : Bool) (s : X → Prop), (∀ x, s x → e x = b) →
      (∃ x, ¬s x) → F s) :
    ∃ f : X → Bool, ∀ b, F (fun x => f x = b) := by
  classical
  by_cases both : ∀ b, ∃ x, e x = b
  · refine ⟨e, fun b => ok b _ (fun _ h => h) ?_⟩
    obtain ⟨x,h⟩ := both (!b)
    exact ⟨x, by cases b <;> simp_all⟩
  · have constant (x : X) : e x = e u := by
      apply Classical.byContradiction
      intro ne
      apply both
      intro b
      by_cases hx : e x = b
      · exact ⟨x,hx⟩
      · exact ⟨u, by cases h₁ : e x <;> cases h₂ : e u <;> cases b <;> simp_all⟩
    let f (x : X) : Bool := decide (x = u)
    refine ⟨f, fun b => ok (e u) _ (fun x _ => constant x) ?_⟩
    cases b with
    | false => exact ⟨u, by simp [f]⟩
    | true => exact ⟨v, by simp [f, Ne.symm uv]⟩

/-- At most three distinct rows satisfy a predicate. -/
def atMostThree {X : Type} (s : X → Prop) : Prop :=
  ∀ i j k l, s i → s j → s k → s l →
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l

/-- For every table on at most four rows the binary triple test already
implies a genuine two-label protocol, for *any* family of allowed cells
F that satisfies the assumed tests. No geometry or table enumeration is
needed. A constant test encoding may need to be split into two cells. -/
theorem truncation_exact_up_to_four {n : Nat} (hn : n ≤ 4)
    (F : (Fin n → Prop) → Prop) (e : Fin n → Bool)
    (tested : ∀ b s, (∀ x, s x → e x = b) → atMostThree s → F s) :
    ∃ f : Fin n → Bool, ∀ b, F (fun x => f x = b) := by
  by_cases two : 2 ≤ n
  · apply binary_from_proper (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n)
        (by intro eq; have := congrArg Fin.val eq; simp at this) F e
    intro b s mono proper
    apply tested b s mono
    obtain ⟨t, absent⟩ := proper
    have four : ∀ a b c d z : Fin 4, a ≠ z → b ≠ z → c ≠ z → d ≠ z →
        a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide
    have same (i j : Fin n) (h : i.castLE hn = j.castLE hn) : i = j :=
      Fin.ext (congrArg (fun v : Fin 4 => v.val) h)
    have miss (i : Fin n) (hi : s i) : i.castLE hn ≠ t.castLE hn := by
      intro eq
      exact absent (same i t eq ▸ hi)
    intro i j k l hi hj hk hl
    rcases four _ _ _ _ _ (miss i hi) (miss j hj) (miss k hk) (miss l hl) with
        h|h|h|h|h|h <;> simp [same _ _ h]
  · refine ⟨e, fun b => tested b _ (fun _ h => h) ?_⟩
    intro i j _ _ _ _ _ _
    exact Or.inl (Fin.ext (by omega))

abbrev Four := Fin 4
def closeOnFour (col : Four → Fin 5) (x y : Four) : Prop :=
  x ≠ y ∧ (col x).val < (col y).val + 2 ∧ (col y).val < (col x).val + 2

def meetOnFour (i j x y : Four) : Prop := i = x ∨ i = y ∨ j = x ∨ j = y

/-- In a span of four, four distinct integer starts force at least one
close pair meeting any prescribed two rows. Kernel reduction checks the
four starts after translating the smallest possible start to zero. -/
theorem narrow_incidence (col : Four → Fin 5)
    (inj : ∀ x y, col x = col y → x = y) (i j : Four) (ne : i ≠ j) :
    ¬ (∀ x y, meetOnFour i j x y → ¬closeOnFour col x y) := by
  let tab (a b c d : Fin 5) (x : Four) := [a,b,c,d].get x
  have htab : ∀ (a b c d : Fin 5), (∀ x y, tab a b c d x = tab a b c d y → x = y) →
      ∀ i j : Four, i ≠ j → ¬(∀ x y, meetOnFour i j x y → ¬closeOnFour (tab a b c d) x y) := by
    unfold closeOnFour meetOnFour
    decide
  have eq : tab (col 0) (col 1) (col 2) (col 3) = col := by
    funext x
    have all : ∀ z : Four, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases all x with h|h|h|h <;> subst x <;> rfl
  have hh := htab (col 0) (col 1) (col 2) (col 3)
  rw [eq] at hh
  exact hh inj i j ne

/-- For any two injective columns in span four a common cell containing
four sheets already fails on a pair or triple: two witness pairs meet.
The five-row table above attains span five with a genuinely quartic cell. -/
theorem no_quartic_in_span_four (l r : Four → Fin 5)
    (linj : ∀ x y, l x = l y → x = y) (rinj : ∀ x y, r x = r y → x = y) :
    ∃ i j x y, closeOnFour l i j ∧ closeOnFour r x y ∧ meetOnFour i j x y := by
  classical
  have p : ∃ i j, closeOnFour l i j := by
    apply Classical.byContradiction
    intro no
    exact narrow_incidence l linj 0 1 (by decide) (fun i j _ h => no ⟨i,j,h⟩)
  obtain ⟨i,j,h⟩ := p
  apply Classical.byContradiction
  intro no
  exact narrow_incidence r rinj i j h.1 (fun x y m c => no ⟨i,j,x,y,h,c,m⟩)

#print axioms injective_columns
#print axioms zero_noise_one
#print axioms whole_cell_iff
#print axioms minimal_quartet
#print axioms joint_three
#print axioms single_two
#print axioms single_no_one
#print axioms joint_no_two
#print axioms passes_all_triples
#print axioms fails_even_pair
#print axioms binary_from_proper
#print axioms truncation_exact_up_to_four
#print axioms narrow_incidence
#print axioms no_quartic_in_span_four
#print axioms bits_eta
#print axioms all_bits

end M5Dec08.Examples
