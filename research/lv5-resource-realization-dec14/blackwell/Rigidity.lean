import Std

/-! Rounding a one-bit protocol for ANY finite balanced dictionary.
    A decoder address and its sign form a dictionary entry: if the
    decoder wants to emit b for message m at j, this entry is
    f_j(x) xor (b xor m), so success is equivalently entry(x) = m. -/
namespace Reset
set_option maxHeartbeats 4000000

structure Law (A : Type) where
  E : (A → Rat) → Rat
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ f g, (∀ x, f x ≤ g x) → E f ≤ E g

variable {A I : Type}

def ind (b : Bool) : Rat := if b then 1 else 0
def diff [DecidableEq I] (i j : I) : Rat := if i = j then 0 else 1

theorem ind_bounds (b : Bool) : 0 ≤ ind b ∧ ind b ≤ 1 := by cases b <;> decide
theorem diff_bounds [DecidableEq I] (i j : I) : 0 ≤ diff i j ∧ diff i j ≤ 1 := by
  unfold diff; split <;> decide

theorem E_eq (P : Law A) (f g : A → Rat) (hf : ∀ x, f x = g x) :
    P.E f = P.E g := congrArg P.E (funext hf)

theorem E_bounds (P : Law A) (f : A → Rat) (a b : Rat)
    (hf : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ P.E f ∧ P.E f ≤ b := by
  have l := P.mono (fun _ => a) f (fun x => (hf x).1)
  have r := P.mono f (fun _ => b) (fun x => (hf x).2)
  rw [P.const] at l r; exact ⟨l,r⟩

theorem E_le_add (P : Law A) (f g h : A → Rat) (hf : ∀ x, f x ≤ g x + h x) :
    P.E f ≤ P.E g + P.E h := by
  rw [←P.add]; exact P.mono _ _ hf

structure Dictionary (A I : Type) where
  source : Law A
  bit : I → A → Bool
  gap : Rat
  gpos : 0 < gap
  ghalf : gap ≤ 1/2
  balance : ∀ i, source.E (fun x => ind (bit i x)) = 1/2
  separate : ∀ i j, i ≠ j →
    gap ≤ source.E (fun x => diff (bit i x) (bit j x))

structure Sender (A : Type) where
  one : A → Rat
  valid : ∀ x, 0 ≤ one x ∧ one x ≤ 1

def err (p : Rat) (b : Bool) : Rat := if b then 1-p else p
def leftErr (p : Rat) (b : Bool) : Rat := if b then 1-p else 0
def rightErr (p : Rat) (b : Bool) : Rat := if b then 0 else p

variable (D : Dictionary A I) (S : Sender A)
def cost (i : I) := D.source.E (fun x => err (S.one x) (D.bit i x))
def rate := D.source.E S.one
def leftRisk (i : I) := D.source.E (fun x => leftErr (S.one x) (D.bit i x))
def rightRisk (i : I) := D.source.E (fun x => rightErr (S.one x) (D.bit i x))

theorem cost_bounds (i : I) : 0 ≤ cost D S i ∧ cost D S i ≤ 1 := by
  apply E_bounds
  intro x
  have hp := S.valid x
  unfold err; split <;> grind

theorem rate_bounds : 0 ≤ rate D S ∧ rate D S ≤ 1 :=
  E_bounds D.source S.one 0 1 S.valid

theorem mismatch_bounds (i : I) :
    1/2 - cost D S i ≤ rate D S ∧ rate D S ≤ 1/2 + cost D S i := by
  have a := E_le_add D.source (fun x => ind (D.bit i x)) S.one
    (fun x => err (S.one x) (D.bit i x)) (by
      intro x; have h := S.valid x
      unfold ind err; cases D.bit i x <;> simp <;> grind)
  have b := E_le_add D.source S.one (fun x => ind (D.bit i x))
    (fun x => err (S.one x) (D.bit i x)) (by
      intro x; have h := S.valid x
      unfold ind err; cases D.bit i x <;> simp <;> grind)
  rw [D.balance] at a b
  change (1:Rat)/2 ≤ rate D S + cost D S i at a
  exact ⟨by grind,b⟩

theorem pair_gap (i j : I) (hi : i ≠ j) :
    D.gap ≤ cost D S i + cost D S j := by
  apply Rat.le_trans (D.separate i j hi)
  apply E_le_add
  intro x; have h := S.valid x
  cases hx : D.bit i x <;> cases hy : D.bit j x <;> simp [err,diff] <;> grind

theorem left_identity (i : I) :
    2*leftRisk D S i + rate D S = cost D S i + 1/2 := by
  unfold leftRisk rate cost
  rw [← D.balance i,← D.source.mul,← D.source.add,← D.source.add]
  apply E_eq; intro x
  unfold ind leftErr err; cases D.bit i x <;> simp <;> grind

theorem right_identity (i : I) :
    2*rightRisk D S i + 1/2 = cost D S i + rate D S := by
  unfold rightRisk rate cost
  rw [← D.balance i,← D.source.mul,← D.source.add,← D.source.add]
  apply E_eq; intro x
  unfold ind rightErr err; cases D.bit i x <;> simp <;> grind

theorem actual_average (P Q : Law I) :
    2*(P.E (leftRisk D S) + Q.E (rightRisk D S)) =
      P.E (cost D S) + Q.E (cost D S) := by
  have l := E_eq P (fun i => 2*leftRisk D S i + rate D S)
    (fun i => cost D S i + 1/2) (left_identity D S)
  have r := E_eq Q (fun i => 2*rightRisk D S i + 1/2)
    (fun i => cost D S i + rate D S) (right_identity D S)
  rw [P.add,P.mul,P.const,P.add,P.const] at l
  rw [Q.add,Q.mul,Q.const,Q.add,Q.const] at r
  grind

theorem least_cost (xs : List I) (h : ∃ x, x ∈ xs) :
    ∃ i ∈ xs, ∀ j ∈ xs, cost D S i ≤ cost D S j := by
  let f := cost D S
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    by_cases h1 : ∃ x, x ∈ xs
    · obtain ⟨k,hk,hmin⟩ := ih h1
      rcases (Rat.le_total : f i ≤ f k ∨ f k ≤ f i) with ha | hb
      · refine ⟨i,by simp,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a|a
        · subst j; exact Rat.le_refl
        · exact Rat.le_trans ha (hmin _ a)
      · refine ⟨k,by simp [hk],?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with a|a
        · subst j; exact hb
        · exact hmin _ a
    · refine ⟨i,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with a|a
      · subst j; exact Rat.le_refl
      · exact False.elim (h1 ⟨j,a⟩)

variable [DecidableEq I]

def off (P : Law I) (i : I) := P.E (diff i)
def uniformOff (P Q : Law I) (i : I) := (off P i + off Q i)/2
def logicalError (P Q : Law I) := P.E (leftRisk D S) + Q.E (rightRisk D S)
def tripleFailure (P Q : Law I) (i : I) :=
  D.source.E (fun x =>
    if D.bit i x then 1-S.one x + S.one x * off Q i
                 else S.one x + (1-S.one x)*off P i)

theorem off_bounds (P : Law I) (i : I) : 0 ≤ off P i ∧ off P i ≤ 1 :=
  E_bounds P (diff i) 0 1 (diff_bounds i)

theorem decoder_bounds (P : Law I) (i : I) (h : ∀ j, cost D S i ≤ cost D S j) :
    cost D S i ≤ P.E (cost D S) ∧
    cost D S i + (D.gap - 2 * cost D S i)*off P i ≤ P.E (cost D S) := by
  have m := P.mono (fun _ => cost D S i) _ h
  rw [P.const] at m
  have g := P.mono (fun j => cost D S i + (D.gap - 2 * cost D S i)*diff i j)
    (cost D S) (by
      intro j
      by_cases eq : i = j
      · subst j; simp [diff] <;> grind
      · have z := pair_gap D S i j eq
        simp [diff,eq] <;> grind)
  rw [P.add,P.mul,P.const] at g
  exact ⟨m,g⟩

theorem off_weighted (P Q : Law I) (i : I) :
    (1-rate D S)*off P i + rate D S*off Q i ≤
    (1+2*cost D S i)*uniformOff P Q i := by
  have h := mismatch_bounds D S i
  have l := (off_bounds P i).1
  have r := (off_bounds Q i).1
  have a := Rat.mul_nonneg (show 0 ≤ 1/2 + cost D S i - rate D S by grind) r
  have b := Rat.mul_nonneg (show 0 ≤ rate D S - (1/2 - cost D S i) by grind) l
  unfold uniformOff; grind

theorem triple_upper (P Q : Law I) (i : I) :
    tripleFailure D S P Q i ≤
    cost D S i + (1 + 2 * cost D S i)* uniformOff P Q i := by
  have h := E_le_add D.source
    (fun x => if D.bit i x then 1-S.one x + S.one x * off Q i
                            else S.one x + (1-S.one x)*off P i)
    (fun x => err (S.one x) (D.bit i x))
    (fun x => off P i + (off Q i - off P i)*S.one x) (by
      intro x; have p := S.valid x
      have l := Rat.mul_nonneg (off_bounds Q i).1 p.1
      have r := Rat.mul_nonneg (off_bounds P i).1 (show 0 ≤ 1-S.one x by grind)
      cases D.bit i x <;> simp [err] <;> grind)
  rw [D.source.add,D.source.const,D.source.mul] at h
  have g := off_weighted D S P Q i
  unfold tripleFailure cost
  unfold rate cost at g
  grind

theorem triple_bounds (P Q : Law I) (i : I) :
    0 ≤ tripleFailure D S P Q i ∧ tripleFailure D S P Q i ≤ 1 := by
  apply E_bounds
  intro x; have p := S.valid x
  have l := off_bounds P i; have r := off_bounds Q i
  have l₁ := Rat.mul_nonneg l.1 (show 0 ≤ 1-S.one x by grind)
  have l₂ := Rat.mul_nonneg (show 0 ≤ 1-off P i by grind) (show 0 ≤ 1-S.one x by grind)
  have r₁ := Rat.mul_nonneg r.1 p.1
  have r₂ := Rat.mul_nonneg (show 0 ≤ 1-off Q i by grind) p.1
  cases D.bit i x <;> simp <;> grind

theorem utility_bound (a u e d : Rat) (am : 0 ≤ a) (em : a ≤ e)
    (base : a + (d-2*a)*u ≤ e) (small : 2*e < d) :
    d*u ≤ e := by
  have st : u ≤ 1/2 := by
    apply Classical.byContradiction; intro st
    have z := Rat.mul_pos (show 0 < d - 2*a by grind) (show 0 < u - 1/2 by grind)
    grind
  have c := Rat.mul_nonneg am (show 0 ≤ 1-2*u by grind)
  grind

theorem universal_rounding (a u e d m : Rat) (am : 0 ≤ a) (em : a ≤ e)
    (u1 : u ≤ 1) (dpos : 0 < d) (dhalf : d ≤ 1/2)
    (base : a + (d-2*a)*u ≤ e) (m1 : m ≤ 1) (mb : m ≤ a + (1+2*a)*u) :
    d*u ≤ 2*e ∧ d*m ≤ 2*e ∧ (6*e ≤ d → d*m ≤ e ∧ d*u ≤ e) := by
  by_cases small : 2*e < d
  · have ub := utility_bound a u e d am em base small
    have z := Rat.mul_nonneg (Rat.le_of_lt dpos)
      (show 0 ≤ a + (1+2*a)*u - m by grind)
    have z₁ := Rat.mul_nonneg am (show 0 ≤ 1 - d - 2*d*u by grind)
    refine ⟨by grind, by grind,?_⟩
    intro h
    have bound : u ≤ 1/6 := by
      apply Classical.byContradiction; intro ua
      have p := Rat.mul_pos dpos (show 0 < u - 1/6 by grind)
      grind
    have z₂ := Rat.mul_nonneg am (show 0 ≤ 1 - d - 2*u - 2*d*u by grind)
    exact ⟨by grind,ub⟩
  · have a₁ := Rat.mul_nonneg (Rat.le_of_lt dpos) (show 0 ≤ 1-u by grind)
    have a₂ := Rat.mul_nonneg (Rat.le_of_lt dpos) (show 0 ≤ 1-m by grind)
    grind

/-- Uniform-message mismatch and actual triple mismatch simultaneously.
    The representative depends on the sender only, not the decoder. -/
theorem dictionary_rounding (xs : List I) (full : ∀ i, i ∈ xs) (first : I) :
    ∃ i, ∀ P Q : Law I,
      D.gap * uniformOff P Q i ≤ 2 * logicalError D S P Q ∧
      D.gap * tripleFailure D S P Q i ≤ 2 * logicalError D S P Q ∧
      (6 * logicalError D S P Q ≤ D.gap →
       D.gap * tripleFailure D S P Q i ≤ logicalError D S P Q ∧
       D.gap * uniformOff P Q i ≤ logicalError D S P Q) := by
  obtain ⟨i,_,hi⟩ := least_cost D S xs ⟨first,full first⟩
  refine ⟨i,?_⟩
  intro P Q
  have p := decoder_bounds D S P i (fun j => hi j (full j))
  have q := decoder_bounds D S Q i (fun j => hi j (full j))
  have b := actual_average D S P Q
  have op := off_bounds P i; have oq := off_bounds Q i
  exact universal_rounding _ _ _ _ _ (cost_bounds D S i).1
    (by unfold logicalError; grind)
    (by unfold uniformOff; grind)
    D.gpos D.ghalf (by unfold logicalError uniformOff; grind)
    (triple_bounds D S P Q i).2 (triple_upper D S P Q i)

end Reset
