import Calendar
namespace Reset

/-- The maximum number of one-per-tick hits repayable on this suffix.
At most one hit can come from its first tick. -/
def rank : List ℕ → ℕ
  | [] => 0
  | c::cs => min (c+cs.sum) (1+rank cs)

/-- Compare after every number of elapsed read slots. Missing tails
are zero, so the calendars need not have equal nominal lengths. -/
def Covers (strong weak : List ℕ) :=
  ∀ j : ℕ,rank (weak.drop j)≤rank (strong.drop j)

theorem rank_slots (cs : List ℕ) : rank cs≤cs.sum := by
  cases cs with
  | nil => exact le_rfl
  | cons c cs => rw [rank,List.sum_cons];omega

theorem rank_time (cs : List ℕ) : rank cs≤cs.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => rw [rank,List.length_cons];omega

theorem head_interval (c : ℕ) (cs : List ℕ) :
    rank cs≤rank (c::cs) ∧ rank (c::cs)≤rank cs+1 := by
  have h := rank_slots cs
  rw [rank]
  omega

theorem adjacent (cs : List ℕ) (j : ℕ) :
    rank (cs.drop (j+1))≤rank (cs.drop j) ∧
    rank (cs.drop j)≤rank (cs.drop (j+1))+1 := by
  rw [←List.drop_drop]
  cases cs.drop j with
  | nil => exact ⟨le_rfl,Nat.zero_le _⟩
  | cons c cs => exact head_interval c cs

theorem tail_order {c d : ℕ} {cs ds : List ℕ} (ord : Covers (d::ds) (c::cs)) :
    Covers ds cs := by
  intro j
  simpa only [List.drop_succ_cons] using ord (j+1)

/-- The tail comparison is enough for every continuation, even with
different nominal money budgets when effective credit is ordered. -/
theorem credit_order (s z : ℕ) {a b : ℕ} {cs ds : List ℕ}
    (ord : Covers ds cs) (credit : min a (rank cs)≤min b (rank ds)) :
    capacity s z a cs≤capacity s z b ds := by
  induction cs generalizing s z a b ds with
  | nil => exact positive _ _ _ _
  | cons c cs ih =>
    by_cases live : 0<s ∧ 0<z ∧ 0<min a (c+cs.sum)
    · have high : 0<min a (rank (c::cs)) := by rw [rank];omega
      cases ds with
      | nil => rw [rank] at credit;omega
      | cons d ds =>
        have tail := tail_order ord
        have p : rank cs≤rank ds := tail 0
        rw [rank,rank] at credit
        rw [split _ _ _ _ _ live.1 live.2.1 live.2.2,
            split s z b d ds live.1 live.2.1 (by omega)]
        exact Nat.add_le_add (ih _ _ tail (by omega)) (ih _ _ tail (by omega))
    have one : capacity s z a (c::cs)=1 := by rw [capacity];exact ite_eq_right live
    rw [one]
    exact positive _ _ _ _

theorem cover_order {ds cs : List ℕ} (ord : Covers ds cs) (s z w : ℕ) :
    capacity s z w cs≤capacity s z w ds :=
  credit_order s z ord (min_le_min le_rfl (ord 0))

theorem clip (s z w : ℕ) (cs : List ℕ) :
    capacity s z w cs=capacity s z (min w (rank cs)) cs := by
  apply Nat.le_antisymm
  · exact credit_order _ _ (fun _ => le_rfl) (by omega)
  exact credit_order _ _ (fun _ => le_rfl) (by omega)

#print axioms rank_slots
#print axioms rank_time
#print axioms head_interval
#print axioms adjacent
#print axioms tail_order
#print axioms credit_order
#print axioms cover_order
#print axioms clip
end Reset
