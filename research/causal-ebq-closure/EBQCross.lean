import EBQSeal
namespace EBQ

theorem marked_pop {m : List Bool} {n : Nat} (h : marked m n = true) : 1 ≤ pop m := by
  induction m generalizing n with
  | nil => cases n <;> simp [marked] at h
  | cons a m ih =>
    cases n with
    | zero => rw [marked] at h; rw [pop,h]; simp
    | succ n => rw [marked] at h; rw [pop]; have := ih h; omega

theorem sole_mark {m : List Bool} (hp : pop m ≤ 1) {n k : Nat}
    (hn : marked m n = true) (hk : marked m k = true) : n = k := by
  induction m generalizing n k with
  | nil => cases n <;> simp [marked] at hn
  | cons b m ih =>
    rw [pop] at hp
    cases n <;> cases k
    · rfl
    · simp only [marked] at hn hk; rw [hn,ite_eq_left rfl] at hp
      have := marked_pop hk; omega
    · simp only [marked] at hn hk; rw [hk,ite_eq_left rfl] at hp
      have := marked_pop hn; omega
    · simp only [marked] at hn hk; exact congrArg Nat.succ (ih (by omega) hn hk)

theorem clean_neighbor {ls : List Line} (audit : admitted true 2 0 ls) {n k : Nat}
    (hn : active (atLine ls n) = true) (hne : n ≠ k) : atLine ls k = hon := by
  apply Decidable.byContradiction
  intro h
  have hk : marked (flags ls) k = true := by rw [at_mark]; exact decide_eq_true h
  rw [← at_mark] at hn
  exact hne (sole_mark (no_refusal_two audit) hn hk)

/-- Cost across a pair of neighboring axis lines: one comparison per site. -/
def gap (l r : Line) : Nat := miss l.a r.a + miss l.b r.b + miss l.c r.c
def spoils (l : Line) : Nat := gap l hon
def incident (ls : List Line) (n : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => gap (atLine ls n) (atLine ls k) + incident ls n ks

theorem incident_eq {ls : List Line} (audit : admitted true 2 0 ls) {n : Nat}
    (hn : active (atLine ls n) = true) (ks : List Nat) (hout : n ∉ ks) :
    incident ls n ks = ks.length * spoils (atLine ls n) := by
  induction ks with
  | nil => simp [incident]
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at hout
    rw [incident, clean_neighbor audit hn hout.1, ih hout.2, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    rfl

theorem at_most_three (l : Line) : spoils l ≤ 3 := by
  unfold spoils gap miss; split <;> split <;> split <;> omega

theorem cross_bound {ls : List Line} (audit : admitted true 2 0 ls) {n : Nat}
    (hn : active (atLine ls n) = true) (ks : List Nat) (hout : n ∉ ks)
    {p C : Nat} (hp : 2 ≤ p) (hsize : ks.length = 2*(p-1))
    (hc : incident ls n ks ≤ C) :
    spoils (atLine ls n) ≤ min 3 (C / (2*(p-1))) := by
  rw [incident_eq audit hn ks hout,hsize,Nat.mul_comm] at hc
  exact Nat.le_min.mpr ⟨at_most_three _, (Nat.le_div_iff_mul_le (by omega)).mpr hc⟩

def exemplar : Nat → Line
  | 1 => ⟨.z,.t,.t⟩
  | 2 => ⟨.z,.t,.o⟩
  | 3 => wrong
  | _ => hon

theorem exact_cross_local {k : Nat} (h : k ≤ 3) :
    charge true (exemplar k) ≤ 2 ∧ rejects (exemplar k) = 0 ∧
    spoils (exemplar k) = k ∧ (k < 3 → out (exemplar k) .z = .z) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem scalar_funding (p C : Nat) :
    2*(p-1) * min 3 (C/(2*(p-1))) ≤ C := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (Nat.mul_div_le _ _)

end EBQ

#print axioms EBQ.marked_pop
#print axioms EBQ.sole_mark
#print axioms EBQ.clean_neighbor
#print axioms EBQ.incident_eq
#print axioms EBQ.at_most_three
#print axioms EBQ.cross_bound
#print axioms EBQ.exact_cross_local
#print axioms EBQ.scalar_funding
