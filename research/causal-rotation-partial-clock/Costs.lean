import Decision
import RecordWidths

/-! Original reachable-name charges, literal optional reads, terminal-only
labels, and precise bit rounding. There is one rounding per physical union. -/
noncomputable section
namespace PhaseCost.Rotation

variable {T p q W : ℕ}

def bits (w : ℕ) := Nat.clog 2 w

theorem bits_spec {x b : ℕ} : bits x ≤ b ↔ x ≤ 2^b :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

theorem optional_cost (hT : 0 < T) :
    UnionCap (optional_experiment T) T p W ↔ width T p ≤ W := by
  rw [skip_iff]
  obtain ⟨existsM,least⟩ := physical_optimum hT p
  refine ⟨least W,fun h => ?_⟩
  obtain ⟨M,m,V,card,reach,ok⟩ := existsM
  exact ⟨M,m,V,card.trans h,reach,ok⟩

theorem public_cost (hT : 0 < T) :
    PeakCap (optional_experiment T) T W ↔ width T 0 ≤ W := by
  rw [peak_iff zero,← union_iff zero,optional_cost hT]

theorem terminal_cost (hT : 0 < T) :
    Late (optional_experiment T) T p W ↔ width T 1 ≤ W := by
  rw [terminal_only,← union_iff zero,optional_cost hT]

theorem width_pos (hT : 0 < T) (p : ℕ) : 0 < width T p := by
  obtain ⟨M,inst,card,m,_⟩ := (is_optimal hT p).1
  let _ : Fintype M := inst
  exact (Fintype.card_pos_iff.mpr ⟨m.start⟩).trans_le card

theorem bit_round {x : ℕ} (hx : 0 < x) : 2^bits x < 2*x := by
  by_cases h : 1 < x
  · have pos : 0 < bits x := Nat.clog_pos (by decide) h
    have low : 2^(bits x).pred < x := Nat.pow_pred_clog_lt_self 2 h
    calc
      _ = 2^((bits x).pred+1) := congrArg (fun k : ℕ => (2:ℕ)^k) (Nat.succ_pred_eq_of_pos pos).symm
      _ = 2 * 2^(bits x).pred := by rw [pow_succ']
      _ < _ := Nat.mul_lt_mul_of_pos_left low (by decide)
  · rw [show x = 1 by omega]; decide

theorem bits_upper {x y z : ℕ} (h : z ≤ x*y) : bits z ≤ bits x + bits y := by
  rw [bits_spec,pow_add]
  exact h.trans (Nat.mul_le_mul (bits_spec.mp le_rfl) (bits_spec.mp le_rfl))

theorem bits_lower {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y < 2^99*z) :
    bits x + bits y ≤ bits z + 100 := by
  have top : 2^(bits x + bits y) < 2^(bits z + 101) := by
    calc
      _ = 2^bits x * 2^bits y := by rw [pow_add]
      _ < (2*x)*(2*y) := Nat.mul_lt_mul_of_lt_of_lt (bit_round hx) (bit_round hy)
      _ = 4*(x*y) := by ring
      _ < 4*(2^99*z) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ ≤ 4*(2^99*2^bits z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bits_spec.mp le_rfl))
      _ = _ := by rw [pow_add]; ring
  have res := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp top
  omega

theorem dual_bound (hq : 0 < q) (rec : StrictRecord q) (hp : 0 < p) :
    min p (2*q) * width (2*q) p < 2^99*width (2*q) 1 ∧
    width (2*q) 1 ≤ min p (2*q) * width (2*q) p := by
  have ht : 0 < 2*q := by omega
  have auto := is_optimal ht 1
  have phase := is_optimal ht p
  have pub := is_optimal ht 0
  have low := charged_lower ((strict_iff q).mp rec) (finite_union auto.1)
  have upper := (on_records hq rec hp).2.2.2
  refine ⟨?_,counted_product ht hp auto phase.1⟩
  have exactPub := (pub.2 _ (public_register ht)).trans (period_bound (by omega))
  calc
    _ ≤ min p (2*q) * (slots (2*q) p * width (2*q) 0) := Nat.mul_le_mul_left _ upper
    _ = (min p (2*q)*slots (2*q) p) * width (2*q) 0 := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2*(2*q)*(4*(2*q)^4) := Nat.mul_le_mul (effective_slots ht hp) exactPub
    _ = 8*(2*q)^5 := by ring
    _ < 8*(2^96*width (2*q) 1) := Nat.mul_lt_mul_of_pos_left low (by decide)
    _ = _ := by ring

theorem installed_bits (hq : 0 < q) (rec : StrictRecord q) (hp : 0 < p) :
    bits (slots (2*q) p) + bits (width (2*q) 0) ≤ bits (width (2*q) p) + 100 ∧
    bits (width (2*q) p) ≤ bits (slots (2*q) p) + bits (width (2*q) 0) ∧
    bits (min p (2*q)) + bits (width (2*q) p) ≤ bits (width (2*q) 1) + 100 ∧
    bits (width (2*q) 1) ≤ bits (min p (2*q)) + bits (width (2*q) p) := by
  have ht : 0 < 2*q := by omega
  obtain ⟨a,b⟩ := (on_records hq rec hp).2.2
  obtain ⟨c,d⟩ := dual_bound hq rec hp
  exact ⟨bits_lower (Nat.succ_pos _) (width_pos ht 0) a,bits_upper b,
    bits_lower (lt_min hp ht) (width_pos ht p) c,bits_upper d⟩

#print axioms bits_spec
#print axioms optional_cost
#print axioms public_cost
#print axioms terminal_cost
#print axioms width_pos
#print axioms bit_round
#print axioms bits_upper
#print axioms bits_lower
#print axioms dual_bound
#print axioms installed_bits

end PhaseCost.Rotation
