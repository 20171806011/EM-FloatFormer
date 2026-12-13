import CoinStop

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {t m n : ℕ} {d : Bool}

def endpoint (h : Bool) : ℝ := if h then 3/4 else 1/4

def bill (h : Bool) (x : Word) := iid (!h) x * (1/4)
def streak (d : Bool) (y : Word) := y.all (fun b => b == d)

def AtEnds (D : Device S) (t : ℕ) :=
  ∀ x : Word, x.length = t → ∃ h : Bool, out D x = endpoint h

/-- Until the last write the old endpoint is retained. At the last write
the only possible change requires the entire block to have polarity d. -/
structure Trial (D : Device S) (t m : ℕ) (d : Bool) : Prop where
  before : AtEnds D t
  hold : ∀ x y : Word, x.length = t → y.length < m → out D (x++y) = out D x
  done : ∀ x y : Word, x.length = t → y.length = m →
      out D (x++y) = if streak d y then endpoint d else out D x

theorem pay_endpoint {x : Word} {d : Bool} (u : out D x = endpoint d) :
    loss D mix truth x = bill d x := by
  cases d
  · rw [endpoint_quarter _ _ u]
    simp only [bill,Bool.not_false]
    ring
  rw [endpoint_high _ _ u]
  simp only [bill,Bool.not_true]
  ring

theorem bill_split (h : Bool) (x : Word) :
    bill h (x ++ [false]) + bill h (x ++ [true]) = bill h x := by
  rw [bill,bill,bill,← add_mul,(iid_balance _).2.2]

theorem bill_nn (h : Bool) (x : Word) : 0 ≤ bill h x := by
  exact mul_nonneg (iid_pos _ _).le (by norm_num)

theorem bill_total (h : Bool) (x : Word) (m : ℕ) : nodes m (bill h) x = bill h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [nodes,ih,ih,bill_split]

theorem bill_unit (h : Bool) (m : ℕ) : nodes m (bill h) [] = 1/4 := by
  rw [bill_total,bill,iid,one_mul]

theorem streak_avg (p d : Bool) (m : ℕ) (a b : ℝ) :
    avg p m (fun y => if streak d y then a else b) =
      b + (pbit p d)^m * (a-b) := by
  induction m with
  | zero => simp [avg,streak]
  | succ m ih =>
    rw [avg,pow_succ]
    have ok (y : Word) : streak d (d::y) = streak d y := by simp [streak]
    have no (y : Word) : streak d ((!d)::y) = false := by cases d <;> simp [streak]
    cases d <;> simp only [Bool.not_true,Bool.not_false] at no <;>
      simp only [ok,no,Bool.false_eq_true,ite_false,avg_const,ih] <;>
      cases p <;> norm_num [pbit] <;> ring

theorem streak_nodes {p d : Bool} {x : Word} {A B : ℝ} {F : Word → ℝ}
    (h : ∀ y : Word, y.length = m → F (x++y) = if streak d y then A else B) :
    nodes m (fun z => iid p z * F z) x =
      iid p x * (B + (pbit p d)^m * (A-B)) := by
  rw [avg_nodes,avg_congr p h,streak_avg]

theorem trial_ends (a : Trial D t m d) : AtEnds D (t+m) := by
  intro z l
  have u : (z.take t).length = t := by simp [l]
  have v : (z.drop t).length = m := by simp [l]
  obtain ⟨h,e⟩ := a.before _ u
  have k := a.done _ _ u v
  rw [List.take_append_drop,e] at k
  split at k
  · exact ⟨d,k⟩
  exact ⟨h,k⟩

end Needle

#print axioms Needle.pay_endpoint
#print axioms Needle.bill_split
#print axioms Needle.bill_nn
#print axioms Needle.bill_total
#print axioms Needle.bill_unit
#print axioms Needle.streak_avg
#print axioms Needle.streak_nodes
#print axioms Needle.trial_ends
