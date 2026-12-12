import CoinBlock

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {t m n : ℕ} {d : Bool}

/-- Inside a block, the mass-weighted old report is additive across children.
A leaf majorant for both alternatives bounds every stopping decision. -/
theorem stopping_block {x : Word} {e : Bool} {F : Word → ℝ}
    (u : ∀ y : Word, y.length < m → out D (x++y) = endpoint e)
    (v : ∀ y : Word, y.length = m → bill e (x++y) ≤ F (x++y) ∧
      ceilingCost D n (x++y) ≤ F (x++y)) :
    bill e x ≤ nodes m F x ∧ ceilingCost D (m+n) x ≤ nodes m F x := by
  induction m generalizing x with
  | zero => simpa [nodes] using v [] rfl
  | succ m ih =>
    have sub (b : Bool) : bill e (x++[b]) ≤ nodes m F (x++[b]) ∧
        ceilingCost D (m+n) (x++[b]) ≤ nodes m F (x++[b]) := by
      apply ih
      · intro y l
        simpa using u (b::y) (by simp [l])
      intro y l
      simpa using v (b::y) (by simp [l])
    have z : out D x = endpoint e := by simpa using u [] (by simp)
    have a := add_le_add (sub false).1 (sub true).1
    rw [bill_split] at a
    rw [nodes,Nat.succ_add,ceilingCost,pay_endpoint z]
    exact ⟨a,max_le a (add_le_add (sub false).2 (sub true).2)⟩

/-- Any possible increase at the end is paid for by wrong-coin mass of
the single word that triggers a change, whether or not a change occurs. -/
theorem one_trial_premium (a : Trial D t m d) (n : ℕ) (x : Word) (l : x.length = t) :
    premium D (m+n) x ≤ (1/4:ℝ)^m * bill d x + nodes m (premium D n) x := by
  obtain ⟨e,old⟩ := a.before x l
  let fee (z : Word) := if streak d (z.drop t) then (1/4:ℝ) else 0
  let harm (z : Word) := iid (!d) z * fee z
  let F (z : Word) := bill e z + harm z + premium D n z
  have tail (y : Word) : (x++y).drop t = y := by rw [← l,List.drop_left]
  have k : nodes m harm x = (1/4:ℝ)^m * bill d x := by
    have h : pbit (!d) d = 1/4 := by cases d <;> norm_num [pbit]
    unfold harm
    rw [streak_nodes (p := !d) (d := d) (A := 1/4) (B := 0)
      (fun y _ => by unfold fee;rw [tail]),h,bill]
    ring
  have v (y : Word) (r : y.length = m) :
      bill e (x++y) ≤ F (x++y) ∧ ceilingCost D n (x++y) ≤ F (x++y) := by
    have o := a.done x y l r
    have s := premium_nn D n (x++y)
    unfold F harm fee
    rw [tail]
    by_cases j : streak d y = true
    · rw [ite_eq_left j,← bill]
      rw [ite_eq_left j] at o
      constructor
      · linarith only [s,bill_nn d (x++y)]
      rw [premium,pay_endpoint o]
      linarith only [bill_nn e (x++y)]
    rw [ite_eq_right j,mul_zero]
    rw [ite_eq_right j,old] at o
    constructor
    · linarith only [s]
    rw [premium,pay_endpoint o]
    linarith
  have h := (stopping_block (D := D) (e := e) (F := F)
      (fun y p => (a.hold x y l p).trans old) v).2
  unfold F at h
  rw [node_sum,node_sum,k,bill_total] at h
  rw [premium,pay_endpoint old]
  linarith only [h]

theorem trial_premium (a : Trial D t m d) (n : ℕ) :
    extra D t (m+n) ≤ (1/4:ℝ)^m / 4 + extra D (t+m) n := by
  have h := node_order (x := []) (n := t) (F := premium D (m+n))
    (G := fun x => (1/4:ℝ)^m * bill d x + nodes m (premium D n) x)
      (fun x l => one_trial_premium a n x (by simpa using l))
  rw [node_sum,node_scale,bill_unit,← node_cat] at h
  unfold extra
  linarith only [h]

end Needle

#print axioms Needle.stopping_block
#print axioms Needle.one_trial_premium
#print axioms Needle.trial_premium
