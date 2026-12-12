import Law
noncomputable section
namespace Reference

variable {M P : Type} {C : Machine M P} {z : XY} {w v ε t x y : ℝ}

theorem score_transfer (w v : ℝ) (e : Inside z) (r : Bool) :
    |readAt w z r-readAt v z r| ≤ |w-v| := by
  obtain ⟨i,j,k,l⟩ := e
  have q : |z.1-z.2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h : |(w-v)*(z.1-z.2)| ≤ |w-v| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) q
  cases r
  · convert h using 2
    simp only [readAt,linear,coord,orient,Bool.false_eq_true,ite_false]; ring
  rw [← abs_neg]
  convert h using 2
  simp only [readAt,linear,coord,orient,Bool.false_eq_true,ite_false,ite_true]; ring

def missed (q x : ℝ) (d : Bool) := if d=decide (q ≤ x) then 0 else |x-q|

theorem hinge (q x : ℝ) (d : Bool) :
    missed q x d = max 0 (if d then q-x else x-q) := by
  by_cases h : q ≤ x
  · cases d <;> simp [missed,h,abs_of_nonneg (sub_nonneg.mpr h)]
  have g := (lt_of_not_ge h).le
  cases d <;> simp [missed,h,max_eq_right (sub_nonneg.mpr g),
    max_eq_left (sub_nonpos.mpr g),abs_of_nonpos (sub_nonpos.mpr g)]

theorem missed_transfer {q : ℝ} (h : |x-y| ≤ t) (d : Bool) :
    missed q x d ≤ missed q y d+t := by
  rw [hinge,hinge]
  obtain ⟨a,b⟩ := abs_le.mp h
  apply max_le
  · exact add_nonneg (le_max_left _ _) ((abs_nonneg _).trans h)
  apply le_trans _ (add_le_add_left (le_max_right _ _) t)
  cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem regret_transfer (w v : ℝ) (a : Inside z) (T : Table) :
    regret w z T ≤ regret v z T + |w-v|/2 := by
  have t (r j : Bool) : atomGap w z T r j ≤ atomGap v z T r j + |w-v| :=
    missed_transfer (q:=threshold j) (score_transfer w v a r) (T r j)
  have x := cost_id w z T
  have y := cost_id v z T
  rw [sum4] at x y
  linarith only [x,y,t false false,t false true,t true false,t true true]

/-- Reuse the very same causal machine (including the rewrite), but
    test it under the true w law and against the w optimum. -/
theorem transfer (w : ℝ) (ok : Works C v ε) : Works C w (ε+|w-v|/2) :=
  fun a => (regret_transfer w v (reachable a) _).trans
    (add_le_add_left (ok a) _)

theorem transport {n : ℕ} (ok : Fits v ε n) (h : ε+|w-v|/2 ≤ t) : Fits w t n := by
  obtain ⟨S,i,A,p,q⟩ := ok
  exact ⟨S,i,A,p,fun x => (transfer w q x).trans h⟩

theorem surrogate {d : ℕ} (h : Cal v) (p : Denom v d) (e : |w-v| ≤ 2*ε) :
    Fits w ε ((12*d)^2+1) := by
  obtain ⟨i,z⟩ := bounded (exact_upper h p)
  exact transport ⟨_,i,_,z,works_exact v⟩ (by linarith)

end Reference

#print axioms Reference.score_transfer
#print axioms Reference.hinge
#print axioms Reference.missed_transfer
#print axioms Reference.regret_transfer
#print axioms Reference.transfer
#print axioms Reference.transport
#print axioms Reference.surrogate
