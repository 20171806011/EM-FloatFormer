import Envelope

namespace Dimension
noncomputable section
set_option maxRecDepth 4096
variable {S A O : Type} [Fintype S] [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T i j n k : ℕ} {e : ℝ}
  {u v : Tape S A} {d : Row S A}

attribute [local irreducible] E mass

theorem advanceL (B : Budget (Fintype.card S) e) (h : frequent μ d) (len : u.length=n)
    (old : peak (Fintype.card S) < mass μ n (sameL s n u))
    (strong : peak (Fintype.card S) < mass μ (n+1) (sameL s (n+1) v)) :
    peak (Fintype.card S) < mass μ (n+1) (sameL s (n+1) (u++[d])) := by
  have eq (y : Word A) (l : y.length=n+1) : run s (u++[d]) y = run s v y := by
    obtain ⟨x,b,lx,lb,rfl⟩ := factor y u [d] (by simp [l,len])
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp lb
    let z := run s u x
    by_contra bad
    have ub : mass μ (n+1) (sameL s (n+1) v) ≤
        1 - mass μ n (sameL s n u) * mass μ 1 (fun w => run z w [a] = d z a) := by
      apply avoid
      intro p q lp _ pre row same
      apply bad
      rw [same _ l,split _ _ _ lx,split s p x (by simpa [lp,len] using lx),
        ←pre x (by simpa [len] using lx)]
      exact row.symm
    exact (B.matchMode old (h z a)).not_ge (strong.le.trans ub)
  exact lt_of_lt_of_le strong (subset fun _ _ g x l => (eq x l).trans (g x l))

theorem advanceR (B : Budget (Fintype.card S) e) (h : frequent μ d)
    (old : peak (Fintype.card S) < mass μ n (sameR o n u))
    (strong : peak (Fintype.card S) < mass μ (n+1) (sameR o (n+1) v)) :
    peak (Fintype.card S) < mass μ (n+1) (sameR o (n+1) ([d]++u)) := by
  have eq (z : S) (x : Word A) (l : x.length=n+1) : o (run z ([d]++u) x) = o (run z v x) := by
    cases x with
    | nil => simp at l
    | cons a y =>
      have ly : y.length=n := by simpa using l
      by_contra bad
      have ub : mass μ (n+1) (sameR o (n+1) v) ≤
          1 - mass μ 1 (fun p => run z p [a] = d z a) * mass μ n (sameR o n u) := by
        rw [Nat.add_comm n 1]
        apply avoid
        intro p q lp _ row post same
        apply bad
        rw [same _ _ (l.trans (Nat.add_comm n 1))]
        change o (run (d z a) u y) = o (run z (p++q) ([a]++y))
        rw [post _ y ly,split _ _ _ (by simp [lp]),row]
      rw [mul_comm] at ub
      exact (B.matchMode old (h z a)).not_ge (strong.le.trans ub)
  exact lt_of_lt_of_le strong (subset fun _ _ g z x l => (eq z x l).trans (g z x l))

theorem motionL (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (l : u.length=i) (z : i+k≤T)
    (init : peak (Fintype.card S) < mass μ i (sameL s i u))
    (support : ∀ t, t≤k → bulk (Fintype.card S) e ≤ Y μ o (T-(i+t))) :
    peak (Fintype.card S) < mass μ (i+k) (sameL s (i+k) (u++List.replicate k d)) := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    obtain ⟨v,_,m⟩ := fixL B (n:=i+(k+1)) (s:=s) (F:=F)
      (by rwa [Nat.add_sub_of_le z]) (support _ le_rfl)
    rw [List.replicate_succ',←List.append_assoc]
    exact advanceL B h (by simp [l]) (ih (by omega) fun _ t => support _ (by omega)) m

theorem motionR (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (z : i+k≤T)
    (init : peak (Fintype.card S) < mass μ i (sameR o i u))
    (support : ∀ t, t≤k → bulk (Fintype.card S) e ≤ X μ s (T-(i+t))) :
    peak (Fintype.card S) < mass μ (i+k) (sameR o (i+k) (List.replicate k d++u)) := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    obtain ⟨v,_,m⟩ := fixR B (m:=i+(k+1)) (o:=o) (F:=F)
      (by rwa [Nat.sub_add_cancel z]) (support _ le_rfl)
    rw [List.replicate_succ,List.cons_append]
    exact advanceR B h (ih (by omega) fun _ t => support _ (by omega)) m

#print axioms advanceL
#print axioms advanceR
#print axioms motionL
#print axioms motionR
end
end Dimension
