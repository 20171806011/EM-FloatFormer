import Saturated

namespace Dimension
noncomputable section
variable {S A O : Type} [Fintype S] {s : S} {o : Decoder S O}
  {F : Target A O} {T j h : ℕ} {d : Row S A}

theorem first (P : ℕ → Prop) (ex : ∃ n, P n) (next : ∀ n, P n → P (n+1))
    (down : ∀ n, h≤n → P (n+1) → P n) :
    ∃ a, a≤h ∧ ∀ i, P i ↔ a≤i := by
  classical
  let a := Nat.find ex
  have yes : P a := Nat.find_spec ex
  refine ⟨a,?_,fun i => ⟨fun q => Nat.find_min' ex q,fun q => ?_⟩⟩
  · by_contra! g
    have y : P (a-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1≤a)]
    have u : a≤a-1 := Nat.find_min' ex (down (a-1) (by omega) y)
    omega
  · induction i,q using Nat.le_induction with
    | base => exact yes
    | succ i _ ih => exact next i ih

theorem static_cut {i : ℕ} (solved : allWords s o F (List.replicate T d)) (le : i≤T) :
    wide S F i (T-i) ↔ reach s (List.replicate i d) ∧ separate o (List.replicate (T-i) d) := by
  have g : allWords s o F (List.replicate i d++List.replicate (T-i) d) := by
    rwa [←List.replicate_add,Nat.add_sub_of_le le]
  simpa using junction g

/-- The entire saturated profile, including the shorter dimension-dependent
    delays on the two ends, for any stationary deterministic implementation. -/
theorem shape (sz : 2≤Fintype.card S) (solved : allWords s o F (List.replicate T d))
    (l : 0<j) (r : j<T) (full : wide S F j (T-j)) :
    ∃ a b, a≤leftLen (Fintype.card S) ∧ b≤rightLen (Fintype.card S) ∧
      a+b≤T ∧ ∀ i, i≤T → (wide S F i (T-i) ↔ a≤i ∧ i+b≤T) := by
  obtain ⟨x,y⟩ := (static_cut solved r.le).mp full
  have c : covers [d] := by
    rw [show j=j-1+1 by omega,List.replicate_succ'] at x
    exact end_cover x
  have p : injects [d] := by
    rw [show T-j=1+(T-j-1) by omega,List.replicate_add] at y
    exact start_inj y
  have upL (n : ℕ) (z : reach s (List.replicate n d)) : reach s (List.replicate (n+1) d) := by
    rw [List.replicate_succ']; exact keep_reach z c
  have upR (n : ℕ) (z : separate o (List.replicate n d)) : separate o (List.replicate (n+1) d) := by
    rw [List.replicate_succ]; exact keep_sep p z
  have downL (n : ℕ) (lg : leftLen (Fintype.card S)≤n)
      (z : reach s (List.replicate (n+1) d)) : reach s (List.replicate n d) :=
    rollbackL (u:=[]) (s:=s) (d:=d) sz lg z
  have downR (n : ℕ) (lg : rightLen (Fintype.card S)≤n)
      (z : separate o (List.replicate (n+1) d)) : separate o (List.replicate n d) := by
    simpa using rollbackR (v:=[]) (o:=o) (d:=d) sz lg (by simpa using z)
  obtain ⟨a,ha,ex⟩ := first _ ⟨j,x⟩ upL downL
  obtain ⟨b,hb,ey⟩ := first _ ⟨T-j,y⟩ upR downR
  have al := (ex j).mp x
  have br := (ey (T-j)).mp y
  refine ⟨a,b,ha,hb,by omega,fun i le => ?_⟩
  rw [static_cut solved le,ex,ey]
  omega

theorem saturated_interval [Fintype (Row S A)] {μ : Law (Row S A)} {e : ℝ}
    (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (l : 0<j) (r : j<T) (full : wide S F j (T-j)) :
    ∃ a b, a≤leftLen (Fintype.card S) ∧ b≤rightLen (Fintype.card S) ∧
      a+b≤T ∧ ∀ i, i≤T → (wide S F i (T-i) ↔ a≤i ∧ i+b≤T) := by
  obtain ⟨d,_,correct⟩ := derandomize B win l r full
  exact shape B.size correct l r full

#print axioms first
#print axioms static_cut
#print axioms shape
#print axioms saturated_interval
end
end Dimension
