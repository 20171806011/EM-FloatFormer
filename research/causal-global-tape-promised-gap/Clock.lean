import Promise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

namespace SharedTape
variable {S : Type} {n m t : ℕ}

theorem loop (d : Table S) (s : S) (x : List Bool) (h : x.length=t) :
    run s (List.replicate t d) x = x.foldl d s := by
  subst t
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => rw [List.length_cons,List.replicate_succ,run,List.foldl_cons,ih]

theorem iterate (d : Table S) (s : S) (k : ℕ) :
    (zeros k).foldl d s = (fun y => d y false)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [zeros,List.replicate_succ,List.foldl_cons,Function.iterate_succ_apply]
    exact ih _

theorem single (d : Table S) (s : S) (p k : ℕ) :
    ((zeros p ++ [true]) ++ zeros k).foldl d s =
      (fun y => d y false)^[k] (d ((fun y => d y false)^[p] s) true) := by
  rw [List.foldl_append,List.foldl_append,iterate,iterate]
  rfl

theorem period [Fintype S] (f : S → S) (s : S) (w : Fintype.card S ≤ n+1) :
    ∃ a, 1≤a ∧ a≤n+1 ∧ ∀ k, n≤k → f^[a] (f^[k] s) = f^[k] s := by
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+2) => f^[i.val] s) (by rw [Fintype.card_fin]; omega)
  have h : ∃ i j : ℕ, i<j ∧ j≤n+1 ∧ f^[i] s = f^[j] s := by
    rcases lt_or_gt_of_ne ne with uv | vu
    · exact ⟨u.val,v.val,uv,by omega,eq⟩
    · exact ⟨v.val,u.val,vu,by omega,eq.symm⟩
  obtain ⟨i,j,lt,le,ij⟩ := h
  refine ⟨j-i,by omega,by omega,fun k hk => ?_⟩
  rw [← Function.iterate_add_apply,show j-i+k=k-i+j by omega,Function.iterate_add_apply,
      ←ij,← Function.iterate_add_apply,show k-i+i=k by omega]

theorem extend (f : S → S) (s : S) (a b k : ℕ)
    (fixed : f^[a] (f^[k] s) = f^[k] s) :
    f^[a*b+k] s = f^[k] s := by
  rw [Function.iterate_add_apply,Function.iterate_mul]
  exact Function.iterate_fixed fixed b

theorem multiple {a b : ℕ} (ha : 1≤a) (hb : 1≤b) (nm : n<m) :
    ∃ u v, a*u=b*v ∧ m≤n+a*u ∧ n+a*u<m+a*b := by
  have ab : 0<a*b := Nat.mul_pos ha hb
  let c := (m-n-1)/(a*b)+1
  have low : m-n-1 < a*b*c := Nat.lt_mul_div_succ _ ab
  have high : a*b*c ≤ m-n-1 + a*b := by
    unfold c
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  exact ⟨b*c,a*c,by rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm a b],
    by rw [← Nat.mul_assoc]; omega,by rw [← Nat.mul_assoc]; omega⟩

theorem autonomous_lower [Fintype S] (nm : n<m) (size : m+(n+1)^2+n+1≤t)
    (s : S) (o : S → Bool) (d : Table S)
    (good : wins n m s o (List.replicate t d)) :
    n+2 ≤ Fintype.card S := by
  by_contra! small
  have w : Fintype.card S≤n+1 := by omega
  let f : S → S := fun z => d z false
  let i := t-n-1
  let z := d (f^[i] s) true
  obtain ⟨a,ha,ua,sa⟩ := period f s w
  obtain ⟨b,hb,ub,sb⟩ := period f z w
  obtain ⟨u,v,ab,lo,hi⟩ := multiple ha hb nm
  have pq : a*b ≤ (n+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul ua ub
  have live : n ≤ i-a*u := by unfold i; omega
  have age : a*u ≤ i := by unfold i; omega
  have pre : f^[i] s = f^[i-a*u] s := by
    have e := extend f s a u _ (sa _ live)
    rwa [Nat.add_sub_of_le age] at e
  have post : f^[n+a*u] z = f^[n] z := by
    rw [ab,Nat.add_comm]
    exact extend f z b v n (sb _ le_rfl)
  have evaluate (p k : ℕ) (v : Bool) (len : p+1+k=t)
      (ok : (k≤n ∧ v=false) ∨ (m≤k ∧ v=true)) :
      o (f^[k] (d (f^[p] s) true))=v := by
    have e : ((zeros p ++ [true]) ++ zeros k).length=t := by simp [zeros]; omega
    have g := good ((zeros p ++ [true]) ++ zeros k) v (by rw [e,List.length_replicate])
      (.inr ⟨_,_,base_zero _,rfl,ok⟩)
    rw [loop d s _ e,single] at g
    exact g
  have left := evaluate i n false (by unfold i; omega) (.inl ⟨le_rfl,rfl⟩)
  have right := evaluate (i-a*u) (n+a*u) true (by unfold i at *; omega) (.inr ⟨lo,rfl⟩)
  rw [←pre] at right
  change o (f^[n+a*u] z)=true at right
  rw [post] at right
  change o (f^[n] z)=false at left
  rw [left] at right
  contradiction

def high (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
def count (n : ℕ) : Table (Fin (n+2)) :=
  fun z x => if x then (if z=high n then 0 else high n)
    else ⟨min (z.val+1) (n+1),by omega⟩

theorem base_count {u : List Bool} (flat : Base u) :
    u.foldl (count n) (high n) = high n := by
  have zero : count n (high n) false = high n := by
    apply Fin.ext
    simp [count,high]
  have step : count n (count n (high n) true) true = high n := by
    have d : (0 : Fin (n+2)) ≠ high n := by
      intro e
      have h := congrArg Fin.val e
      simp [high] at h
    simp [count,d]
  induction flat with
  | nil => rfl
  | zero _ h => rw [List.foldl_cons,zero,h]
  | pair _ h => rw [List.foldl_cons,List.foldl_cons,step,h]

theorem tick (k : ℕ) :
    ((zeros k).foldl (count n) 0).val = min k (n+1) := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [zeros,List.replicate_succ',List.foldl_append]
    change min (((zeros k).foldl (count n) 0).val+1) (n+1) = min (k+1) (n+1)
    rw [ih]
    omega

theorem autonomous_upper (nm : n<m) (t : ℕ) :
    wins n m (high n) (fun z => decide (z=high n)) (List.replicate t (count n)) := by
  intro x v len ok
  rw [List.length_replicate] at len
  rw [loop _ _ _ len]
  rcases ok with ⟨b,rfl⟩|⟨u,k,h,rfl,cond⟩
  · rw [base_count b]; simp
  · rw [List.foldl_append,List.foldl_append,base_count h,List.foldl_cons,List.foldl_nil]
    have first : count n (high n) true = 0 := by simp [count]
    rw [first]
    rcases cond with ⟨le,rfl⟩|⟨ge,rfl⟩
    · apply decide_eq_false
      intro eq
      have e := congrArg Fin.val eq
      rw [tick] at e
      change min k (n+1) = n+1 at e
      omega
    · apply decide_eq_true
      apply Fin.ext
      rw [tick]
      change min k (n+1) = n+1
      omega

#print axioms loop
#print axioms iterate
#print axioms single
#print axioms period
#print axioms extend
#print axioms multiple
#print axioms autonomous_lower
#print axioms base_count
#print axioms tick
#print axioms autonomous_upper
end SharedTape
