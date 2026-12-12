import Tree
noncomputable section
namespace Tri

-- Only a pre-spend or a fair proposal followed by a post choice.
-- Post continuations are indexed by the proposed and finalized letters.
inductive Rule : ℕ → Type
  | done : Rule 0
  | set {n : ℕ} (aim : Letter) (P : Letter → Rule n) : Rule (n+1)
  | inspect {n : ℕ} (ask : Letter → Option Letter)
      (P : Letter → Letter → Rule n) : Rule (n+1)

def legal : {n : ℕ} → ℕ → ℕ → Rule n → Prop
  | 0,_,_,.done => True
  | _+1,r,s,.set _ P => 0<r ∧ ∀ i, legal (r-1) s (P i)
  | _+1,r,s,.inspect ask P => ∀ i,
      match ask i with
      | none => legal r s (P i i)
      | some j => 0<s ∧ legal r (s-1) (P i i) ∧ legal r (s-1) (P i j)

def draw (u : ℝ) (i : Letter) (q : Option Letter) (V : Letter → ℝ) :=
  match q with
  | none => V i
  | some j => trial u (V i) (V j)

def run (u : ℝ) : {n : ℕ} → Event n → Rule n → ℝ
  | 0,.leaf z,.done => if z then 1 else 0
  | _+1,.fork K,.set i P =>
    trial u (total fun j => run u (K j) (P j)) (3 * run u (K i) (P i))
  | _+1,.fork K,.inspect ask P =>
    total fun i => draw u i (ask i) (fun j => run u (K j) (P i j))

variable {n r s : ℕ} {u : ℝ}

theorem rule_upper (p : 0 ≤ u) (q : u ≤ 1) (A : Event n) (P : Rule n)
    (r s : ℕ) (e : legal r s P) : run u A P ≤ value u r s A := by
  induction A generalizing r s with
  | leaf z => cases P;exact le_rfl
  | fork K ih =>
    cases P with
    | set i C =>
      rw [legal] at e
      cases r with
      | zero => omega
      | succ r =>
        have l (j) := ih j (C j) r s (e.2 j)
        rw [run]
        refine le_trans ?_ (pre_le _ _ _ _)
        exact trial_mono p q (total_mono l)
          (mul_le_mul_of_nonneg_left ((l i).trans (le_top (fun x => value u r s (K x)) i)) (by norm_num))
    | inspect ask C =>
      rw [legal] at e
      rw [run]
      refine le_trans ?_ (see_le _ _ _ _)
      apply total_mono
      intro i
      specialize e i
      cases h : ask i with
      | none =>
        rw [h] at e
        simp only [draw,seen]
        split
        · exact le_max_of_le_left (ih _ _ _ _ e)
        exact ih _ _ _ _ e
      | some j =>
        rw [h] at e
        simp only at e
        rw [draw,seen,ite_eq_left e.1]
        exact le_max_of_le_right (trial_mono p q (ih _ _ _ _ e.2.1)
          ((ih _ _ _ _ e.2.2).trans (le_top (fun x => value u r (s-1) (K x)) j)))

def Hit (u : ℝ) (r s : ℕ) (A : Event n) := ∃ P, legal r s P ∧ run u A P=value u r s A

def OptionHit (u : ℝ) (r s : ℕ) (K : Letter → Event n) (i : Letter)
    (w : Option Letter × (Letter → Rule n)) :=
  (match w.1 with
  | none => legal r s (w.2 i)
  | some j => 0<s ∧ legal r (s-1) (w.2 i) ∧ legal r (s-1) (w.2 j)) ∧
  draw u i w.1 (fun j => run u (K j) (w.2 j)) =
    seen u s (fun j => value u r s (K j)) (fun j => value u r (s-1) (K j)) i

theorem reach_slot (u : ℝ) (r s : ℕ) (K : Letter → Event n)
    (k : ∀ i a b, Hit u a b (K i)) (i : Letter) : ∃ w, OptionHit u r s K i w := by
  let C (a b : ℕ) (j : Letter) := Classical.choose (k j a b)
  have good (a b : ℕ) (j : Letter) : legal a b (C a b j) ∧
      run u (K j) (C a b j)=value u a b (K j) := Classical.choose_spec (k j a b)
  let X (j : Letter) := value u r s (K j)
  let Y (j : Letter) := value u r (s-1) (K j)
  by_cases h : 0 < s
  · rcases le_total (X i) (trial u (Y i) (top Y)) with v|v
    · obtain ⟨j,g⟩ := top_mem Y
      refine ⟨(some j,C r (s-1)),⟨h,(good _ _ _).1,(good _ _ _).1⟩,?_⟩
      change trial u (run u (K i) (C r (s-1) i)) (run u (K j) (C r (s-1) j)) = seen u s X Y i
      rw [(good _ _ _).2,(good _ _ _).2,seen,ite_eq_left h,max_eq_right v,← g]
    exact ⟨(none,C r s),(good _ _ _).1,by
      change run u (K i) (C r s i)=seen u s X Y i
      rw [seen,ite_eq_left h,max_eq_left v]
      exact (good _ _ _).2⟩
  exact ⟨(none,C r s),(good _ _ _).1,by
    change run u (K i) (C r s i)=seen u s X Y i
    rw [seen,ite_eq_right h]
    exact (good _ _ _).2⟩

theorem reaches (A : Event n) (u : ℝ) (r s : ℕ) : Hit u r s A := by
  induction A generalizing r s with
  | leaf z => exact ⟨.done,trivial,rfl⟩
  | fork K ih =>
    let w (i : Letter) := Classical.choose (reach_slot u r s K ih i)
    have good (i : Letter) : OptionHit u r s K i (w i) :=
      Classical.choose_spec (reach_slot u r s K ih i)
    let D := Rule.inspect (fun i => (w i).1) (fun i => (w i).2)
    have d : legal r s D := by rw [legal];exact fun i => (good i).1
    have f : run u (.fork K) D =
        total (seen u s (fun i => value u r s (K i)) (fun i => value u r (s-1) (K i))) := by
      rw [run]
      exact total_eq fun i => (good i).2
    unfold Hit
    rw [value,act,← f]
    split
    · rename_i h
      let V (i : Letter) := value u (r-1) s (K i)
      rcases le_total (run u (.fork K) D) (direct u V) with t|t
      · obtain ⟨i,g⟩ := top_mem V
        let P (j : Letter) := Classical.choose (ih j (r-1) s)
        have a (j : Letter) : legal (r-1) s (P j) ∧ run u (K j) (P j)=V j :=
          Classical.choose_spec (ih j (r-1) s)
        refine ⟨.set i P,⟨h,fun j => (a j).1⟩,?_⟩
        rw [max_eq_right t,run,total_eq (v:=fun j => run u (K j) (P j)) (w:=V) (fun j => (a j).2),
          (a i).2,direct,g]
      exact ⟨D,d,(max_eq_left t).symm⟩
    exact ⟨D,d,rfl⟩

theorem rule_iff (p : 0 ≤ u) (q : u ≤ 1) (A : Event n) (r s : ℕ) (v : ℝ) :
    v ≤ prob u r s A ↔ ∃ P, legal r s P ∧ v ≤ run u A P / 3^n := by
  constructor
  · intro h
    obtain ⟨P,e,w⟩ := reaches A u r s
    exact ⟨P,e,by rw [w];exact h⟩
  rintro ⟨P,e,h⟩
  exact h.trans (div_le_div_of_nonneg_right (rule_upper p q _ _ _ _ e) (by positivity))

end Tri
end

#print axioms Tri.rule_upper
#print axioms Tri.reach_slot
#print axioms Tri.reaches
#print axioms Tri.rule_iff
