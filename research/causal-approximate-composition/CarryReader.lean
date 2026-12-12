import CarryHidden

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n] {d : ℝ}

def hiddenRef (n : ℕ) [NeZero n] := mirror (show 0 < 2*atomSize n from
  mul_pos (by norm_num) (atomSize_pos n))

def perMode (p : Law (Fin n)) (d : ℝ) :=
  ∀ e, ContextBound (fun _ : Unit => commonPairs p e) (hiddenRef n) d

def together (p : Law (Fin n)) (d : ℝ) :=
  ContextBound (commonPairs p) (hiddenRef n) d

theorem hidden_costs (g : 4 ≤ n) (m : 0 ≤ d) (p : Law (Fin n)) :
    let x := atomSize n
    perMode p d ↔ ∀ e, deficit (commonPairs p e) (2*x) ≤ d ∧
      deficit (flipPair (commonPairs p e)) (2*x) ≤ d ∧
      deficit (commonPairs p e) (2*x) + deficit (flipPair (commonPairs p e)) (2*x)
        ≤ (1+2*x)*d := by
  intro x
  exact forall_congr' fun e => mirror_margin _ _ (by linarith [atom_small g]) (common_shared p e) m

theorem joint_costs (g : 4 ≤ n) (m : 0 ≤ d) (p : Law (Fin n)) :
    let x := atomSize n
    together p d ↔ ∃ w : ℝ, 0 ≤ w ∧ w ≤ d ∧ ∀ e,
      deficit (commonPairs p e) (2*x) ≤ d-w+w*(2*x) ∧
      deficit (flipPair (commonPairs p e)) (2*x) ≤ 2*x*(d-w)+w := by
  intro x
  rw [together,hiddenRef,all_margins m (common_shared p) (mirror_shared _)]
  have t (w : ℝ) (k : w ≤ d) (e) :
      AtKnots (commonPairs p e) (hiddenRef n) (d-w) w ↔
      deficit (commonPairs p e) (2*x) ≤ d-w+w*(2*x) ∧
      deficit (flipPair (commonPairs p e)) (2*x) ≤ 2*x*(d-w)+w := by
    rw [hiddenRef,mirror_tests _ _ (by linarith [atom_small g]) (sub_nonneg.mpr k),deficit_price]
    rfl
  constructor
  · rintro ⟨w,a,b,v⟩
    exact ⟨w,a,b,fun j => (t w b j).mp (v j)⟩
  rintro ⟨w,a,b,v⟩
  exact ⟨w,a,b,fun j => (t w b j).mpr (v j)⟩

theorem perMode_optimal (g : 4 ≤ n) (m : 0 ≤ d) :
    let x := atomSize n
    (∃ p : Law (Fin n), perMode p d) ↔ x*x ≤ d := by
  intro x
  constructor
  · rintro ⟨p,a⟩
    obtain ⟨i,e⟩ := (forced_ends p).1
    exact e.trans (((hidden_costs g m p).mp a (false,i)).1)
  intro a
  refine ⟨uniform n,(hidden_costs g m _).mpr ?_⟩
  rintro ⟨e,i⟩
  obtain ⟨u,v,y,z⟩ := equal_ends g i
  have h := mul_nonneg (atomSize_pos n).le m
  unfold x at a
  cases e <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem together_optimal (g : 4 ≤ n) (m : 0 ≤ d) :
    let x := atomSize n
    (∃ p : Law (Fin n), together p d) ↔ 2*x*x/(1+2*x) ≤ d := by
  intro x
  have u : 0 < x := atomSize_pos n
  rw [div_le_iff₀ (by positivity : 0 < 1+2*x)]
  constructor
  · rintro ⟨p,a⟩
    obtain ⟨w,_,_,r⟩ := (joint_costs g m p).mp a
    obtain ⟨⟨i,v⟩,⟨j,y⟩⟩ := forced_ends p
    unfold x
    linarith only [v,y,(r (false,i)).1,(r (true,j)).2]
  intro a
  refine ⟨uniform n,(joint_costs g m _).mpr ⟨d/2,by linarith,by linarith,?_⟩⟩
  rintro ⟨e,i⟩
  obtain ⟨l,v,y,z⟩ := equal_ends g i
  have h := mul_nonneg (atomSize_pos n).le m
  unfold x at a
  cases e <;> constructor <;> linarith

def transmitted (F : Channel (Fin n) Unit) (G : Channel Unit (Fin n)) (e : Bool × Fin n) :
    Pair (Fin n) := ⟨outputLaw (hiddenLaw e) F G,hiddenLaw e⟩

theorem one_transmission (F : Channel (Fin n) Unit) (G : Channel Unit (Fin n)) :
    transmitted F G = commonPairs (G ()) := by
  funext e
  unfold transmitted commonPairs
  congr 1
  apply test_ext
  intro f
  simp only [outputLaw,follow,mix_test]
  have v : (fun i => value (G i) f) = (fun _ : Unit => value (G ()) f) :=
    funext fun i => by cases i; rfl
  rw [v]
  simp only [val_const]

/-- One shared reader is optimized before the two tests in each case.
Only the timing of the hidden-mode choice changes. -/
theorem reader_optima (g : 4 ≤ n) (m : 0 ≤ d) :
    let x := atomSize n
    ((∃ (F : Channel (Fin n) Unit) (G : Channel Unit (Fin n)),
      Safe (fun _ => 0) 0 F G ∧ ∀ e,
        ContextBound (fun _ : Unit => transmitted F G e) (hiddenRef n) d) ↔ x*x ≤ d) ∧
    ((∃ (F : Channel (Fin n) Unit) (G : Channel Unit (Fin n)),
      Safe (fun _ => 0) 0 F G ∧ ContextBound (transmitted F G) (hiddenRef n) d) ↔
        2*x*x/(1+2*x) ≤ d) := by
  intro x
  have s (p : Law (Fin n)) : Safe (I := Fin n) (fun _ => 0) 0 (fun _ => pureLaw ()) (fun _ => p) :=
    fun _ _ _ _ _ => by norm_num
  simp only [one_transmission]
  constructor
  · constructor
    · rintro ⟨_,G,_,w⟩
      exact (perMode_optimal g m).mp ⟨G (),w⟩
    intro k
    obtain ⟨p,w⟩ := (perMode_optimal g m).mpr k
    exact ⟨fun _ => pureLaw (),fun _ => p,s p,w⟩
  constructor
  · rintro ⟨_,G,_,w⟩
    exact (together_optimal g m).mp ⟨G (),w⟩
  intro k
  obtain ⟨p,w⟩ := (together_optimal g m).mpr k
  exact ⟨fun _ => pureLaw (),fun _ => p,s p,w⟩

theorem optimized_ratio (n : ℕ) [NeZero n] :
    let x := atomSize n
    (2*x*x/(1+2*x))/(x*x) = 2*(n:ℝ)/(n+2) := by
  intro x
  have h : 0 < x := atomSize_pos n
  have t : (n:ℝ)*x = 1 := mul_inv_cancel₀ (n_real n).ne'
  have g := n_real n
  have f : 0 < 1+2*x := by positivity
  field_simp
  linarith only [t]

end Carry

#print axioms Carry.hidden_costs
#print axioms Carry.joint_costs
#print axioms Carry.perMode_optimal
#print axioms Carry.together_optimal
#print axioms Carry.one_transmission
#print axioms Carry.reader_optima
#print axioms Carry.optimized_ratio
