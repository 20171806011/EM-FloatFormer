import Contact

noncomputable section
namespace Rare

theorem small_solver {a b c d P Q : ℝ} (u : |a-1| ≤ 1/2)
    (v : |b-1| ≤ 1/2) (w : |c-1| ≤ 1/2) (z : |d-1| ≤ 1/2)
    (r : |P| ≤ 1) (s : |Q| ≤ 4) :
    ∃ X Y : ℝ, a*X-b*Y=P ∧ c*X+d*Y=Q ∧ |X| ≤ 15 ∧ |Y| ≤ 15 := by
  have aux (x : ℝ) (h : |x-1| ≤ 1/2) : 1/2 ≤ x ∧ |x| ≤ 3/2 := by
    rw [abs_le] at h
    rw [abs_le]
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨a1,a2⟩ := aux a u
  obtain ⟨b1,b2⟩ := aux b v
  obtain ⟨c1,c2⟩ := aux c w
  obtain ⟨d1,d2⟩ := aux d z
  have det : 1/2 ≤ a*d+b*c := by nlinarith
  have pos : 0 < a*d+b*c := by linarith
  refine ⟨(d*P+b*Q)/(a*d+b*c),(a*Q-c*P)/(a*d+b*c),?_,?_,?_,?_⟩
  · field_simp;ring
  · field_simp;ring
  · rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul d2 r (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2),
      mul_le_mul b2 s (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)]
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul a2 s (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2),
    mul_le_mul c2 r (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)]

structure Setup (O : Type) [Fintype O] where
  l : O
  r : O
  z : O
  lr : l ≠ r
  lz : l ≠ z
  rz : r ≠ z
  k : 3 ≤ (Fintype.card O:ℝ)
  u : ℝ
  t : ℝ
  up : 0 < u
  tp : 0 < t
  norm : (Fintype.card O:ℝ)*u=1
  tiny : Fintype.card O*(40*t) ≤ u/100

def canonical (k : ℕ) (h : 3 ≤ k) : Setup (Fin k) where
  l := ⟨0,by omega⟩
  r := ⟨1,by omega⟩
  z := ⟨2,by omega⟩
  lr := by intro e; have a := congrArg Fin.val e; exact Nat.zero_ne_one a
  lz := by intro e; have a := congrArg Fin.val e; exact (by decide : (0:ℕ)≠2) a
  rz := by intro e; have a := congrArg Fin.val e; exact (by decide : (1:ℕ)≠2) a
  k := by rw [Fintype.card_fin];exact_mod_cast h
  u := 1/k
  t := 1/(4000*(k:ℝ)^2)
  up := by have b : 0 < k := by omega
           positivity
  tp := by have b : 0 < k := by omega
           positivity
  norm := by
    have b : 0 < k := by omega
    have z : 0 < (k:ℝ) := by exact_mod_cast b
    rw [Fintype.card_fin];field_simp
  tiny := by
    have b : 0 < k := by omega
    have z : 0 < (k:ℝ) := by exact_mod_cast b
    rw [Fintype.card_fin];field_simp
    norm_num

variable {O : Type} [Fintype O] (C : Setup O)

theorem up_le : C.u ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_right C.k C.up.le,C.norm,C.up]

theorem tcap : 40*C.t ≤ C.u/100 := by
  have s := mul_le_mul_of_nonneg_right C.k
    (show 0 ≤ 40*C.t from mul_nonneg (by norm_num) C.tp.le)
  linarith [C.tiny,C.tp]

theorem tp_le : C.t ≤ 1/4 := by linarith [tcap C,up_le C]

variable [DecidableEq O]

def linearP (i : Option O) := C.u * ∑ o, ray i o
def linearQ (i : Option O) := 2*C.u*(ray i C.l-ray i C.r)
def linA (i : Option O) := 1-C.t*(ray i C.l-ray i C.z)
def linB (i : Option O) := 1+C.t*(ray i C.r-ray i C.z)
def linC (i : Option O) := 1-2*C.t*ray i C.l
def linD (i : Option O) := 1+2*C.t*ray i C.r

structure Sol (i : Option O) where
  X : ℝ
  Y : ℝ
  first : linA C i*X - linB C i*Y = linearP C i
  second : linC C i*X + linD C i*Y = linearQ C i
  boundX : |X| ≤ 15
  boundY : |Y| ≤ 15

theorem solvable (i : Option O) : Nonempty (Sol C i) := by
  have a (x y : O) : |C.t*(ray i x-ray i y)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos C.tp]
    have h : |ray i x-ray i y| ≤ 2 :=
      (abs_sub _ _).trans (by rw [(ray_unit i x).1,(ray_unit i y).1];norm_num)
    linarith [mul_le_mul_of_nonneg_left h C.tp.le,tp_le C]
  have b (x : O) : |2*C.t*ray i x| ≤ 1/2 := by
    rw [abs_mul,(ray_unit i x).1,abs_of_pos (mul_pos (by norm_num) C.tp)]
    linarith [tp_le C]
  have d : |linearP C i| ≤ 1 := by
    rw [linearP,abs_mul,abs_of_pos C.up]
    have u : |∑ o, ray i o| ≤ Fintype.card O := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      simp only [fun o => (ray_unit i o).1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact le_rfl
    linarith [mul_le_mul_of_nonneg_left u C.up.le,C.norm]
  have e : |linearQ C i| ≤ 4 := by
    rw [linearQ,abs_mul,abs_of_pos (mul_pos (by norm_num) C.up)]
    have h := abs_sub (ray i C.l) (ray i C.r)
    rw [(ray_unit i C.l).1,(ray_unit i C.r).1] at h
    linarith [mul_le_mul_of_nonneg_left h C.up.le,up_le C]
  have u : |linA C i-1| ≤ 1/2 := by
    rw [linA,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact a _ _
  have v : |linB C i-1| ≤ 1/2 := by
    rw [linB,add_sub_cancel_left];exact a _ _
  have w : |linC C i-1| ≤ 1/2 := by
    rw [linC,sub_right_comm,sub_self,zero_sub,abs_neg];exact b _
  have z : |linD C i-1| ≤ 1/2 := by
    rw [linD,add_sub_cancel_left];exact b _
  obtain ⟨X,Y,f,g,m,n⟩ := small_solver u v w z d e
  exact ⟨⟨X,Y,f,g,m,n⟩⟩

def rootXY (i : Option O) : Sol C i := Classical.choice (solvable C i)

end Rare
end

#print axioms Rare.small_solver
#print axioms Rare.up_le
#print axioms Rare.tcap
#print axioms Rare.tp_le
#print axioms Rare.solvable
