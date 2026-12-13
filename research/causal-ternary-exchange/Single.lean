import Tree
noncomputable section
namespace Tri

def pre : {n : ℕ} → Event n → ℕ
  | 0,.leaf z => if z then 1 else 0
  | _+1,.fork K => max (total fun i => pre (K i)) (3 * top fun i => size (K i))

def post : {n : ℕ} → Event n → ℕ
  | 0,.leaf z => if z then 1 else 0
  | _+1,.fork K => total fun i => max (post (K i)) (top fun j => size (K j))

variable {n : ℕ} {u : ℝ}

theorem mix_pair (h : 0 ≤ u) (x y z : ℝ) :
    max (trial u x y) (trial u x z)=trial u x (max y z) := by
  rcases le_total z y with e|e
  · have b : trial u x z ≤ trial u x y := by unfold trial;nlinarith
    rw [max_eq_left e,max_eq_left b]
  have b : trial u x y ≤ trial u x z := by unfold trial;nlinarith
  rw [max_eq_right e,max_eq_right b]

theorem mix_total (u : ℝ) (X Y : Letter → ℕ) :
    total (fun i => trial u (X i) (Y i))=trial u (total X : ℕ) (total Y : ℕ) := by
  simp only [total,trial,Nat.cast_add]
  ring

theorem seen_zero (u : ℝ) (v w : Letter → ℝ) : seen u 0 v w=v := by
  funext i
  simp [seen]

theorem seen_one (u : ℝ) (v w : Letter → ℝ) :
    seen u 1 v w=(fun i => max (v i) (trial u (w i) (top w))) := by
  funext i
  simp [seen]

theorem single_pre (a : 0 ≤ u) (A : Event n) :
    value u 1 0 A=trial u (size A) (pre A) := by
  induction A with
  | leaf z => cases z <;> simp [size,pre,trial,value]
  | fork K ih =>
    simp only [value,act,seen_zero,show 0<(1:ℕ) by omega,ite_true,
      Nat.sub_self,ih,idle,direct]
    rw [mix_total,total_nat,top_nat,mix_pair a,size,pre]
    simp only [Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]

theorem single_post (a : 0 ≤ u) (A : Event n) :
    value u 0 1 A=trial u (size A) (post A) := by
  induction A with
  | leaf z => cases z <;> simp [size,post,trial,value]
  | fork K ih =>
    simp only [value,act,seen_one,lt_self_iff_false,ite_false,
      Nat.sub_self,ih,idle,top_nat,mix_pair a,← Nat.cast_max]
    rw [mix_total,size,post]

theorem first_price (a : 0 ≤ u) (A : Event n) :
    prob u 1 0 A=((size A:ℝ)+u*((pre A:ℝ)-size A))/3^n ∧
    prob u 0 1 A=((size A:ℝ)+u*((post A:ℝ)-size A))/3^n := by
  unfold prob
  rw [single_pre a,single_post a]
  unfold trial
  constructor <;> ring

theorem pre_dominates (A : Event n) : size A ≤ pre A := by
  induction A with
  | leaf z => exact le_rfl
  | fork K ih =>
    rw [size,pre]
    exact le_max_of_le_left (Nat.add_le_add (Nat.add_le_add (ih .a) (ih .b)) (ih .c))

theorem post_dominates (A : Event n) : pre A ≤ post A := by
  induction A with
  | leaf z => exact le_rfl
  | fork K ih =>
    have x := ih .a
    have y := ih .b
    have z := ih .c
    rw [pre,post,total,total]
    omega

end Tri
end

#print axioms Tri.mix_pair
#print axioms Tri.mix_total
#print axioms Tri.seen_zero
#print axioms Tri.seen_one
#print axioms Tri.single_pre
#print axioms Tri.single_post
#print axioms Tri.first_price
#print axioms Tri.pre_dominates
#print axioms Tri.post_dominates
