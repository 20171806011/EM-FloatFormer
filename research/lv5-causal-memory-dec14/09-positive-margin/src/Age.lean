import Marginal

/-! The binary age-label law and exact forced-label count. -/
noncomputable section
namespace Margin
namespace Age

open Twin Twin.Ring Twin.Trace
variable {e a : ℝ} {n : ℕ} {M K L : Type}

def dial (now : Bool) (n : ℕ) (a : ℝ) (w : Word) : ℝ :=
  if n < w.length then a * sgn (mark w (if now then 0 else n)) else 0

theorem dial_bounded (hq : 0 ≤ a) (hl : a ≤ 1) (now : Bool) (n : ℕ) (w : Word) :
    mild (dial now n a w) := by
  unfold dial
  split
  · cases mark w (if now then 0 else n) <;> norm_num [mild,sgn] <;> constructor <;> linarith only [hq,hl]
  norm_num [mild]

theorem sign_good (hq : 0 ≤ a) (now : Bool) (n : ℕ) (w : Word) :
    fee (dial now n a w) (mark w (if now then 0 else n)) = 0 := by
  unfold dial
  split
  · cases mark w (if now then 0 else n) <;> simp [fee,sgn,max_eq_right (neg_nonpos.mpr hq)]
  simp [fee]

theorem edge (d : Block n) (i : Fin (n+1)) :
    dial false n a (ext i ++ word d) = a * sgn (d i) := by
  have hl : n < (ext i ++ word d).length := by
    rw [List.length_append,word_length]; omega
  rw [dial,ite_eq_left hl]
  simp [at_edge]

theorem instant (b : Bool) :
    dial true n a (word (fun _ : Fin (n+1) => b)) = a * sgn b := by
  have hi := word_mark (fun _ : Fin (n+1) => b) ⟨0,by omega⟩
  simp at hi
  have hl : n < (word (fun _ : Fin (n+1) => b)).length := by simp [word_length]
  simp [dial,hl,hi]

theorem face (h : e < 3/256*a) (b : Bool) : need (a*sgn b) e b := by
  cases b <;> norm_num [need,sgn] <;> linarith only [h]

theorem spectra_equal (t n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    total t (fun w => f (dial false n a w)) =
      total t (fun w => f (dial true n a w)) := by
  by_cases h : t ≤ n
  · apply total_congr
    intro w hw
    simp [dial,show ¬ n < w.length by omega]
  have hv : t = t-(n+1)+(n+1) := by omega
  let m := t-(n+1)
  have ht : t = m+(n+1) := hv
  have he (b : Bool) : total t (fun w => f (dial b n a w)) =
      total (m+(n+1)) (fun w => f (a * sgn (mark w (if b then 0 else n)))) := by
    rw [ht]
    apply total_congr
    intro w hw
    simp [dial,show n < w.length by omega]
  rw [he false,he true]
  have hh (i : ℕ) (hi : i ≤ n) : total (m+(n+1)) (fun w => f (a * sgn (mark w i))) =
      2^n * total m (fun _ => f (a * sgn false) + f (a * sgn true)) :=
    drop_mark m n i hi (fun b _ => f (a * sgn b))
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [hh n le_rfl,hh 0 (Nat.zero_le _)]

theorem lag_exact [Fintype M] [Fintype K] [Fintype L]
    (hq : 0 ≤ a) (hl : a ≤ 1) (hz : 0 ≤ e) (he : e < 3/256*a) :
    fits (dial false n a) M K L e ↔
      2^(n+1) ≤ Fintype.card M ∧ 4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  have hc : Fintype.card (Block n) = 2^(n+1) := by simp [Block]
  rw [←hc]
  refine exact_resources (fun w => dial_bounded hq hl _ _ w) (by linarith only [hl,he]) hz (reg n)
    ?_ ?_ (word (n:=n)) ?_
  · intro w
    change fee _ ((reg n).run w ⟨n,by omega⟩) = 0
    rw [reg_mark]
    exact sign_good hq false n w
  · intro b
    let i : Fin (n+1) := ⟨n,by omega⟩
    exact ⟨ext i ++ word (fun _ : Fin (n+1) => b),by rw [edge]; exact face he b⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have ht : y i = !(x i) := by cases hx : x i <;> cases hy : y i <;> simp_all
  refine ⟨ext i,x i,?_⟩
  rw [edge,edge,ht]
  exact ⟨face he _,face he _⟩

theorem now_exact [Fintype M] [Fintype K] [Fintype L]
    (hq : 0 ≤ a) (hl : a ≤ 1) (hz : 0 ≤ e) (he : e < 3/256*a) :
    fits (dial true n a) M K L e ↔
      2 ≤ Fintype.card M ∧ 4 ≤ Fintype.card K ∧ 4 ≤ Fintype.card L := by
  rw [← Fintype.card_bool]
  refine exact_resources (fun w => dial_bounded hq hl _ _ w) (by linarith only [hl,he]) hz one
    ?_ ?_ (fun b => word (fun _ : Fin (n+1) => b)) ?_
  · intro w
    change fee _ (one.run w) = 0
    rw [one_mark]
    exact sign_good hq true n w
  · intro b
    exact ⟨word (fun _ : Fin (n+1) => b),by rw [instant]; exact face he b⟩
  intro x y hxy
  have h : y = !x := by cases x <;> cases y <;> simp_all
  refine ⟨[],x,?_⟩
  rw [List.nil_append,List.nil_append,instant,instant,h]
  exact ⟨face he _,face he _⟩

theorem nonempty_depth (w : Word) (h : w.length ≤ n) :
    dial now n a w = 0 := by
  unfold dial
  rw [ite_eq_right (not_lt.mpr h)]

end Age
end Margin
