import Stop
noncomputable section
namespace Transcript

def phi (u v : ℝ) := (u+v)/(2+|v-u|)
def sel (u v : ℝ) := (1+v)/(2+v-u)
def blend (p u v : ℝ) := p*u+(1-p)*v

theorem phi_sym (u v : ℝ) : phi u v=phi v u := by
  unfold phi
  rw [add_comm u v,abs_sub_comm]

theorem phi_range {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ phi u v ∧ phi u v ≤ 1 := by
  have d : 0 < 2+|v-u| := by positivity
  unfold phi
  constructor
  · exact div_nonneg (add_nonneg hu.1 hv.1) d.le
  rw [div_le_iff₀ d]
  linarith [abs_nonneg (v-u)]

theorem phi_low_sorted {u v p z : ℝ} (h : u ≤ v)
    (a : 2*p-1 ≤ z) (b : blend p u v ≤ z) : phi u v ≤ z := by
  unfold phi
  rw [abs_of_nonneg (sub_nonneg.mpr h),div_le_iff₀ (by linarith : 0 < 2+(v-u))]
  unfold blend at b
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h),b]

theorem phi_low {u v p z : ℝ}
    (a : |2*p-1| ≤ z) (b : blend p u v ≤ z) : phi u v ≤ z := by
  rcases le_total u v with e|e
  · exact phi_low_sorted e (abs_le.mp a).2 b
  rw [phi_sym]
  apply phi_low_sorted (p:=1-p) e
  · linarith only [(abs_le.mp a).1]
  unfold blend at *
  linarith only [b]

theorem sel_eq {u v : ℝ} (e : u ≤ v) :
    2*sel u v-1=phi u v ∧ blend (sel u v) u v=phi u v := by
  have d : 0 < 2+v-u := by linarith
  unfold sel blend phi
  rw [abs_of_nonneg (sub_nonneg.mpr e),← add_sub_assoc]
  constructor <;> field_simp <;> ring

theorem sel_range {u v : ℝ} (e : u ≤ v)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ sel u v ∧ sel u v ≤ 1 := by
  have g := phi_range hu hv
  have t := (sel_eq e).1
  constructor <;> linarith

-- Capacity index m refers to at most m+1 atoms (so index zero has no split).
def best : ℕ → ℕ → ℝ
  | 0,_ => 0
  | _+1,0 => 1
  | n+1,m+1 => (Finset.range (m+1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun i => phi (best n i) (best n (m-i)))

theorem best_eq (n m : ℕ) :
    ∃ i ≤ m, best (n+1) (m+1)=phi (best n i) (best n (m-i)) := by
  rw [best]
  obtain ⟨i,h,t⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.range (m+1)).Nonempty from Finset.nonempty_range_iff.mpr (by omega))
    (fun i => phi (best n i) (best n (m-i)))
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp h),t⟩

theorem best_le (n i j : ℕ) :
    best (n+1) (i+j+1) ≤ phi (best n i) (best n j) := by
  rw [best]
  have t := Finset.inf'_le (s:=Finset.range (i+j+1))
    (fun x => phi (best n x) (best n (i+j-x))) (b:=i) (Finset.mem_range.mpr (by omega))
  simpa only [show i+j-i=j by omega] using t

theorem best_range (n m : ℕ) : 0 ≤ best n m ∧ best n m ≤ 1 := by
  induction n generalizing m with
  | zero => simp [best]
  | succ n ih =>
    cases m with
    | zero => simp [best]
    | succ m =>
      obtain ⟨i,_,e⟩ := best_eq n m
      rw [e]
      exact phi_range (ih i) (ih (m-i))

theorem best_sorted (n m : ℕ) :
    ∃ i j, i+j=m ∧ best n i ≤ best n j ∧
      best (n+1) (m+1)=phi (best n i) (best n j) := by
  obtain ⟨i,g,e⟩ := best_eq n m
  rcases le_total (best n i) (best n (m-i)) with h|h
  · exact ⟨i,m-i,by omega,h,e⟩
  exact ⟨m-i,i,by omega,h,e.trans (phi_sym _ _)⟩

end Transcript
end

#print axioms Transcript.phi_sym
#print axioms Transcript.phi_range
#print axioms Transcript.phi_low_sorted
#print axioms Transcript.phi_low
#print axioms Transcript.sel_eq
#print axioms Transcript.sel_range
#print axioms Transcript.best_eq
#print axioms Transcript.best_le
#print axioms Transcript.best_range
#print axioms Transcript.best_sorted
