import Example

noncomputable section
namespace Buy

/-- The certificate is a single adverse coupling even when the policy
    may choose which receipt to attempt first. -/
theorem counter (c x y v t : ℝ) (hx : x = 1/72+2*v/3-y/3)
    (ht : t = 1/120+2*y/3-v/3) (hy : 0 ≤ y) (yu : y ≤ 1/500)
    (hv : 0 ≤ v) (vu : v ≤ 1/80) :
    ∃ w z, audit nA hA nB hB w z ∧
      bayesA c w z ≤ 1/20 + max 0 (x-9*c/10) + max 0 (y-c/10) - c ∧
      bayesB c w z ≤ 1/18 + max 0 (v-35*c/48) + max 0 (t-13*c/48) - c := by
  unfold bayesA bayesB
  apply (paid_equiv (r:=1/3) (by norm_num) (by norm_num) c c _ _ nA hA nB hB).mpr
  exact ⟨tabA x y,tabB v t,fitA (by linarith) (by linarith) hy (by linarith),
    fitB hv (by linarith) (by linarith) (by linarith),synchronized hx ht,
    (askA c x y).le,(askB c v t).le⟩

theorem cap_A {c : ℝ} (hc : 0 ≤ c) :
    ∃ w z, audit nA hA nB hB w z ∧ bayesA c w z ≤ sureA c := by
  obtain ⟨w,z,ok,ha,_⟩ := counter c _ (min (c/10) (1/672)) 0 _ rfl rfl
    (by rw [le_min_iff];constructor <;> linarith)
    ((min_le_right _ _).trans (by norm_num)) le_rfl (by norm_num)
  refine ⟨w,z,ok,ha.trans ?_⟩
  unfold sureA
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem cap_B {c : ℝ} (hc : 0 ≤ c) :
    ∃ w z, audit nA hA nB hB w z ∧ bayesB c w z ≤ sureB c := by
  obtain ⟨w,z,ok,_,hb⟩ := counter c _ 0 (min (35*c/48) (7/592)) _ rfl rfl
    le_rfl (by norm_num) (by rw [le_min_iff];constructor <;> linarith)
    ((min_le_right _ _).trans (by norm_num))
  refine ⟨w,z,ok,hb.trans ?_⟩
  unfold sureB
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem cap_mixed {c : ℝ} (hc : 0 ≤ c) :
    ∃ w z, audit nA hA nB hB w z ∧
      bayesA c w z ≤ sureM c ∧ bayesB c w z ≤ sureM c := by
  obtain ⟨w,z,ok,ha,hb⟩ := counter c _ 0 (min (151*c/240) (151/13840)) _ rfl rfl
    le_rfl (by norm_num) (by rw [le_min_iff];constructor <;> linarith)
    ((min_le_right _ _).trans (by norm_num))
  refine ⟨w,z,ok,ha.trans ?_,hb.trans ?_⟩ <;>
    unfold sureM <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

theorem premium {c : ℝ} (hc : 0 < c) (hu : c < 3/173) :
    max 0 (max (sureA c) (sureB c)) < sureM c := by
  unfold sureA sureB sureM
  apply lt_of_lt_of_le _ (le_max_right _ _)
  simp only [max_lt_iff]
  constructor
  · linarith
  exact ⟨⟨by linarith,by linarith⟩,by linarith, by linarith⟩

theorem dormant {c : ℝ} (hc : 3/185 ≤ c) (hu : c < 3/173) :
    sureA c = 1/20-c ∧ sureB c = 1/18-c ∧
    1/18-c < sureM c ∧ 0 < 1/18-c := by
  refine ⟨max_eq_left (by linarith),max_eq_left (by linarith),
    lt_of_lt_of_le ?_ (le_max_right _ _),by linarith⟩
  linarith

theorem numerical :
    sureA (1/60) = 1/30 ∧ sureB (1/60) = 7/180 ∧
    sureM (1/60) = 847/21600 ∧ sureM (1/60)-sureB (1/60) = 7/21600 := by
  norm_num [sureA,sureB,sureM,max_def]

end Buy
end
#print axioms Buy.counter
#print axioms Buy.cap_A
#print axioms Buy.cap_B
#print axioms Buy.cap_mixed
#print axioms Buy.premium
#print axioms Buy.dormant
#print axioms Buy.numerical
