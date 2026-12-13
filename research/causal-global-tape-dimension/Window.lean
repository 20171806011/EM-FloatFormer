import Motion

namespace Dimension
noncomputable section
set_option maxRecDepth 4096
variable {S A O : Type} [Fintype S] [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T i j n m : ℕ} {e : ℝ}
  {u v : Tape S A} {d : Row S A}

omit [Fintype S] in
theorem glue {P Q : Tape S A → Prop} (win : high e μ s o F (n+m))
    (large : e < mass μ n P * mass μ m Q) :
    ∃ a b, a.length=n ∧ b.length=m ∧ P a ∧ Q b ∧ allWords s o F (a++b) := by
  by_contra! none
  have ub : mass μ (n+m) (allWords s o F) ≤ 1 - mass μ n P * mass μ m Q := avoid none
  unfold high at win
  linarith

theorem mode_cutL (B : Budget (Fintype.card S) e) (win : high e μ s o F (n+m))
    (h : peak (Fintype.card S) < mass μ n (sameL s n u))
    (q : bulk (Fintype.card S) e ≤ Y μ o m) (l : u.length=n) :
    wide S F n m ↔ reach s u := by
  obtain ⟨a,b,la,lb,same,sep,actual⟩ := glue win (B.noCold h q)
  have link : reach s a ↔ reach s u := by
    constructor <;> intro yes z
    · obtain ⟨w,k,p⟩ := yes z
      exact ⟨w,k.trans (la.trans l.symm),(same w (k.trans la)).trans p⟩
    · obtain ⟨w,k,p⟩ := yes z
      exact ⟨w,k.trans (l.trans la.symm),(same w (k.trans l)).symm.trans p⟩
  have jn := junction actual
  rw [la,lb,link,and_iff_left sep] at jn
  exact jn

theorem mode_cutR (B : Budget (Fintype.card S) e) (win : high e μ s o F (n+m))
    (h : peak (Fintype.card S) < mass μ m (sameR o m v))
    (q : bulk (Fintype.card S) e ≤ X μ s n) (l : v.length=m) :
    wide S F n m ↔ separate o v := by
  have pr := B.noCold h q
  rw [mul_comm] at pr
  obtain ⟨a,b,la,lb,r,same,actual⟩ := glue win pr
  have link : separate o b ↔ separate o v := by
    constructor <;> intro yes z w ne
    · obtain ⟨x,k,p⟩ := yes z w ne
      exact ⟨x,k.trans (lb.trans l.symm),by rwa [same z x (k.trans lb),same w x (k.trans lb)]⟩
    · obtain ⟨x,k,p⟩ := yes z w ne
      exact ⟨x,k.trans (l.trans lb.symm),by rwa [←same z x (k.trans l),←same w x (k.trans l)]⟩
  have jn := junction actual
  rw [la,lb,link,and_iff_right r] at jn
  exact jn

attribute [local irreducible] E mass

theorem prevL (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (grow : ∀ k, (1-e)*Y μ o k ≤ Y μ o (k+1))
    (endpt : j ≤ T) (full : wide S F j (T-j)) (late : horizon (Fintype.card S)<j) :
    wide S F (j-1) (T-(j-1)) := by
  let H := horizon (Fintype.card S)
  let a := j-(H+1)
  have last : a+(H+1)=j := by unfold a H; omega
  have big := (hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le endpt]) full).2
  have support (t : ℕ) (le : t≤H+1) : bulk (Fintype.card S) e ≤ Y μ o (T-(a+t)) :=
    B.window grow big (by omega) (by unfold H at *; omega)
  obtain ⟨u,l,init⟩ := fixL B (n:=a) (s:=s) (F:=F) (by rwa [Nat.add_zero,Nat.add_sub_of_le (by omega : a≤T)])
    (support 0 (by omega))
  have eq (k : ℕ) (le : k≤H+1) :
      wide S F (a+k) (T-(a+k)) ↔ reach s (u++List.replicate k d) := by
    have strong := motionL B win h l (by omega : a+k≤T) init
      (fun t lt => support t (lt.trans le))
    exact mode_cutL B (by rwa [Nat.add_sub_of_le (by omega : a+k≤T)]) strong
      (support k le) (by simp [l])
  have top := (eq (H+1) le_rfl).mp (by rwa [last])
  rw [show j-1=a+H by omega]
  exact (eq H (by omega)).mpr (rollbackL B.size (Nat.le_max_left _ _) top)

theorem prevR (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (grow : ∀ k, (1-e)*X μ s k ≤ X μ s (k+1))
    (endpt : j ≤ T) (full : wide S F (T-j) j) (late : horizon (Fintype.card S)<j) :
    wide S F (T-(j-1)) (j-1) := by
  let H := horizon (Fintype.card S)
  let a := j-(H+1)
  have last : a+(H+1)=j := by unfold a H; omega
  have big := (hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.sub_add_cancel endpt]) full).1
  have support (t : ℕ) (le : t≤H+1) : bulk (Fintype.card S) e ≤ X μ s (T-(a+t)) :=
    B.window grow big (by omega) (by unfold H at *; omega)
  obtain ⟨v,l,init⟩ := fixR B (m:=a) (o:=o) (F:=F) (by rwa [Nat.add_zero,Nat.sub_add_cancel (by omega : a≤T)])
    (support 0 (by omega))
  have eq (k : ℕ) (le : k≤H+1) :
      wide S F (T-(a+k)) (a+k) ↔ separate o (List.replicate k d++v) := by
    have strong := motionR B win h (by omega : a+k≤T) init
      (fun t lt => support t (lt.trans le))
    exact mode_cutR B (by rwa [Nat.sub_add_cancel (by omega : a+k≤T)]) strong
      (support k le) (by simp [l,Nat.add_comm])
  have top := (eq (H+1) le_rfl).mp (by rwa [last])
  rw [show j-1=a+H by omega]
  exact (eq H (by omega)).mpr (rollbackR B.size (Nat.le_max_right _ _) top)

#print axioms glue
#print axioms mode_cutL
#print axioms mode_cutR
#print axioms prevL
#print axioms prevR
end
end Dimension
