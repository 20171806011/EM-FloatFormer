import Window
import Mathlib.Tactic.IntervalCases

namespace Dimension
noncomputable section
set_option maxRecDepth 4096
variable {S A O : Type} [Fintype S] [Fintype (Row S A)] {μ : Law (Row S A)}
  {s : S} {o : Decoder S O} {F : Target A O} {T i j n m W : ℕ} {e : ℝ}
  {u v : Tape S A} {d : Row S A}

theorem near (B : Budget W e) (J : ℕ → Prop) (p : ℕ → ℝ)
    (grow : ∀ k, (1-e)*p k ≤ p (k+1))
    (top : ∀ k, k≤T → J k → 1-e≤p (T-k))
    (retreat : ∀ k, k≤T → J k → horizon W<k → J (k-1))
    (endpt : j ≤ T) (full : J j) (le : i≤j) : bulk W e ≤ p (T-i) := by
  classical
  have ex : ∃ k, i≤k ∧ J k := ⟨j,le,full⟩
  let k := Nat.find ex
  have ik : i≤k := (Nat.find_spec ex).1
  have jk : J k := (Nat.find_spec ex).2
  have kj : k≤j := Nat.find_min' ex ⟨le,full⟩
  have close : k≤i+horizon W := by
    by_contra! far
    have old := retreat k (by omega) jk (by omega)
    have minimal : k≤k-1 := Nat.find_min' ex ⟨by omega,old⟩
    omega
  exact B.window grow (top k (by omega) jk) (by omega) (by omega)

theorem before (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (r : j<T) (full : wide S F j (T-j)) (le : i≤j) :
    bulk (Fintype.card S) e ≤ Y μ o (T-i) := by
  have y := (hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le r.le]) full).2
  have grow := grow_right μ o (by omega : 0<T-j) y
  exact near B (fun k => wide S F k (T-k)) (Y μ o) grow
    (fun _ lt hot' => (hot (μ:=μ) (s:=s) (by rwa [Nat.add_sub_of_le lt]) hot').2)
    (fun _ => prevL B win h grow) r.le full le

theorem after (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (l : 0<j) (r : j≤T) (full : wide S F j (T-j)) (le : i≤T-j) :
    bulk (Fintype.card S) e ≤ X μ s (T-i) := by
  have x := (hot (μ:=μ) (s:=s) (o:=o) (by rwa [Nat.add_sub_of_le r]) full).1
  have grow := grow_left μ s l x
  exact near B (fun k => wide S F (T-k) k) (X μ s) grow
    (fun _ lt hot' => (hot (μ:=μ) (o:=o) (by rwa [Nat.sub_add_cancel lt]) hot').1)
    (fun _ => prevR B win h grow) (by omega : T-j≤T) (by rwa [Nat.sub_sub_self r]) le

theorem left_program (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (r : j<T) (full : wide S F j (T-j)) :
    peak (Fintype.card S) < mass μ j (sameL s j (List.replicate j d)) := by
  have init : peak (Fintype.card S) < mass μ 0 (sameL s 0 []) := by
    have ok : sameL (A:=A) s 0 [] [] := fun _ _ => rfl
    simp [mass,E,yes ok,peak,slack_pos]
  have z := motionL (u:=[]) (i:=0) B win h rfl (by omega : 0+j≤T) init
    (fun _ lt => by rw [Nat.zero_add]; exact before B win h r full lt)
  simpa using z

theorem right_program (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (h : frequent μ d) (l : 0<j) (r : j≤T) (full : wide S F j (T-j)) :
    peak (Fintype.card S) < mass μ (T-j) (sameR o (T-j) (List.replicate (T-j) d)) := by
  have init : peak (Fintype.card S) < mass μ 0 (sameR o 0 []) := by
    have ok : sameR (A:=A) o 0 [] [] := fun _ _ _ => rfl
    simp [mass,E,yes ok,peak,slack_pos]
  have z := motionR B win h (by omega : 0+(T-j)≤T) init
    (fun _ lt => by rw [Nat.zero_add]; exact after B win h l r full lt)
  simpa using z

/-- One saturated internal cut. Every key-wise frequent table works,
    keeping the original initial name and output mapping. -/
theorem erase_clock (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (l : 0<j) (r : j<T) (full : wide S F j (T-j)) (h : frequent μ d) :
    allWords s o F (List.replicate T d) := by
  have left := left_program B win h r full
  have right := right_program B win h l r.le full
  have win' : high e μ s o F (j+(T-j)) := by rwa [Nat.add_sub_of_le r.le]
  obtain ⟨u,v,lu,lv,a,b,good⟩ := glue win' (B.fit left right)
  rw [←Nat.add_sub_of_le r.le,List.replicate_add]
  intro x len
  obtain ⟨xs,ys,lx,ly,rfl⟩ := factor x _ _ len
  have ax : xs.length=j := by simpa using lx
  have ay : ys.length=T-j := by simpa using ly
  rw [split _ _ _ lx,a xs ax,b _ _ ay]
  exact actual good _ _ (ax.trans lu.symm) (ay.trans lv.symm)

theorem derandomize (B : Budget (Fintype.card S) e) (win : high e μ s o F T)
    (l : 0<j) (r : j<T) (full : wide S F j (T-j)) :
    ∃ d, frequent μ d ∧ allWords s o F (List.replicate T d) := by
  obtain ⟨d,h⟩ := chooseRows μ
  exact ⟨d,h,erase_clock B win l r full h⟩

theorem polynomial (sz : 2≤Fintype.card S)
    (win : high (safe (Fintype.card S)) μ s o F T)
    (l : 0<j) (r : j<T) (full : wide S F j (T-j)) (h : frequent μ d) :
    allWords s o F (List.replicate T d) := by
  have p : 0 ≤ safe (Fintype.card S) := by
    unfold safe
    have a := Nat.cast_nonneg (α:=ℝ) (Fintype.card S)
    have b := Nat.cast_nonneg (α:=ℝ) (horizon (Fintype.card S))
    exact (one_div_pos.mpr (by linarith)).le
  exact erase_clock (closed_bound sz p le_rfl) win l r full h

theorem ninety_nine (l : 2≤W) (h : W≤8) : Budget W (1/100) := by
  refine ⟨l,by norm_num,by norm_num,?_⟩
  interval_cases W <;> norm_num [bulk,horizon,leftLen,rightLen,pairCount]

#print axioms near
#print axioms before
#print axioms after
#print axioms left_program
#print axioms right_program
#print axioms erase_clock
#print axioms derandomize
#print axioms polynomial
#print axioms ninety_nine
end
end Dimension
