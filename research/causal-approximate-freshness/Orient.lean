import Stop
noncomputable section
namespace Transcript

abbrev Residual := Bool → ℝ
def unitBox (r : Residual) := ∀ q, |r q| ≤ 1
def shift (r : Residual) (q : Bool) (d : ℝ) : Residual :=
  fun j => if j=q then r j+d else r j
def potential (h : World) (r : Residual) :=
  2 + dir (h false)*r false + dir (h true)*r true
def flipBy (b a : Bool) := if b then !a else a

theorem potential_pos (h : World) (r : Residual) (p : unitBox r) :
    0 ≤ potential h r := by
  obtain ⟨a,b⟩ := abs_le.mp (p false)
  obtain ⟨c,d⟩ := abs_le.mp (p true)
  unfold potential dir
  split <;> split <;> linarith

theorem potential_shift (h : World) (r : Residual) (q : Bool) (d : ℝ) :
    potential h (shift r q d)=potential h r+dir (h q)*d := by
  cases q <;> simp [potential,shift] <;> ring

theorem shift_unit (r : Residual) (p : unitBox r) (q : Bool) (d : ℝ)
    (t : |r q+d| ≤ 1) : unitBox (shift r q d) := by
  intro j
  by_cases e : j=q
  · simpa [shift,e] using t
  simp [shift,e,p j]

theorem choose_orientation (b C y : ℝ) (k : |b| ≤ C) (p : |y| ≤ 1) :
    ∃ x : Bool, ∃ d : ℝ, (if x then -b else b)=C*d ∧ |y+d| ≤ 1 := by
  obtain ⟨l,u⟩ := abs_le.mp k
  obtain ⟨v,w⟩ := abs_le.mp p
  by_cases t : 0 < C
  · have z : -(1:ℝ) ≤ b/C := (le_div_iff₀ t).mpr (by linarith)
    have h : b/C ≤ 1 := (div_le_iff₀ t).mpr (by linarith)
    have g : C*(b/C)=b := by field_simp
    by_cases j : 0 ≤ y
    · by_cases i : 0 ≤ b/C
      · exact ⟨true,-(b/C),by simp [mul_neg,g],abs_le.mpr ⟨by linarith,by linarith⟩⟩
      exact ⟨false,b/C,by simp [g],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    by_cases i : 0 ≤ b/C
    · exact ⟨false,b/C,by simp [g],abs_le.mpr ⟨by linarith,by linarith⟩⟩
    exact ⟨true,-(b/C),by simp [mul_neg,g],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨false,0,by simp; linarith,by simpa using p⟩

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

theorem relabel_cut (f : Ω → Bool) (b a : Bool) :
    cut s (fun i => flipBy b (f i)) a=cut s f (flipBy b a) := by
  ext i
  cases b <;> cases a <;> cases e : f i <;> simp [cut,flipBy,e]

theorem relabel_bias (f : Ω → Bool) (b : Bool) :
    bias w s (fun i => flipBy b (f i))=if b then -bias w s f else bias w s f := by
  cases b <;> simp [bias,flipBy,cut]

theorem relabel_mix (u : Bool → Bool → ℝ) (b : Bool) :
    mix (fun a z => u (flipBy b a) z)=mix u := by
  cases b <;> simp [mix,flipBy]; ring

theorem mix_lower {u v : Bool → Bool → ℝ} (x : ℝ)
    (b : ∀ a z, x*v a z ≤ u a z) : x*mix v ≤ mix u := by
  unfold mix
  linarith only [b true true,b true false,b false true,b false false]

-- It is legal here to use either orientation of any private test.
-- The new program copies the reference program's zero-question subtree.
theorem orient (P : Plan Ω n) (r : Residual) (p : unitBox r) :
    ∃ Q : Plan Ω n, ∀ h A, -charge w s P*potential h r ≤ edge w h s Q A := by
  induction P generalizing s r with
  | done =>
    refine ⟨.done,?_⟩
    intro h A
    cases A
    simp [charge,edge]
  | @act m f k ih =>
    let C := charge w s (Plan.act f k)
    let V (a z : Bool) := charge w (cut s (f false) a) (k false a z)
    have a0 : |bias w s (f false)| ≤ C := by unfold C;rw [charge]; exact le_max_left _ _
    have a1 : mix V ≤ C := by unfold C;rw [charge]; exact le_max_right _ _
    have solve (q : Bool) :
        ∃ g : Ω → Bool, ∃ l : Bool → Bool → Plan Ω m, ∀ h : World, ∀ d : Bool → Bool → Ask m,
          -C*potential h r ≤ dir (h q)*bias w s g +
            mix (fun a z => edge w h (cut s g a) (l a z) (d a z)) := by
      obtain ⟨b,e,u,i⟩ := choose_orientation _ _ _ a0 (p q)
      let y := shift r q e
      have py : unitBox y := shift_unit r p q e i
      let g (i : Ω) := flipBy b (f false i)
      have bv : bias w s g=C*e := (relabel_bias w s (f false) b).trans u
      have h0 (a z : Bool) := ih false (flipBy b a) z (cut s (f false) (flipBy b a)) y py
      let l (a z : Bool) := Classical.choose (h0 a z)
      refine ⟨g,l,?_⟩
      intro h d
      have child (a z : Bool) : -(potential h y)*V (flipBy b a) z ≤
          edge w h (cut s g a) (l a z) (d a z) := by
        unfold g
        rw [relabel_cut]
        have t := Classical.choose_spec (h0 a z) h (d a z)
        unfold V l
        rw [neg_mul, mul_comm,← neg_mul]
        exact t
      have v := mix_lower (v:=fun a z => V (flipBy b a) z) (-(potential h y)) child
      rw [relabel_mix V b] at v
      have t := mul_le_mul_of_nonneg_left a1 (potential_pos h y py)
      rw [bv]
      unfold y at v t
      rw [potential_shift] at v t
      linarith only [v,t]
    let g (q : Bool) := Classical.choose (solve q)
    let l (q : Bool) := Classical.choose (Classical.choose_spec (solve q))
    refine ⟨.act g l,?_⟩
    intro h A
    cases A with
    | play q d =>
      have t := Classical.choose_spec (Classical.choose_spec (solve q)) h d
      simp only [edge,Fintype.sum_bool]
      exact t

theorem orient_root (P : Plan Ω n) :
    ∃ Q : Plan Ω n, ∀ h A, -2*charge w s P ≤ edge w h s Q A := by
  obtain ⟨Q,b⟩ := orient w s P (fun _ => 0) (by intro q;norm_num)
  refine ⟨Q,?_⟩
  intro h A
  have t := b h A
  simp [potential] at t
  linarith only [t]

theorem transfer (P : Plan Ω n) {D : ℝ} (v : charge w s P ≤ D*mass w s) :
    ∃ Q : Plan Ω n, good w s Q D := by
  obtain ⟨Q,b⟩ := orient_root w s P
  exact ⟨Q,fun h A => by linarith only [b h A,v]⟩

end Transcript
end

#print axioms Transcript.potential_pos
#print axioms Transcript.potential_shift
#print axioms Transcript.shift_unit
#print axioms Transcript.choose_orientation
#print axioms Transcript.relabel_cut
#print axioms Transcript.relabel_bias
#print axioms Transcript.relabel_mix
#print axioms Transcript.mix_lower
#print axioms Transcript.orient
#print axioms Transcript.orient_root
#print axioms Transcript.transfer
