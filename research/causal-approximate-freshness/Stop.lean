import Tree
noncomputable section
namespace Transcript

-- Unnormalized sums over the two actions, average over the two public signs.
def mix (u : Bool → Bool → ℝ) :=
  (u true true + u true false + (u false true + u false false))/2

theorem mix_le {u v : Bool → Bool → ℝ} (b : ∀ a z, u a z ≤ v a z) : mix u ≤ mix v := by
  unfold mix
  linarith only [b true true,b true false,b false true,b false false]

theorem mix_mono_scale {u v : Bool → Bool → ℝ} (x : ℝ)
    (b : ∀ a z, u a z ≤ x*v a z) : mix u ≤ x*mix v := by
  unfold mix
  linarith only [b true true,b true false,b false true,b false false]

def halt : (n : ℕ) → Ask n
  | 0 => .done
  | n+1 => .play true (fun _ _ => halt n)

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

-- Every policy below is measured along the reference path that always asks zero.
def charge (w : Ω → ℝ) : {n : ℕ} → Finset Ω → Plan Ω n → ℝ
  | 0,_,.done => 0
  | _+1,t,.act f k =>
    max |bias w t (f false)| (mix fun a z => charge w (cut t (f false) a) (k false a z))

def variation (w : Ω → ℝ) : {n : ℕ} → Finset Ω → Plan Ω n → ℝ
  | 0,_,.done => 0
  | _+1,t,.act f k =>
    |bias w t (f false)| + (mix fun a z => variation w (cut t (f false) a) (k false a z))

variable (P : Plan Ω n)
def good (D : ℝ) := ∀ h A, -2*D*mass w s ≤ edge w h s P A

-- Average two fixed-world edges to retain exactly the queried-zero contribution.
def probe (A : Ask n) := (edge w (fun _ => true) s P A +
  edge w (fun q => !q) s P A)/2

theorem charge_pos : 0 ≤ charge w s P := by
  cases P with
  | done => simp [charge]
  | act f k => rw [charge]; exact (abs_nonneg _).trans (le_max_left _ _)

theorem var_charge : variation w s P ≤ n*charge w s P := by
  induction P generalizing s with
  | done => simp [variation,charge]
  | @act m f k ih =>
    rw [variation,charge,Nat.cast_succ]
    have b := mix_mono_scale (m:ℝ) (fun a z => ih false a z (cut s (f false) a))
    have c := mul_le_mul_of_nonneg_left
      (le_max_right |bias w s (f false)|
        (mix fun a z => charge w (cut s (f false) a) (k false a z)))
      (Nat.cast_nonneg (α:=ℝ) m)
    have d := le_max_left |bias w s (f false)|
        (mix fun a z => charge w (cut s (f false) a) (k false a z))
    linarith only [b,c,d]

theorem probe_step (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)
    (q : Bool) (d : Bool → Bool → Ask n) :
    probe w s (.act f k) (.play q d) =
    (if q then 0 else bias w s (f q)) +
      mix (fun a z => probe w (cut s (f q) a) (k q a z) (d a z)) := by
  cases q <;> simp only [probe,edge,dir,mix,Fintype.sum_bool,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem probe_halt : probe w s P (halt n)=0 := by
  induction P generalizing s with
  | done => simp [probe,halt,edge]
  | act f k ih => simp [halt,probe_step,mix,ih]

theorem stop_gap : ∃ A B : Ask n, probe w s P A-probe w s P B=charge w s P := by
  induction P generalizing s with
  | done => exact ⟨.done,.done,by simp [charge]⟩
  | @act m f k ih =>
    rw [charge]
    apply le_total |bias w s (f false)|
        (mix fun a z => charge w (cut s (f false) a) (k false a z)) |>.elim
    · intro e
      rw [max_eq_right e]
      have h (a z : Bool) := ih false a z (cut s (f false) a)
      let A (a z : Bool) := Classical.choose (h a z)
      let B (a z : Bool) := Classical.choose (Classical.choose_spec (h a z))
      have t (a z : Bool) : probe w (cut s (f false) a) (k false a z) (A a z) -
          probe w (cut s (f false) a) (k false a z) (B a z) =
          charge w (cut s (f false) a) (k false a z) :=
        Classical.choose_spec (Classical.choose_spec (h a z))
      refine ⟨.play false A,.play false B,?_⟩
      rw [probe_step,probe_step]
      unfold mix
      linarith only [t true true,t true false,t false true,t false false]
    · intro e
      rw [max_eq_left e]
      let H : Ask (m+1) := .play false (fun _ _ => halt m)
      have v : probe w s (.act f k) H = bias w s (f false) := by
        simp [H,probe_step,mix,probe_halt]
      by_cases b : 0 ≤ bias w s (f false)
      · exact ⟨H,halt _,by rw [v,probe_halt,sub_zero,abs_of_nonneg b]⟩
      exact ⟨halt _,H,by rw [v,probe_halt,zero_sub,abs_of_neg (lt_of_not_ge b)]⟩

theorem edge_top {D : ℝ} (b : good w s P D) (h : World) (A : Ask n) :
    edge w h s P A ≤ 2*D*mass w s := by
  have e := b (fun q => !(h q)) A
  rw [antipode] at e
  linarith

theorem stop_lower {D : ℝ} (b : good w s P D) : charge w s P ≤ 4*D*mass w s := by
  obtain ⟨A,B,e⟩ := stop_gap w s P
  rw [← e]
  unfold probe
  linarith only [edge_top w s P b (fun _ => true) A,edge_top w s P b (fun q => !q) A,
    b (fun _ => true) B, b (fun q => !q) B]

theorem entropy_bridge {D r : ℝ} (b : good w s P D) (p : 0 < mass w s)
    (e : (n-r)*mass w s ≤ variation w s P) : n-r ≤ 4*n*D := by
  have h := mul_le_mul_of_nonneg_left (stop_lower w s P b) (Nat.cast_nonneg (α:=ℝ) n)
  apply le_of_mul_le_mul_right _ p
  linarith only [e,var_charge w s P,h]

end Transcript
end

#print axioms Transcript.mix_le
#print axioms Transcript.mix_mono_scale
#print axioms Transcript.charge_pos
#print axioms Transcript.var_charge
#print axioms Transcript.probe_step
#print axioms Transcript.probe_halt
#print axioms Transcript.stop_gap
#print axioms Transcript.edge_top
#print axioms Transcript.stop_lower
#print axioms Transcript.entropy_bridge
