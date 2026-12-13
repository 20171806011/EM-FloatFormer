import Modal

namespace Slack
noncomputable section

inductive Bin | b1 | b2 | b3 | b4 | b5
def left : Bin → ℕ
  | .b1 => 0 | .b2 => 11 | .b3 => 33 | .b4 => 99 | .b5 => 297
def right : Bin → ℕ
  | .b1 => 11 | .b2 => 33 | .b3 => 99 | .b4 => 297 | .b5 => 500

inductive Cell
  | tag (r : Bool) (b : Bin)
  | neutral

def low : Cell → Bool → ℕ
  | .tag r b, t => if r=t then left b else 1000-right b
  | .neutral, _ => 500

def high : Cell → Bool → ℕ
  | .tag r b, t => if r=t then right b else 1000
  | .neutral, _ => 1000

abbrev Code := S → Cell
abbrev Goals := Bool → Target
def floorVec (c : Code) (r : Bool) : Vec := fun z => low (c z) r
def ceilVec (c : Code) (r : Bool) : Vec := fun z => high (c z) r
def shape (c : Code) := ∀ r : Bool, ∃ z, c z = .tag r .b1

theorem bin_exists {x : ℝ} (h0 : 0≤x) (h1 : x≤500) :
    ∃ b, (left b:ℝ)≤x ∧ x≤(right b:ℝ) ∧ (x≤11 → b=.b1) := by
  by_cases e : x≤11
  · exact ⟨.b1,by simpa [left],by simpa [right],fun _ => rfl⟩
  by_cases a : x≤33
  · exact ⟨.b2,by simpa [left] using (le_of_not_ge e),by simpa [right],fun k => (e k).elim⟩
  by_cases b : x≤99
  · exact ⟨.b3,by simpa [left] using (le_of_not_ge a),by simpa [right],fun k => (e k).elim⟩
  by_cases c : x≤297
  · exact ⟨.b4,by simpa [left] using (le_of_not_ge b),by simpa [right],fun k => (e k).elim⟩
  exact ⟨.b5,by simpa [left] using (le_of_not_ge c),by simpa [right],fun k => (e k).elim⟩

theorem cell_exists (e : Bool → ℝ) (h : ∀ r, 0≤e r ∧ e r≤1000)
    (bad : 1000 ≤ e false+e true) :
    ∃ c, ∀ r, (low c r:ℝ) ≤ e r ∧ e r ≤ (high c r:ℝ) ∧ (e r≤11 → c=.tag r .b1) := by
  by_cases a : ∃ i, e i≤500
  · obtain ⟨i,g⟩ := a
    obtain ⟨b,lo,hi,strong⟩ := bin_exists (h i).1 g
    refine ⟨.tag i b,fun r => ?_⟩
    by_cases eq : i=r
    · subst r
      simpa [low,high] using And.intro lo (And.intro hi strong)
    have other : 1000≤e i + e r := by
      cases i <;> cases r <;> first | exact (eq rfl).elim | linarith
    have bound : right b ≤ 1000 := by cases b <;> decide
    simp only [low,high,ite_eq_right eq,Nat.cast_sub bound,Nat.cast_ofNat]
    exact ⟨by linarith,(h r).2,fun u => by exfalso; linarith⟩
  · refine ⟨.neutral,fun r => ?_⟩
    have h' : ¬ e r≤500 := fun p => a ⟨r,p⟩
    simp only [low,high,Nat.cast_ofNat]
    exact ⟨by linarith,(h r).2,fun u => by exfalso; linarith⟩

variable {D : Type} [Fintype D] {μ : Model D} {o : Out} {n : ℕ} {f : Goals}

def bands (μ : Model D) (o : Out) (n : ℕ) (f : Goals) (c : Code) :=
  shape c ∧ ∀ r z, (floorVec c r z:ℝ) ≤ err μ o n (f r) z ∧ err μ o n (f r) z ≤ (ceilVec c r z:ℝ)

theorem bands_exist (bad : disagree n (f false) (f true))
    (good : ∀ r, ∃ z, err μ o n (f r) z ≤ 11) : ∃ c, bands μ o n f c := by
  choose c h using fun z => cell_exists (fun r => err μ o n (f r) z)
    (fun r => range μ o n (f r) z) (incompatible μ o z bad)
  refine ⟨c,fun r => ?_,fun r z => ⟨(h z r).1,(h z r).2.1⟩⟩
  obtain ⟨z,b⟩ := good r
  exact ⟨z,(h z r).2.2 b⟩

#print axioms bin_exists
#print axioms cell_exists
#print axioms bands_exist
end
end Slack
