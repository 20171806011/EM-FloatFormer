import Broadcast
namespace Weave
open TapeGap Dimension
noncomputable section
variable {U V R : Type} {d j m g n T a w : ℕ} {F : Word → Bool}

def succeeds (d T : ℕ) (F : Word → Bool) (table : R → Rule V) (s : V) (o : V → Bool)
    (t : List R) := Solves d T F (fun w => o (trace table s t w))

def event (e : Core U m F) (d T : ℕ) :=
  succeeds d T F (alarm e.D e.A) (some (seed (d:=d) e)) (test e.out)

theorem guard_mass (e : Core U m F) (safe : Guard e g) (d n : ℕ) (μ : Law Bool) :
    (1-μ.p false^(g*d))*μ.p false^(n*d) ≤
      mass μ ((m+g+n)*d) (event e d (m+g+n)) := by
  unfold mass
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc,combine,←constant μ (m*d)
    ((1-μ.p false^(g*d))*μ.p false^(n*d))]
  apply Dimension.mono
  intro a la
  rw [combine,←any_seen,←none_seen,←prod]
  apply Dimension.mono
  intro b lb
  apply Dimension.mono
  intro c lc
  rw [←List.append_assoc]
  by_cases q : true∈b ∧ true∉c
  · have win : event e d (m+g+n) ((a++b)++c) := shared_win e safe a b c la lb lc q.1 q.2
    rw [yes win];unfold bit; split_ifs ; norm_num
  · unfold bit; split_ifs <;> norm_num

theorem high (e : Core U m F) (safe : Guard e g) (pos : 0<d) (tail : 0<n)
    (span : n*760≤g) :
    ∃ p : ℝ, ∃ lo : 0≤p, ∃ hi : p≤1,
    99/100 < mass (law p lo hi) ((m+g+n)*d) (event e d (m+g+n)) := by
  have q : n*d*760≤g*d := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right d span
  obtain ⟨p,lo,hi,s⟩ := risk_760 (Nat.mul_pos tail pos) q
  exact ⟨p,lo,hi,lt_of_lt_of_le s (guard_mass e safe d n (law p lo hi))⟩

/-- Cost in names; every stored label, including startup and the reject, is charged. -/
def Det (d T : ℕ) (F : Word → Bool) (w : ℕ) :=
  ∃ V : Type, ∃ _ : Fintype V, ∃ D : Rule V, ∃ s : V, ∃ o : V → Bool,
    Fintype.card V≤w ∧ Solves d T F (fun x => o (walk D s x))

def Iid (d T : ℕ) (F : Word → Bool) (w : ℕ) :=
  ∃ V : Type, ∃ _ : Fintype V, ∃ R : Type, ∃ _ : Fintype R, ∃ μ : Law R,
    ∃ D : R → Rule V, ∃ s : V, ∃ o : V → Bool,
    Fintype.card V≤w ∧ 99/100 < mass μ (T*d) (succeeds d T F D s o)

theorem exact_floor [Fintype U] (pos : 0<d) (full : Full U j n F)
    (p : Det d (j+n) F w) : (Fintype.card U)^d+1≤w := by
  obtain ⟨V,_,D,s,o,l,q⟩ := p
  exact (exact_lower pos full (D:=D) (s:=s) (o:=o) q).trans l

theorem fresh_floor [Fintype U] (pos : 0<d) (full : Full U j n F)
    (p : Iid d (j+n) F w) : (Fintype.card U)^d+1≤w := by
  obtain ⟨V,_,R,_,μ,D,s,o,l,q⟩ := p
  obtain ⟨t,len,hit⟩ := Dimension.positive (lt_trans (by norm_num : (0:ℝ)<99/100) q)
  exact (tape_lower pos full (table:=D) (s:=s) (o:=o) len hit).trans l

theorem exact_roof [Fintype U] (e : Core U m F) (pos : 0<d) (mp : 0<m)
    (len : m≤T) (budget : (Fintype.card U)^d+2^(m*d)≤w) : Det d T F w := by
  exact ⟨Install (m*d) (Store U d),inferInstance,built e d,initial (Nat.mul_pos mp pos),
    report (test e.out),by rw [installed]; exact budget,deterministic e pos mp len⟩

theorem fresh_roof [Fintype U] (e : Core U m F) (safe : Guard e g) (pos : 0<d)
    (tail : 0<n) (span : n*760≤g) (budget : (Fintype.card U)^d+1≤w) :
    Iid d (m+g+n) F w := by
  obtain ⟨p,lo,hi,q⟩ := high e safe pos tail span
  exact ⟨Store U d,inferInstance,Bool,inferInstance,law p lo hi,alarm e.D e.A,
    some (seed e),test e.out,by rw [store_size]; exact budget,q⟩

#print axioms guard_mass
#print axioms high
#print axioms exact_floor
#print axioms fresh_floor
#print axioms exact_roof
#print axioms fresh_roof
end
end Weave
