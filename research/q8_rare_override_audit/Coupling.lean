import Quota

namespace Q8RareAudit
noncomputable section

structure PairLaw where
  both : ℝ
  onlyA : ℝ
  onlyB : ℝ
  neither : ℝ

def PairLaw.admissible (t : PairLaw) : Prop :=
    0≤t.both ∧ 0≤t.onlyA ∧ 0≤t.onlyB ∧ 0≤t.neither ∧ t.both+t.onlyA+t.onlyB+t.neither=1
def margA (t : PairLaw) : ℝ := t.both+t.onlyA
def margB (t : PairLaw) : ℝ := t.both+t.onlyB
def pairFill (a b c : ℝ) : PairLaw := ⟨c,a-c,b-c,1-a-b+c⟩

theorem feasible_pair_intersection (a b c : ℝ) :
    (∃ t : PairLaw, t.admissible ∧ margA t=a ∧ margB t=b ∧ t.both=c) ↔
      max 0 (a+b-1)≤c ∧ c≤min a b := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨t,ht,A,B,E⟩
    obtain ⟨h0,h1,h2,h3,h4⟩ := ht
    unfold margA at A
    unfold margB at B
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨c0,c1⟩,⟨ca,cb⟩⟩
    refine ⟨pairFill a b c,⟨c0,by dsimp [pairFill]; linarith,by dsimp [pairFill]; linarith,
      by dsimp [pairFill]; linarith,by dsimp [pairFill]; ring⟩,?_,?_,rfl⟩
    · unfold margA pairFill; dsimp; ring
    · unfold margB pairFill; dsimp; ring

theorem gain_not_joint (t : PairLaw) : margA t-margB t=t.onlyA-t.onlyB := by
  unfold margA margB
  ring

theorem onlyA_same_marginals_sharp (a b x : ℝ) :
    (∃ t : PairLaw, t.admissible ∧ margA t=a ∧ margB t=b ∧ t.onlyA=x) ↔
      max 0 (a-b)≤x ∧ x≤min a (1-b) := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨t,ht,A,B,E⟩
    obtain ⟨h0,h1,h2,h3,h4⟩ := ht
    unfold margA at A
    unfold margB at B
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨x0,x1⟩,⟨xa,xb⟩⟩
    have H : max 0 (a+b-1)≤a-x ∧ a-x≤min a b := by
      rw [max_le_iff,le_min_iff]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    obtain ⟨t,ht,A,B,E⟩ := (feasible_pair_intersection a b (a-x)).mpr H
    refine ⟨t,ht,A,B,?_⟩
    unfold margA at A
    linarith

theorem paired_saturation_witness :
    ∃ U V : PairLaw, U.admissible ∧ V.admissible ∧
      margA U=3/4 ∧ margA V=3/4 ∧ margB U=1/2 ∧ margB V=1/2 ∧
      U.onlyA=1/4 ∧ V.onlyA=1/2 := by
  refine ⟨⟨1/2,1/4,0,1/4⟩,⟨1/4,1/2,1/4,0⟩,?_⟩
  norm_num [PairLaw.admissible,margA,margB]

#print axioms feasible_pair_intersection
#print axioms gain_not_joint
#print axioms onlyA_same_marginals_sharp
#print axioms paired_saturation_witness
end
end Q8RareAudit
