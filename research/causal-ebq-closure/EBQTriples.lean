import EBQMarginal
namespace EBQ

def cohort : List Owner :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,
   .inr (false,false), .inr (false,true), .inr (true,false), .inr (true,true)]

def allHit (odd : Bool) (h : Owner) :=
  !(drift odd h .z || drift odd h .o || drift odd h .t)
def allMiss (odd : Bool) (h : Owner) :=
  drift odd h .z && drift odd h .o && drift odd h .t

theorem rot_wrong {a : Ans} (ha : a ≠ .u) : rot a ≠ a := by
  cases a <;> first | contradiction | decide

theorem whole_is_visible {v : Site → Ans} (hv : complete v = true)
    (i : Site) : v i ≠ .u := by
  have tr := of_decide_eq_true hv
  cases i
  · exact tr.1
  · exact tr.2.1
  · exact tr.2.2

theorem full_gain_hit {v : Site → Ans} (hv : complete v = true)
    (odd : Bool) (h : Owner) (i : Site) :
    phase (tripleSeal odd h true v i) = v i ↔ drift odd h i = false := by
  unfold tripleSeal; rw [peek]
  have hn := rot_wrong (whole_is_visible hv i)
  cases he : drift odd h i <;> simp [hv,hn]

theorem full_gain_all {v : Site → Ans} (hv : complete v = true)
    (odd : Bool) (h : Owner) :
    (∀ i, phase (tripleSeal odd h true v i) = v i) ↔ allHit odd h = true := by
  simp only [full_gain_hit hv,allHit,Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨fun a => ⟨⟨a .z,a .o⟩,a .t⟩,fun a i => by cases i; exact a.1.1; exact a.1.2; exact a.2⟩

theorem odd_projection :
    pop (cohort.map (allHit false)) = 7 ∧ pop (cohort.map (allHit true)) = 6 ∧
    pop (cohort.map (allMiss false)) = 0 ∧ pop (cohort.map (allMiss true)) = 1 := by
  decide

theorem singles (i : Site) :
    pop (cohort.map (fun h => !drift false h i)) = 8 := by
  cases i <;> decide

theorem pairs {i j : Site} (h : i ≠ j) :
    pop (cohort.map (fun p => (!drift false p i) && (!drift false p j))) = 7 := by
  cases i <;> cases j <;> first | contradiction | decide

/-- Any finite table with these exact marginals. n000 means all correct;
n111 means none correct. No independence or column-exchange assumption. -/
theorem sharp_interval (n000 n001 n010 n011 n100 n101 n110 n111 d : Nat)
    (n : n000+n001+n010+n011+n100+n101+n110+n111 = 10*d)
    (x : n100+n101+n110+n111 = 2*d)
    (y : n010+n011+n110+n111 = 2*d)
    (z : n001+n011+n101+n111 = 2*d)
    (xy : n110+n111 = d) (xz : n101+n111 = d) (yz : n011+n111 = d) :
    n000 + n111 = 7*d ∧ 6*d ≤ n000 ∧ n000 ≤ 7*d := by omega

end EBQ

#print axioms EBQ.rot_wrong
#print axioms EBQ.whole_is_visible
#print axioms EBQ.full_gain_hit
#print axioms EBQ.full_gain_all
#print axioms EBQ.odd_projection
#print axioms EBQ.singles
#print axioms EBQ.pairs
#print axioms EBQ.sharp_interval
