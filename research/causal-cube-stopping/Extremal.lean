import Cube
noncomputable section
namespace Transcript

theorem segment_size (d b : ℕ) (e : b ≤ 2^d) : size d (segment d b)=b := by
  induction d generalizing b with
  | zero =>
    rw [pow_zero] at e
    rcases (show b=0 ∨ b=1 by omega) with u|u <;> simp [u,size,segment]
  | succ d ih =>
    change size d (segment d (low d b))+size d (segment d (high d b))=b
    rw [ih _ (low_capacity e),ih _ (high_capacity e),low_high]

theorem segment_mono (d : ℕ) {x y : ℕ} (h : x ≤ y) (z : Vertex d)
    (p : segment d x z=true) : segment d y z=true := by
  induction d generalizing x y with
  | zero =>
    simp [segment] at p ⊢
    omega
  | succ d ih =>
    change Bool × Vertex d at z
    obtain ⟨a,v⟩ := z
    cases a
    · exact ih (low_monotone d h) v p
    exact ih (high_monotone d h) v p

theorem unite_left (d : ℕ) {x y : ℕ} (h : y ≤ x) :
    unite (segment d x) (segment d y)=segment d x := by
  funext v
  change (segment d x v || segment d y v) = segment d x v
  cases b : segment d y v
  · simp
  simp [segment_mono d h v b]

theorem unite_right (d : ℕ) {x y : ℕ} (h : x ≤ y) :
    unite (segment d x) (segment d y)=segment d y := by
  funext v
  change (segment d x v || segment d y v) = segment d y v
  cases b : segment d x v
  · simp
  simp [segment_mono d h v b]

-- The nested extremizer is closed under taking closed one-neighbourhoods.
theorem segment_ball (d b : ℕ) : ball d (segment d b)=segment d (near d b) := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    have L : unite (ball d (segment d (low d b))) (segment d (high d b))=
        segment d (low d (near (d+1) b)) := by
      rw [ih,(transposed_threshold d b).1]
      exact unite_left d ((low_large d b).trans (near_large _ _))
    have R : unite (ball d (segment d (high d b))) (segment d (low d b))=
        segment d (high d (near (d+1) b)) := by
      rw [ih,(transposed_threshold d b).2]
      exact unite_right d (threshold d b)
    funext v
    change Bool × Vertex d at v
    obtain ⟨a,w⟩ := v
    cases a
    · exact congrFun L w
    exact congrFun R w

theorem segment_optimal (d b : ℕ) (e : b ≤ 2^d) :
    size d (segment d b)=b ∧ size d (ball d (segment d b))=near d b ∧
    ∀ S : Family d, size d S=b → size d (ball d (segment d b)) ≤ size d (ball d S) := by
  have h : near d b ≤ 2^d := (near_mono d e).trans_eq (near_full _)
  have j : size d (ball d (segment d b))=near d b := by
    rw [segment_ball,segment_size _ _ h]
  refine ⟨segment_size _ _ e,j,fun S v => ?_⟩
  rw [j,← v]
  exact cube_lower d S

theorem inverse_geometric (d a b : ℕ) (e : b ≤ 2^d) :
    ibill (d+1) (a+b)+2*b ≤ a+b ↔
      ∃ S : Family d, size d S=b ∧ size d (ball d S) ≤ a := by
  rw [inverse_pair]
  constructor
  · intro h
    obtain ⟨x,y,_⟩ := segment_optimal d b e
    exact ⟨segment d b,x,y.le.trans h⟩
  rintro ⟨S,v,h⟩
  rw [← v]
  exact (cube_lower d S).trans h

theorem inverse_minimum (d b : ℕ) (e : b ≤ 2^d) :
    (∃ S : Family d, size d S=b ∧
      ibill (d+1) (size d (ball d S)+b)+2*b ≤ size d (ball d S)+b) ∧
    (∀ a, ibill (d+1) (a+b)+2*b ≤ a+b ↔ near d b ≤ a) := by
  refine ⟨⟨segment d b,segment_size d b e,?_⟩,fun a => inverse_pair d a b⟩
  rw [inverse_pair]
  exact (segment_optimal d b e).2.1.ge

end Transcript
end

#print axioms Transcript.segment_size
#print axioms Transcript.segment_mono
#print axioms Transcript.unite_left
#print axioms Transcript.unite_right
#print axioms Transcript.segment_ball
#print axioms Transcript.segment_optimal
#print axioms Transcript.inverse_geometric
#print axioms Transcript.inverse_minimum
