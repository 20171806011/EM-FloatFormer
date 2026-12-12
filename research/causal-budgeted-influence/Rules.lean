import Mixed
noncomputable section
namespace Tilt

variable {n r s : ℕ} {u : ℝ}

def Allowed (r s : ℕ) (act : Bool) (P Q : Rule n) :=
  if act then 0<s ∧ legal r (s-1) P ∧ legal r (s-1) Q else legal r s P

theorem after_upper (a : 0 ≤ u) (b : u ≤ 1) (L R : Event n) (go : Bool) (P Q : Rule n)
    (e : Allowed r s go P Q)
    (l : ∀ k j Z, legal k j Z → run u L Z ≤ value u k j L)
    (h : ∀ k j Z, legal k j Z → run u R Z ≤ value u k j R) :
    trial u go (run u L P) (run u R Q) ≤
      after u s (value u r s L) (value u r (s-1) L) (value u r (s-1) R) := by
  cases go
  · exact (l _ _ _ e).trans after_keep
  change 0<s ∧ legal r (s-1) P ∧ legal r (s-1) Q at e
  exact (aim_mono a b (h _ _ _ e.2.2) (l _ _ _ e.2.1)).trans (after_go e.1)

theorem run_upper (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) (r s : ℕ) (P : Rule n)
    (e : legal r s P) : run u A P ≤ value u r s A := by
  induction A generalizing r s with
  | leaf z => cases P; exact le_rfl
  | split L R l h =>
    cases P with
    | pre z U V =>
      rw [legal] at e
      have m := l _ _ _ e.2.1
      have j := h _ _ _ e.2.2
      have w := pre_bound u r s L R e.1
      cases z
      · exact (aim_mono (by linarith) (by linarith) m j).trans ((le_max_left _ _).trans w)
      exact (aim_mono (by linarith) (by linarith) j m).trans ((le_max_right _ _).trans w)
    | see act X Y =>
      rw [legal] at e
      rw [run,value]
      exact (avg_mono
        (after_upper a b L R (act false) _ _ (e false) l h)
        (after_upper a b R L (act true) _ _ (e true) h l)).trans pre_pass

def Hit (u : ℝ) (r s : ℕ) (A : Event n) :=
  ∃ P : Rule n, legal r s P ∧ run u A P=value u r s A

theorem after_reach (u : ℝ) (r s : ℕ) (L R : Event n)
    (l : ∀ i j, Hit u i j L) (h : ∀ i j, Hit u i j R) :
    ∃ go P Q, Allowed r s go P Q ∧ trial u go (run u L P) (run u R Q)=
      after u s (value u r s L) (value u r (s-1) L) (value u r (s-1) R) := by
  obtain ⟨A,e,f⟩ := l r s
  unfold after
  split
  · rename_i a
    rcases le_total (value u r s L) (aim u (value u r (s-1) R) (value u r (s-1) L)) with g|g
    · obtain ⟨P,m,i⟩ := l r (s-1)
      obtain ⟨Q,z,j⟩ := h r (s-1)
      exact ⟨true,P,Q,by simp [Allowed,a,m,z],by rw [max_eq_right g]; simp [trial,i,j]⟩
    exact ⟨false,A,A,e,by rw [max_eq_left g]; exact f⟩
  exact ⟨false,A,A,e,f⟩

theorem see_reach (u : ℝ) (r s : ℕ) (L R : Event n)
    (l : ∀ i j, Hit u i j L) (h : ∀ i j, Hit u i j R) :
    ∃ P, legal r s P ∧ run u (.split L R) P=
      avg (after u s (value u r s L) (value u r (s-1) L) (value u r (s-1) R))
          (after u s (value u r s R) (value u r (s-1) R) (value u r (s-1) L)) := by
  obtain ⟨x,P,Q,e,a⟩ := after_reach u r s L R l h
  obtain ⟨y,U,V,f,b⟩ := after_reach u r s R L h l
  refine ⟨.see (fun z => if z then y else x) (fun z => if z then U else P)
    (fun z => if z then V else Q),?_,?_⟩
  · rw [legal]
    intro z
    cases z
    · exact e
    exact f
  exact congrArg₂ avg a b

theorem reaches (u : ℝ) (A : Event n) (r s : ℕ) : Hit u r s A := by
  induction A generalizing r s with
  | leaf z => exact ⟨.done,trivial,rfl⟩
  | split L R l h =>
    obtain ⟨Z,e,g⟩ := see_reach u r s L R l h
    unfold Hit
    rw [value,choosePre,← g]
    split
    · rename_i a
      let p := (1+u)/2
      let x := value u (r-1) s L
      let y := value u (r-1) s R
      rcases le_total (max (aim p x y) (aim p y x)) (run u (.split L R) Z) with b|b
      · exact ⟨Z,e,(max_eq_left b).symm⟩
      rw [max_eq_right b]
      obtain ⟨P,c,v⟩ := l (r-1) s
      obtain ⟨Q,d,w⟩ := h (r-1) s
      rcases le_total (aim p x y) (aim p y x) with f|f
      · exact ⟨.pre true P Q,by rw [legal]; exact ⟨a,c,d⟩,
          by rw [run,v,w,max_eq_right f]⟩
      exact ⟨.pre false P Q,by rw [legal]; exact ⟨a,c,d⟩,
        by rw [run,v,w,max_eq_left f]⟩
    exact ⟨Z,e,rfl⟩

theorem mixed_exact (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) (r s : ℕ) (v : ℝ) :
    v ≤ value u r s A ↔ ∃ P, legal r s P ∧ v ≤ run u A P := by
  constructor
  · intro h
    obtain ⟨P,e,f⟩ := reaches u A r s
    exact ⟨P,e,h.trans_eq f.symm⟩
  rintro ⟨P,e,f⟩
  exact f.trans (run_upper a b A _ _ P e)

end Tilt
end

#print axioms Tilt.after_upper
#print axioms Tilt.run_upper
#print axioms Tilt.after_reach
#print axioms Tilt.see_reach
#print axioms Tilt.reaches
#print axioms Tilt.mixed_exact
