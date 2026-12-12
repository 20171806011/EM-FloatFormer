import LocalPaths
namespace Reveal
open Finset
variable {k T : ℕ}

/-- All locally allowed boards after tick 3k, with both budgets enforced. -/
def frontier (k T : ℕ) (s : Bool) (Q : Board (Rows k)) :=
  Q.card≤3*k ∧ ∀ e : Case k, e.major=s → dist Q (ideal (direction e))≤T-3*k

theorem frontier_iff (pos : 0<k) (T : ℕ) (s : Bool) :
    LocalCheck k (3*k) T (cleanCase k s) ↔ ∃ Q, frontier k T s Q := by
  constructor
  · rintro ⟨Q,g,h⟩
    exact ⟨Q,by simpa [dist] using g,fun e m => h e (same_group m.symm)⟩
  rintro ⟨Q,g,h⟩
  exact ⟨Q,by simpa [dist] using g,fun e m => h e (got_major m (by omega)).symm⟩

def straight (k : ℕ) (s c : Bool) : Case k := ⟨s,c,∅,by simp⟩

theorem frontier_residual {s : Bool} {Q : Board (Rows k)}
    (ok : frontier k T s Q) (tight : T≤11*k) (c : Bool) :
    dist Q (ideal (direction (straight k s c)))+2*k≤T-3*k := by
  by_cases g : k≤(guesses Q s).card
  · obtain ⟨E,sub,n⟩ := exists_subset_card_eq g
    have a := ok.2 ⟨s,c,E,n.le⟩ rfl
    simp only [bill,straight,target_errors Q s sub,n] at a ⊢
    omega
  obtain ⟨d,h⟩ := adverse_aux Q
  have a := ok.2 ⟨s,d,guesses Q s,by omega⟩ rfl
  rw [bill] at a
  have m := no_gain Q s
  change mainBill Q s (guesses Q s)+auxBill Q d≤T-3*k at a
  omega

theorem frontier_floor {s : Bool} {Q : Board (Rows k)} (ok : frontier k T s Q) :
    10*k+1≤T := by
  by_cases g : T≤11*k
  · have x := accounting Q (ideal (direction (straight k s s)))
    rw [size,row_size] at x
    have y := frontier_residual ok g s
    have z := ok.1
    omega
  omega

theorem frontier_exact (pos : 0<k) (s : Bool) (Q : Board (Rows k)) :
    frontier k (10*k+1) s Q ↔ Q.card=3*k ∧ Q⊆leftLit k s := by
  constructor
  · intro ok
    have fit (c : Bool) :
        Q.card=3*k ∧ Q⊆ideal (direction (straight k s c)) := by
      have x := accounting Q (ideal (direction (straight k s c)))
      rw [size,row_size] at x
      have y := frontier_residual ok (by omega) c
      have z := ok.1
      refine ⟨by omega,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ?_)⟩
      omega
    refine ⟨(fit s).1,?_⟩
    rintro ⟨j,b⟩ m
    have x := (belongs _ _ _).mp ((fit true).2 m)
    have y := (belongs _ _ _).mp ((fit false).2 m)
    cases j with
    | inl j =>
      have h : s=b := by simpa [straight,direction] using x
      exact mem_image.mpr ⟨j,mem_univ _,by simp [h]⟩
    | inr j => simp [straight,direction] at x y; simp_all
  rintro ⟨n,g⟩
  refine ⟨n.le,?_⟩
  intro e m
  have sub : Q⊆ideal (optimistic e) := by
    intro p h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (g h)
    exact (belongs _ _ _).mpr m
  have a := (rise Q _ _ sub).trans (errors_only e)
  have c := accounting Q (ideal (direction e))
  rw [size,row_size,n] at c
  omega

theorem frontier_separation {A B : Board (Rows k)}
    (a : frontier k T true A) (b : frontier k T false B) (tight : T≤11*k) :
    4*k+2*(11*k+1-T)≤dist A B := by
  let X := ideal (direction (straight k true true))
  let Y := ideal (direction (straight k false false))
  have apart : dist X Y=2*(8*k+1) := by
    have apart' : diff (direction (straight k true true)) (direction (straight k false false))
        =univ := by
      ext j
      cases j <;> simp [in_diff,straight,direction]
    unfold X Y
    rw [doubled,apart',card_univ,row_size]
  have h : dist A X+2*k≤T-3*k := frontier_residual a tight true
  have l : dist B Y+2*k≤T-3*k := frontier_residual b tight false
  have p := triangle X A Y
  rw [symmetry X A] at p
  have q := triangle A B Y
  omega

theorem two_references (s : Bool) (Q : Board (Rows k)) (tight : T≤11*k) :
    frontier k T s Q ↔ Q.card≤3*k ∧ ∀ c,
      dist Q (ideal (direction (straight k s c)))+2*k≤T-3*k := by
  refine ⟨fun h => ⟨h.1,frontier_residual h tight⟩,?_⟩
  rintro ⟨small,r⟩
  refine ⟨small,?_⟩
  intro e m
  subst s
  have eq : direction (straight k e.major e.spare)=optimistic e := by
    funext j
    cases j <;> simp [direction,straight,optimistic]
  have y := r e.spare
  rw [eq] at y
  have z := errors_only e
  rw [missed] at z
  have g := triangle Q (ideal (optimistic e)) (ideal (direction e))
  rw [doubled] at g
  omega

theorem small_frontier (early : 10*k+1≤T) (tight : T≤11*k) (s : Bool) :
    ∃ Q, frontier k T s Q ∧ Q.card=2*k+(11*k+1-T) := by
  obtain ⟨Q,sub,n⟩ := exists_subset_card_eq
    (show 2*k+(11*k+1-T)≤(leftLit k s).card by rw [left_size];omega)
  refine ⟨Q,(two_references s Q tight).mpr ⟨by omega,?_⟩,n⟩
  intro c
  have h : Q⊆ideal (direction (straight k s c)) := by
    intro p l
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub l)
    simp [belongs,direction,straight]
  have a := accounting Q (ideal (direction (straight k s c)))
  rw [size,row_size,sdiff_eq_empty_iff_subset.mpr h,card_empty,n] at a
  omega

theorem closest_frontiers (early : 10*k+1≤T) (tight : T≤11*k) :
    ∃ A B, frontier k T true A ∧ frontier k T false B ∧
      dist A B=4*k+2*(11*k+1-T) := by
  obtain ⟨A,a,x⟩ := small_frontier early tight true
  obtain ⟨B,b,y⟩ := small_frontier early tight false
  have lo := frontier_separation a b tight
  have hi := triangle A ∅ B
  simp [dist,x,y] at hi
  refine ⟨A,B,a,b,?_⟩
  unfold dist at lo ⊢
  omega

theorem frontier_zero (time : 11*k+1≤T) (s : Bool) : frontier k T s ∅ := by
  refine ⟨by simp,?_⟩
  intro e _
  simp only [dist,empty_sdiff,card_empty,sdiff_empty,zero_add,size,row_size]
  omega

/-- Even if the continuation after 3k is checked only locally, exactly
this much motion is necessary from one earlier, common plate. -/
theorem bridge_iff (early : 10*k+1≤T) (tight : T≤11*k) (L : ℕ) :
    (∃ Q : Board (Rows k), Q.card≤k ∧
      ∀ s, ∃ A, frontier k T s A ∧ dist Q A≤L) ↔ 2*k+(11*k+1-T)≤L := by
  constructor
  · rintro ⟨Q,_,cover⟩
    obtain ⟨A,a,x⟩ := cover true
    obtain ⟨B,b,y⟩ := cover false
    have lo := frontier_separation a b tight
    have hi := triangle A Q B
    rw [symmetry A Q] at hi
    omega
  intro room
  refine ⟨∅,by simp,?_⟩
  intro s
  obtain ⟨Q,ok,n⟩ := small_frontier early tight s
  exact ⟨Q,ok,by simpa [dist,n] using room⟩

theorem exact_local (pos : 0<k) :
    (∀ e t, t≤T → LocalCheck k t T e) ↔ 10*k+1≤T := by
  constructor
  · intro all
    let e := cleanCase k true
    obtain ⟨Q,g,h⟩ := all e 0 (by omega)
    have a := triangle ∅ Q (ideal (direction e))
    have w := h e (fun _ _ => rfl)
    simp only [dist,empty_sdiff,card_empty,sdiff_empty,zero_add,size,row_size] at a g w
    obtain ⟨A,ok⟩ := (frontier_iff pos T true).mp (all e (3*k) (by omega))
    exact frontier_floor ok
  intro le e t _
  by_cases early : t≤10*k+1
  · obtain ⟨Q,g,h⟩ := every_prefix pos e early
    exact ⟨Q,g,fun f s => (h f s).trans (Nat.sub_le_sub_right le _)⟩
  refine ⟨ideal (direction e),?_,?_⟩
  · simp only [dist,empty_sdiff,card_empty,sdiff_empty,zero_add,size,row_size]
    omega
  intro f s
  rw [←got_all pos s (by omega),self_dist]
  omega

#print axioms frontier_iff
#print axioms frontier_residual
#print axioms frontier_floor
#print axioms frontier_exact
#print axioms frontier_separation
#print axioms two_references
#print axioms small_frontier
#print axioms closest_frontiers
#print axioms frontier_zero
#print axioms bridge_iff
#print axioms exact_local
end Reveal
