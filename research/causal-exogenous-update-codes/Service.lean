import World
namespace Reveal
open Finset
variable {J : Type} [DecidableEq J] {R : ℕ → Finset J}

/-- At step t+1 one member newly available by t+1 can be served. -/
noncomputable def serve (R : ℕ → Finset J) : ℕ → Finset J
  | 0 => ∅
  | t+1 =>
    let s := serve R t
    if h : (R (t+1) \ s).Nonempty then insert (Classical.choose h) s else s

theorem increment (R : ℕ → Finset J) (t : ℕ) :
    serve R (t+1)=serve R t ∨
    ∃ j, j∈R (t+1) \ serve R t ∧ serve R (t+1)=insert j (serve R t) := by
  rw [serve]
  by_cases h : (R (t+1) \ serve R t).Nonempty
  · right
    exact ⟨Classical.choose h,Classical.choose_spec h,by simp [h]⟩
  · left
    simp [h]

theorem safe_job (growth : ∀ t, R t⊆R (t+1)) (t : ℕ) :
    serve R t⊆R t := by
  induction t with
  | zero => simp [serve]
  | succ t ih =>
    have was := Subset.trans ih (growth t)
    rcases increment R t with same|⟨i,m,eq⟩
    · rwa [same]
    · rw [eq]
      exact insert_subset (mem_sdiff.mp m).1 was

theorem busy (R : ℕ → Finset J) (t : ℕ) :
    R (t+1)⊆serve R (t+1) ∨ (serve R (t+1)).card=(serve R t).card+1 := by
  by_cases h : (R (t+1) \ serve R t).Nonempty
  · right
    have eq : serve R (t+1)=insert (Classical.choose h) (serve R t) := by
      rw [serve];simp [h]
    rw [eq]
    exact card_insert_of_notMem (mem_sdiff.mp (Classical.choose_spec h)).2
  · left
    rw [serve]
    simpa [h] using (show R (t+1)⊆serve R t by
      by_contra no
      exact h (sdiff_nonempty.mpr no))

variable [Fintype J]

theorem service_end {T : ℕ} (enough : Fintype.card J≤T)
    (limits : ∀ t, t≤T → (univ \ R t).card≤T-t) : serve R T=univ := by
  have rate (t : ℕ) (h : t≤T) : Fintype.card J+t≤T+(serve R t).card := by
    induction t with
    | zero => omega
    | succ t ih =>
      rcases busy R t with cover|more
      · have first := card_le_card cover
        have second := limits _ h
        have total := card_sdiff_add_card_eq_card (subset_univ (R (t+1)))
        rw [card_univ] at total
        omega
      · have prev := ih (by omega)
        omega
  have full := rate T (le_refl _)
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega)

def write (f : Truth J) (jobs : Finset J) : Board J :=
  jobs.image (fun j => (j,f j))

omit [Fintype J] in
theorem one_step (R : ℕ → Finset J) (t : ℕ) (f : Truth J) :
    dist (write f (serve R t)) (write f (serve R (t+1)))≤1 := by
  rcases increment R t with same|⟨j,m,eq⟩
  · rw [same,self_dist];omega
  · have outside : (j,f j)∉write f (serve R t) := by
      simpa [write] using (mem_sdiff.mp m).2
    have step := delete_step (insert (j,f j) (write f (serve R t))) (j,f j)
    rw [erase_insert outside] at step
    rw [eq,symmetry,write,write,image_insert]
    exact step

#print axioms increment
#print axioms safe_job
#print axioms busy
#print axioms service_end
#print axioms one_step
end Reveal
