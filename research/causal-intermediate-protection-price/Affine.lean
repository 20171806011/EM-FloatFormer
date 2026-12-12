import Service
import Balance
namespace Guard
open Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {e T h : ℕ} {P : Policy I J} {f : Map I J}

def openJobs (P : Policy I J) (f : Map I J) (e t : ℕ) :=
  holds f e (P.reads (stress e (base I)) t)

theorem increasing (ok : Works e T f P) (t : ℕ) :
    openJobs P f e t ⊆ openJobs P f e (t+1) := by
  intro j h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro z m
  apply (mem_filter.mp h).2 z
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i l
  exact (mem_filter.mp m).2 i (l.trans_le (ok.grows _ _ _ (Nat.le_succ t) i))

theorem capacity (lin : Affine f) (ok : Works e T f P) (t : ℕ) (lim : t≤T) :
    (univ \ openJobs P f e t).card ≤ T-t := by
  let u := stress e (base I)
  apply many_writes lin (P.board u t)
  intro z h
  have agree : P.board u t=P.board (stress e z) t :=
    same_now ok (base I) z t (fun i l => ((mem_filter.mp h).2 i l).symm)
  rw [agree]
  exact reach ok (stress_ok e z) _ lim

noncomputable def shield (P : Policy I J) (f : Map I J) (e : ℕ) : Policy I J where
  reads _ := P.reads (stress e (base I))
  board u t := write (f (vote e u)) (serve (openJobs P f e) t)

theorem endpoint_to_safe (lin : Affine f) (ok : Works e T f P) :
    Works e T f (shield P f e) ∧ Protect e T 0 f (shield P f e) := by
  let R := openJobs P f e
  have cap : Fintype.card J≤T := by
    have g := already ok (stress e (base I)) T (le_refl _)
    rw [ok.finish _ _ (stress_ok e (base I)),total_bits] at g
    exact g
  have done : serve R T=univ := service_end cap (capacity lin ok)
  constructor
  · constructor
    · exact fun _ => ok.polls _
    · exact fun _ => ok.grows _
    · intro u v t agree
      refine ⟨rfl,?_⟩
      apply image_congr
      intro j h
      have active : j∈R t := safe_job (increasing ok) t h
      have eq : f (vote e u) j=f (vote e v) j := by
        apply determinate lin active
        intro i m
        exact early_vote (fun r l => agree i r (lt_of_lt_of_le l m))
      exact Prod.ext rfl eq
    · intro u
      simp [shield,serve,write]
    · exact fun u t _ => one_step _ _ _
    · intro z u good
      change write (f (vote e u)) (serve R T)=ideal (f z)
      rw [done,vote_correct good]
      rfl
  · intro z u good t _
    change (write (f (vote e u)) (serve R t) \ ideal (f z)).card≤0
    rw [vote_correct good]
    have sub : write (f z) (serve R t) ⊆ ideal (f z) :=
      image_subset_image (subset_univ _)
    simp [sdiff_eq_empty_iff_subset.mpr sub]

theorem affine_same (lin : Affine f) :
    Can e T h f ↔ ∃ P, Works e T f P := by
  constructor
  · rintro ⟨P,ok,_⟩
    exact ⟨P,ok⟩
  · rintro ⟨P,ok⟩
    obtain ⟨works,safe⟩ := endpoint_to_safe lin ok
    exact ⟨_,works,fun z u good t l => (safe z u good t l).trans (Nat.zero_le _)⟩

theorem fixed_reads (lin : Affine f) (ok : Works e T f P) :
    ∃ Q, Works e T f Q ∧ Protect e T 0 f Q ∧
      ∀ u v : Tape I, Q.reads u=Q.reads v := by
  obtain ⟨works,safe⟩ := endpoint_to_safe lin ok
  exact ⟨_,works,safe,fun _ _ => rfl⟩

theorem not_affine {s : ℕ} (pos : 0<s) : ¬Affine (world s) := by
  intro h
  have bad := h (reveal (false,true)) (reveal (true,false)) ((false,false),⟨0,pos⟩)
  exact Bool.false_ne_true bad

#print axioms increasing
#print axioms capacity
#print axioms endpoint_to_safe
#print axioms affine_same
#print axioms fixed_reads
#print axioms not_affine
end Guard
