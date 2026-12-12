import Fork
namespace Reveal
open Finset
variable {O : Type} {n b : ℕ} {C : Book (Rows n)}

theorem three_codes {u v w : O} (uv : u≠v) (uw : u≠w) (vw : v≠w) (n : ℕ) :
    ∃ tag : Bool → O, Function.Injective tag ∧
    ∃ code : Truth (Rows n) → O, Names (fork n) code := by
  refine ⟨fun i => if i then u else v,?_,fun x =>
    if x none then v else if x (some none) then w else u,?_⟩
  · rintro (_|_) (_|_) h <;> simp [uv,uv.symm] at h ⊢
  · intro a m c p e
    simp only [fork,trio,mem_insert,mem_singleton] at m p
    rcases m with rfl|rfl|rfl <;> rcases p with rfl|rfl|rfl <;>
      simp [forkA,forkB,forkC,uv,uw,vw,uv.symm,uw.symm,vw.symm] at e ⊢

theorem fork_unsplit (pos : 0<b) (miss : ¬ b ∣ n+2) : FreeB (fork n) b O := by
  apply cuts_safe pos (fork_live n)
  intro S sub live Q r cost
  by_contra no
  exact miss ⟨r,bad_cut sub live cost no⟩

theorem broad_gap (pos : 0<b) (rich : ¬Paired O) (sub : fork n⊆C)
    (mult : b ∣ n+2) : ¬FreeB C b O := by
  unfold Paired at rich
  push Not at rich
  obtain ⟨u,v,w,uv,uw,vw⟩ := rich
  obtain ⟨tag,inj,code,names⟩ := three_codes uv uw vw n
  obtain ⟨r,eq⟩ := mult
  intro ok
  have okq : Fits (fork n) (guess n) (b*r) := eq ▸ guess_fits n
  have lim := cuts_local pos inj names sub (fork_live n) ok (guess n) r okq
  rw [fork_width] at lim
  omega

theorem broad_law (pos : 0<b) (rich : ¬Paired O) :
    FreeB (fork n) b O ↔ ¬ b ∣ n+2 := by
  exact ⟨fun ok mult => broad_gap pos rich (Subset.refl _) mult ok,
    fun h => fork_unsplit pos h⟩

theorem broad_one_two_three :
    ¬ FreeB (fork 1) 1 (Fin 3) ∧ FreeB (fork 1) 2 (Fin 3) ∧ ¬ FreeB (fork 1) 3 (Fin 3) := by
  have h : ¬Paired (Fin 3) := by unfold Paired;decide
  rw [broad_law (by decide) h,broad_law (by decide) h,broad_law (by decide) h]
  decide

theorem first_broad (large : 2≤b) (rich : ¬Paired O) :
    (∀ (J : Type) [Fintype J] [DecidableEq J] (S : Book J), S.Nonempty →
      width S≤b → FreeB S b O) ∧
    (∀ C : Book (Rows (b-2)), fork (b-2)⊆C → ¬FreeB C b O) ∧
    width (fork (b-2))=b+1 := by
  refine ⟨fun _ _ _ _ live h => small_all (by omega) live h,?_,by rw [fork_width];omega⟩
  intro H sub
  apply broad_gap (by omega) rich sub
  rw [show b-2+2=b by omega]

#print axioms three_codes
#print axioms fork_unsplit
#print axioms broad_gap
#print axioms broad_law
#print axioms broad_one_two_three
#print axioms first_broad
end Reveal
