import CarrySpike

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {ε : ℝ} {c : I → ℝ} {z : I}

abbrev Tasks (z : I) := {x : I // x ≠ z}

def Levels (c : I → ℝ) := univ.image c
def Near (q : Law I) (ε : ℝ) (p : Law I) := tv (⟨p,q⟩ : Pair I) ≤ ε

structure Ladder (z : I) (c : I → ℝ) (ε : ℝ) (q : Tasks z → Law I) : Prop where
  sorted : Monotone c
  top : ∀ i, i ≤ z
  high : ∀ t : Tasks z, c t.1 < c z
  eps : 0 < ε
  full : ∀ t i, 0 < (q t).p i
  mass : ∀ t, Heavy (q t) {t.1} ε
  spike : ∀ t, 1/2 + ε < (q t).p t.1

variable {q : Tasks z → Law I}

def Announced (q : Tasks z → Law I) (c : I → ℝ) (ε : ℝ)
    (M : Type) [Fintype M] :=
  LateReader q (fun _ => c) (fun _ => 0) (fun t => Near (q t) ε) M

def Unannounced (q : Tasks z → Law I) (c : I → ℝ) (ε : ℝ)
    (M : Type) [Fintype M] :=
  ∃ (F : Channel I M) (G : Channel M I), Safe c 0 F G ∧
    ∀ t, Near (q t) ε (outputLaw (q t) F G)

theorem early_level (a : Ladder z c ε q) (t : Tasks z) :
    Feasible (q t) c 0 (Near (q t) ε) M ↔ 2 ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,G,s,v⟩
    obtain ⟨h,u⟩ := threshold_names F (q t)
    obtain ⟨m,d⟩ := price_hit a.sorted u s v ((a.mass t).1 t.1 (mem_singleton_self _))
    obtain ⟨l,j⟩ := positive_member (F z)
    have r : h l = z := le_antisymm (a.top _) (u _ _ j).1
    have k : m ≠ l := fun eq => (a.high t).ne (by rw [eq,r] at d; exact d.symm)
    simpa [card_pair k] using card_le_univ ({m,l} : Finset M)
  · intro k
    have v : ∀ i, i ∈ ({t.1,z} : Finset I) ↔ i = z ∨ ∃ _ : Unit, i ∈ ({t.1} : Finset I) := by
      intro i
      simp [or_comm]
    obtain ⟨f,d,g,r⟩ := prescribed_upper (q := fun _ : Unit => q t) (M := M)
      (S := fun _ => {t.1}) a.sorted a.top v (fun _ => a.mass t) (by rw [card_pair t.2]; exact k)
    exact ⟨pureLaw ∘ f,pureLaw ∘ d,g,r ()⟩

theorem late_levels [Nonempty (Tasks z)] (a : Ladder z c ε q) :
    Announced q c ε M ↔ (Levels c).card ≤ Fintype.card M := by
  constructor
  · rintro ⟨F,G,r⟩
    obtain ⟨t₀⟩ := (inferInstance : Nonempty (Tasks z))
    obtain ⟨h,u⟩ := threshold_names F (q t₀)
    have k : Levels c ⊆ univ.image (c ∘ h) := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      by_cases e : i = z
      · subst i
        obtain ⟨m,l⟩ := positive_member (F z)
        have d := le_antisymm (a.top _) (u _ _ l).1
        exact mem_image.mpr ⟨m,mem_univ _,congrArg c d⟩
      · let t : Tasks z := ⟨i,e⟩
        obtain ⟨m,d⟩ := price_hit a.sorted u (r t).1 (r t).2
          ((a.mass t).1 _ (mem_singleton_self _))
        exact mem_image.mpr ⟨m,mem_univ _,d⟩
    exact (card_le_card k).trans (card_image_le.trans_eq card_univ)
  · intro k
    rw [← Fintype.card_coe] at k
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le k
    let f : I → M := fun i => e ⟨c i,mem_image_of_mem _ (mem_univ i)⟩
    let F : Channel I M := pureLaw ∘ f
    refine ⟨F,fun t => inverse (q t) F,fun t => ⟨?_,?_⟩⟩
    · apply (diameter (a.full t) F c 0).mpr
      intro x y m u v
      have p : f x = f y := ((pure_pos _ _).mp u).trans ((pure_pos _ _).mp v).symm
      have d : c x = c y := congrArg Subtype.val (e.injective p)
      exact le_of_eq (by rw [d,add_zero])
    · change tv (⟨outputLaw (q t) F (inverse (q t) F),q t⟩ : Pair I) ≤ ε
      rw [inverse_replays]
      simpa [tv,tail,pp] using a.eps.le

end Carry

#print axioms Carry.early_level
#print axioms Carry.late_levels
