import CarryNames

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I]
variable {p q : Law I} {c : I → ℝ} {b : ℝ}

def active (p : Law I) := univ.filter fun i => 0 < cdf p i

def band (q p : Law I) (c : I → ℝ) (b : ℝ) (i : I) :=
  univ.filter fun x => c x ≤ c i+b ∧ cdf p i ≤ cdf q x

theorem in_band {i x : I} :
    x ∈ band q p c b i ↔ c x ≤ c i+b ∧ cdf p i ≤ cdf q x :=
  (mem_filter.trans (and_iff_right (mem_univ x)))

def Covers (U : Finset I) (B : I → Finset I) (S : Finset I) :=
  ∀ i ∈ U, ∃ x ∈ S, x ∈ B i

def Pack (U : Finset I) (B : I → Finset I) (D : Finset I) :=
  D ⊆ U ∧ ∀ i ∈ D, ∀ j ∈ D, ∀ x ∈ B i, x ∈ B j → i = j

theorem cover_hits {S : Finset I} (a : Covers (active p) (band q p c b) S) :
    Hits q p c b (fun m : S => m.1) := by
  intro i t
  obtain ⟨x,u,v⟩ := a i (mem_filter.mpr ⟨mem_univ _,t⟩)
  exact ⟨⟨x,u⟩,in_band.mp v⟩

theorem pack_lower [Fintype M] {h : M → I} {D : Finset I}
    (a : Hits q p c b h) (g : Pack (active p) (band q p c b) D) :
    D.card ≤ Fintype.card M := by
  have e (i : D) : ∃ m, h m ∈ band q p c b i.1 := by
    obtain ⟨m,u⟩ := a i.1 (mem_filter.mp (g.1 i.2)).2
    exact ⟨m,in_band.mpr u⟩
  choose f u using e
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro i j v
  exact Subtype.ext (g.2 i.1 i.2 j.1 j.2 _ (u i) (v.symm ▸ u j))

/-- The first outstanding interval is stabbed at its last point.
Every remaining interval is disjoint from that first interval. -/
theorem greedy (q p : Law I) (o : Monotone c) (b : ℝ) (U : Finset I)
    (e : ∀ i ∈ U, (band q p c b i).Nonempty) :
    ∃ S D : Finset I, Covers U (band q p c b) S ∧ Pack U (band q p c b) D ∧ S.card ≤ D.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases u : U.Nonempty
    · let i := U.min' u
      have h : i ∈ U := min'_mem _ _
      let B := band q p c b
      let x := (B i).max' (e i h)
      have w : x ∈ B i := max'_mem _ _
      let V := U.filter (fun j => x ∉ B j)
      have r : V ⊆ U := filter_subset _ _
      have f : i ∉ V := fun k => (mem_filter.mp k).2 w
      have l : V ⊂ U := (ssubset_iff_of_subset r).mpr ⟨i,h,f⟩
      obtain ⟨S,D,a,g,k⟩ := ih V l (fun _ y => e _ (r y))
      have z (j : I) (d : j ∈ D) (v : I) (m : v ∈ B i) (n : v ∈ B j) : False := by
        obtain ⟨jU,t⟩ := mem_filter.mp (g.1 d)
        have ij : i ≤ j := min'_le _ _ jU
        have vx : v ≤ x := le_max' _ _ m
        exact t (in_band.mpr ⟨(in_band.mp w).1.trans (add_le_add (o ij) (le_refl _)),
            (in_band.mp n).2.trans (cdf_mono q vx)⟩)
      refine ⟨insert x S,insert i D,?_,⟨?_,?_⟩,?_⟩
      · intro j y
        by_cases v : x ∈ B j
        · exact ⟨x,mem_insert_self _ _,v⟩
        obtain ⟨m,u',t⟩ := a j (mem_filter.mpr ⟨y,v⟩)
        exact ⟨m,mem_insert_of_mem u',t⟩
      · intro j y
        rcases mem_insert.mp y with rfl|d
        · exact h
        · exact r (g.1 d)
      · intro j y j' y' v m n
        rcases mem_insert.mp y with eq|d <;> rcases mem_insert.mp y' with eq'|d'
        · exact eq.trans eq'.symm
        · exact False.elim (z j' d' v (eq ▸ m) n)
        · exact False.elim (z j d v (eq' ▸ n) m)
        · exact g.2 j d j' d' v m n
      · rw [card_insert_of_notMem (show i ∉ D from fun d => f (g.1 d))]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right k 1)
    · rw [not_nonempty_iff_eq_empty.mp u]
      exact ⟨∅,∅,fun _ a => False.elim (notMem_empty _ a),
        ⟨Subset.rfl,fun _ a => False.elim (notMem_empty _ a)⟩,le_rfl⟩

end Carry

#print axioms Carry.in_band
#print axioms Carry.cover_hits
#print axioms Carry.pack_lower
#print axioms Carry.greedy
