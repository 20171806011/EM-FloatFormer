import CarryResolution

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M] {d : ℝ}

theorem point_deficits (q : Law I) (x : I) :
    let A := (⟨pureLaw x,q⟩ : Pair _)
    deficit (flipPair A) (1/2) ≤ deficit A (1/2) := by
  intro A
  have u : q.p x ≤ 1 :=
    calc q.p x ≤ ∑ i, q.p i := single_le_sum (f := q.p) (fun i _ => q.nn i) (mem_univ x)
         _ = 1 := q.total
  have v : profile A (1/2) = 1-q.p x/2 := by
    rw [profile,tail,Finset.sum_eq_single x]
    · simp only [A,pureLaw,ite_true,one_mul]
      rw [pp_id _ (by linarith)];ring
    · intro i _ h
      apply pp_zero
      simp only [A,pureLaw,ite_eq_right (Ne.symm h)]
      linarith [q.nn i]
    simp
  have w : tail A (1/2) 1 = pp (1/2-q.p x) := by
    rw [tail,Finset.sum_eq_single x]
    · simp [A,pureLaw]
    · intro i _ h
      apply pp_zero
      simp only [A,pureLaw,ite_eq_right (Ne.symm h)]
      linarith [q.nn i]
    simp
  change tail A (1/2) 1 ≤ _
  rw [w,deficit_price,v,pp]
  exact max_le (by linarith [q.nn x]) (by linarith)

theorem probe_pair_pass {q p : Law I} (full : ∀ i, 0 < q.p i) (a : 0 ≤ d)
    (k : ∀ C, twoOffers C → Shared C →
      fixed (⟨p,q⟩ : Pair I) C ≤ fixed halfMirror C+d)
    (z : deficit (flipPair (⟨p,q⟩ : Pair I)) (1/2) ≤ deficit (⟨p,q⟩ : Pair I) (1/2)) :
    ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) halfMirror d := by
  let A := (⟨p,q⟩ : Pair I)
  have l := k _ (Or.inr rfl) offer_shared
  rw [high_profile,half_baselines.2.2] at l
  have u : deficit A (1/2) ≤ d := by
    rw [deficit_price];unfold A;linarith only [l]
  have h : premium A halfMirror ≤ d := by
    rw [premium,← half_baselines.2.1]
    exact sub_le_iff_le_add'.mpr (k _ (Or.inl rfl) one_shared)
  apply (mirror_margin A (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (fun i _ => full i) a).mpr
  rw [halfMirror,mirror_premium _ _ (by norm_num),div_le_iff₀ (by norm_num),mul_comm d] at h
  exact ⟨u,z.trans u,h⟩

theorem two_ranks_pure {c : Fin 2 → ℝ} {s : ℝ}
    (k : c 0+s < c 1) (q : Law (Fin 2)) (w : Fintype.card M ≤ 1)
    {F : Channel (Fin 2) M} {G : Channel M (Fin 2)} (u : Safe c s F G) :
    outputLaw q F G = pureLaw 1 := by
  have g := Fintype.card_le_one_iff.mp w
  obtain ⟨m,h⟩ := positive_member (F 1)
  have r (j : M) : G j = pureLaw 1 := by
    have p : (G j).p 0 = 0 := le_antisymm (le_of_not_gt (fun e =>
      k.not_ge (u 1 j 0 (g m j ▸ h) e))) ((G j).nn _)
    have t := (G j).total
    rw [Fin.sum_univ_two,p,zero_add] at t
    apply law_ext
    intro i
    have v : i = 0 ∨ i = 1 := by omega
    rcases v with rfl|rfl <;> simp [p,t,pureLaw]
  rw [outputLaw,← mix_assoc]
  apply law_ext
  intro j
  change (∑ i, (mix q F).p i * (G i).p j) = _
  simp only [r,← sum_mul,Law.total,one_mul]

end Carry

#print axioms Carry.point_deficits
#print axioms Carry.probe_pair_pass
#print axioms Carry.two_ranks_pure
