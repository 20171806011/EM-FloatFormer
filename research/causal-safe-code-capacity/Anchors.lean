import Activity
namespace Reveal
open Finset
variable {J : Type} {C : Book J} {x y a b c : Truth J}

theorem order_three (ab : Axis x a b) (bc : Axis x b c) (ac : Axis x a c) :
    Between a b c ∨ Between a c b ∨ Between b c a := by
  rcases ab with ab|ba <;> rcases bc with bc|cb <;> rcases ac with ac|ca
  · exact Or.inr (Or.inl (order_mid ab bc))
  · exact Or.inr (Or.inl (order_mid ab bc))
  · exact Or.inl (order_mid ac cb)
  · exact Or.inr (Or.inr (swap.mp (order_mid ca ab)))
  · exact Or.inr (Or.inr (order_mid ba ac))
  · exact Or.inl (swap.mp (order_mid bc ca))
  · exact Or.inr (Or.inl (swap.mp (order_mid cb ba)))
  · exact Or.inr (Or.inl (swap.mp (order_mid cb ba)))

theorem off_other (u : Covers C x y) (ha : a∈C) (hb : b∈C)
    (g : ¬Axis x a b) : ¬Axis y a b := by
  rintro (h|h)
  · exact g (Or.inr (turn (u b hb) h))
  · exact g (Or.inl (turn (u a ha) h))

theorem from_anchors (u : Covers C x y) (e : Between a b x) (f : Between a b y) :
    Covers C a b := by
  intro w m j k
  exact (u w m j ((e j k).trans (f j k).symm)).trans (e j k)

variable [Fintype J]

theorem trio_sub (hx : x∈C) (ha : a∈C) (hb : b∈C) : trio x a b⊆C :=
  insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb))

theorem trio_route (s : Bridge (trio x a b)) (off : ¬Axis x a b) :
    Between a b x := by
  obtain ⟨u,p,v,q,h⟩ := s
  have k := h x (by simp [trio])
  have m := h a (by simp [trio])
  have n := h b (by simp [trio])
  have same (z t : Truth J) (g : Between z z t) : t=z := funext (fun j => g j rfl)
  have diff : u≠v := by
    intro e
    subst v
    apply off
    left
    rw [same _ _ m,same _ _ k]
    exact equal_left _ _
  simp only [trio,mem_insert,mem_singleton] at p q
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
    first | exact k | exact swap.mp k | exact (diff rfl).elim |
      exact (off (Or.inl m)).elim | exact (off (Or.inr n)).elim |
      exact (off (Or.inl (swap.mp m))).elim | exact (off (Or.inr (swap.mp n))).elim

theorem apart (off : ¬Axis x a b) : 2≤(diff a b).card := by
  by_contra! no
  rcases near (c:=x) (show (diff a b).card≤1 by omega) with h|h
  · exact off (Or.inr (swap.mp h))
  · exact off (Or.inl (swap.mp h))

variable [DecidableEq J]

theorem sum_axes (u : Covers C x y) (live : C.Nonempty) (off : ¬Axis x a b) :
    width C+2≤width (trio x a b)+width (trio y a b) := by
  let U := trio x a b
  let V := trio y a b
  have xa : x∈U := by simp [U,trio]
  have ya : y∈V := by simp [V,trio]
  have ua : a∈U := by simp [U,trio]
  have va : a∈V := by simp [V,trio]
  have both : diff a b⊆active U ∩ active V :=
    subset_inter (diff_sub ua (by simp [U,trio])) (diff_sub va (by simp [V,trio]))
  have combined : active C ⊆ active U ∪ active V := by
    intro j m
    by_contra miss
    have p : j∉active U := fun h => miss (mem_union_left _ h)
    have q : j∉active V := fun h => miss (mem_union_right _ h)
    exact (in_diff _ _ _).mp (covers_diff u m) ((fixed_at p xa ua).trans (fixed_at q ya va).symm)
  have i := card_le_card combined
  have l := card_le_card both
  have z := card_union_add_card_inter (active U) (active V)
  have k := apart off
  rw [active_card live] at i
  rw [active_card ⟨_,xa⟩,active_card ⟨_,ya⟩] at z
  change width C+2≤width U+width V
  omega

theorem force_second (u : Covers C x y) (live : C.Nonempty)
    (v : Between a b x) : width C≤width (trio y a b) := by
  have m : y∈trio y a b := by simp [trio]
  rw [← active_card live,← active_card ⟨_,m⟩]
  apply card_le_card
  intro j h
  by_contra miss
  have p := fixed_at miss m (show a∈trio y a b by simp [trio])
  have q := fixed_at miss m (show b∈trio y a b by simp [trio])
  exact (in_diff _ _ _).mp (covers_diff u h) ((v j (p.symm.trans q)).trans p.symm)

theorem wide_anchor (good : Wide C) (hx : x∈C) (hy : y∈C) (u : Covers C x y)
    (big : 5≤width C) (ha : a∈C) (hb : b∈C) (off : ¬Axis x a b) :
    Covers C a b := by
  have live : C.Nonempty := ⟨x,hx⟩
  have lower := sum_axes u live off
  have rev : Covers C y x := fun w m => swap.mp (u w m)
  have off' := off_other u ha hb off
  have hitx (r : 4≤width (trio x a b)) : Between a b x :=
    trio_route (good _ (trio_sub hx ha hb) ⟨x,by simp [trio]⟩ r) off
  have hity (r : 4≤width (trio y a b)) : Between a b y :=
    trio_route (good _ (trio_sub hy ha hb) ⟨y,by simp [trio]⟩ r) off'
  by_cases g : 4≤width (trio x a b)
  · have z := force_second u live (hitx g)
    exact from_anchors u (hitx g) (hity (by omega))
  · have p := hity (by omega)
    have z := force_second rev live p
    exact from_anchors u (hitx (by omega)) p

theorem tall (good : Wide C) (live : C.Nonempty) (big : 5≤width C) : Triple C := by
  obtain ⟨u,p,v,q,h⟩ := good C (Subset.refl _) live (by omega)
  intro a ha b hb c hc
  by_cases ab : Axis u a b
  · by_cases bc : Axis u b c
    · by_cases ac : Axis u a c
      · exact order_three ab bc ac
      exact Or.inr (Or.inl (wide_anchor good p q h big ha hc ac b hb))
    exact Or.inr (Or.inr (wide_anchor good p q h big hb hc bc a ha))
  exact Or.inl (wide_anchor good p q h big ha hb ab c hc)

theorem includes_three (ok : Triple C) : Wide C :=
  fun S sub live _ => diameter ok S sub live

theorem tall_iff (live : C.Nonempty) (big : 5≤width C) :
    NoPrice C Bool ↔ NoPrice C (Fin 3) := by
  rw [bool_frontier.1,ternary_frontier.1]
  exact ⟨fun h => tall h live big,includes_three⟩

#print axioms order_three
#print axioms off_other
#print axioms from_anchors
#print axioms trio_sub
#print axioms trio_route
#print axioms apart
#print axioms sum_axes
#print axioms force_second
#print axioms wide_anchor
#print axioms tall
#print axioms includes_three
#print axioms tall_iff
end Reveal
