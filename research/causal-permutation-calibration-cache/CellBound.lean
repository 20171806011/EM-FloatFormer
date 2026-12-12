import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
open Finset
noncomputable section
namespace Cal
open scoped Classical

abbrev Word (I : Type) := I → Bool
abbrev Pair := Bool × Bool
abbrev Triple := Pair × Bool
variable {I : Type}

def paired (i j : I) (x : Word I) : Pair := (x i, x j)
def triple (i j k : I) (x : Word I) : Triple := (paired i j x, x k)

def Both (C : Finset (Word I)) (i : I) : Prop := ∀ b, ∃ x ∈ C, x i = b
def Full (C : Finset (Word I)) (i j : I) : Prop :=
  ∀ b c, ∃ x ∈ C, x i = b ∧ x j = c

def arm (C : Finset (Word I)) (i : I) (b : Bool) := C.filter (fun x => x i = b)

theorem both_of_diff (C : Finset (Word I)) (i : I)
    {x y : Word I} (hx : x ∈ C) (hy : y ∈ C) (h : x i ≠ y i) : Both C i := by
  intro b
  by_cases he : x i = b
  · exact ⟨x,hx,he⟩
  · exact ⟨y,hy,by cases a : x i <;> cases c : y i <;> cases b <;> simp_all⟩

theorem arm_sum (C : Finset (Word I)) (i : I) :
    (arm C i true).card + (arm C i false).card = C.card := by
  simpa [arm] using (card_filter_add_card_filter_not (s := C) (fun x => x i = true))

theorem full_count (C : Finset (Word I)) (i j : I) (h : Full C i j) :
    #(C.image (paired i j)) = 4 := by
  have he : C.image (paired i j) = univ := by
    apply eq_univ_of_forall
    rintro ⟨b,c⟩
    obtain ⟨x,hx,hb,hc⟩ := h b c
    exact mem_image.mpr ⟨x,hx,by rw [paired,hb,hc]⟩
  rw [he,card_univ]
  decide

theorem all_determined (C : Finset (Word I)) (i j : I)
    (h : ∀ k, #(C.image (triple i j k)) ≤ #(C.image (paired i j))) :
    C.card ≤ 4 := by
  have hi : Set.InjOn (paired i j) (C : Set (Word I)) := by
    intro x hx y hy he
    funext k
    have h1 : (C.image (triple i j k)).image Prod.fst = C.image (paired i j) := by
      rw [image_image]; rfl
    have hinj : Set.InjOn Prod.fst (C.image (triple i j k) : Set Triple) := by
      apply card_image_iff.mp
      exact le_antisymm card_image_le (by rw [h1]; exact h k)
    have h2 : triple i j k x = triple i j k y :=
      hinj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he
    exact congrArg Prod.snd h2
  rw [← card_image_iff.mpr hi]
  exact (card_le_univ _).trans (by decide)

theorem saturated (C : Finset (Word I)) (i j : I) (h : Full C i j)
    (budget : ∀ k, #(C.image (triple i j k)) ≤ 4) : C.card ≤ 4 :=
  all_determined C i j (fun k => by rw [full_count C i j h]; exact budget k)

theorem image_bound {A B D : Type} [DecidableEq B] [DecidableEq D] (C : Finset A) (read : A → B)
    (target : A → D) (decode : B → D) (h : ∀ x ∈ C, decode (read x) = target x) :
    #(C.image target) ≤ #(C.image read) := by
  apply le_trans _ (card_image_le (s := C.image read) (f := decode))
  apply card_le_card
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨read x,mem_image_of_mem _ hx,h x hx⟩

def Two (C : Finset (Word I)) : Prop :=
  ∀ i j k, ∃ (u : I) (v : Bool → I) (D : Pair → Triple),
    ∀ x ∈ C, D (x u, x (v (x u))) = triple i j k x

theorem two_patterns (C : Finset (Word I)) (h : Two C) (i j k : I) :
    #(C.image (triple i j k)) ≤ 4 := by
  obtain ⟨u,v,D,hD⟩ := h i j k
  have h1 := image_bound C (fun x => (x u,x (v (x u)))) (triple i j k) D hD
  exact h1.trans ((card_le_univ _).trans (show Fintype.card Pair ≤ 4 by decide))

section Vary
variable [Fintype I]

def active (C : Finset (Word I)) := univ.filter (Both C)

theorem vc_one (C : Finset (Word I)) (h : ∀ i j, ¬ Full C i j) :
    C.card ≤ (active C).card + 1 := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h0 : C.card ≤ 1
    · omega
    obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (by omega : 1 < C.card)
    obtain ⟨i,hi⟩ := not_forall.mp (fun e => hn (funext e))
    have hv := both_of_diff C i hx hy hi
    have subs (b : Bool) : arm C i b ⊂ C := by
      obtain ⟨z,hz,he⟩ := hv (!b)
      exact filter_ssubset.mpr ⟨z,hz,by rw [he]; cases b <;> decide⟩
    have bound (b : Bool) :
        (arm C i b).card ≤ (active (arm C i b)).card + 1 := by
      apply ih _ (subs b)
      intro j k hai
      apply h j k
      intro u v
      obtain ⟨z,hz,he⟩ := hai u v
      exact ⟨z,(subs b).1 hz,he⟩
    have incl (b : Bool) : active (arm C i b) ⊆ (active C).erase i := by
      intro j hj
      have hj' : Both (arm C i b) j := (mem_filter.mp hj).2
      apply mem_erase.mpr
      constructor
      · intro eq
        subst j
        obtain ⟨z,hz,he⟩ := hj' (!b)
        rw [(mem_filter.mp hz).2] at he
        cases b <;> contradiction
      · apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        intro u
        obtain ⟨z,hz,he⟩ := hj' u
        exact ⟨z,(subs b).1 hz,he⟩
    have dis : Disjoint (active (arm C i true)) (active (arm C i false)) := by
      apply disjoint_left.mpr
      intro j hj hk
      apply h i j
      intro b c
      have hs : Both (arm C i b) j := by
        cases b
        · exact (mem_filter.mp hk).2
        · exact (mem_filter.mp hj).2
      obtain ⟨z,hz,he⟩ := hs c
      exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,he⟩
    have hs := card_le_card (union_subset (incl true) (incl false))
    have mem : i ∈ active C := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [card_union_of_disjoint dis,card_erase_of_mem mem] at hs
    have hpos := card_pos.mpr (show (active C).Nonempty from ⟨i,mem⟩)
    have ht := bound true
    have hf := bound false
    have ha := arm_sum C i
    omega

theorem adaptive_cap (C : Finset (Word I)) (h : Two C) :
    C.card ≤ max 4 (Fintype.card I + 1) := by
  by_cases hp : ∃ i j, Full C i j
  · obtain ⟨i,j,hij⟩ := hp
    exact (saturated C i j hij (two_patterns C h i j)).trans (le_max_left _ _)
  · have hb := vc_one C (fun i j h0 => hp ⟨i,j,h0⟩)
    exact hb.trans ((Nat.add_le_add_right (card_le_univ _) 1).trans (le_max_right _ _))

theorem fixed_cap [Nonempty I] (C : Finset (Word I))
    (h : ∀ i j k, ∃ (u v : I) (D : Pair → Triple),
      ∀ x ∈ C, D (paired u v x) = triple i j k x) : C.card ≤ 4 := by
  let count := fun p : I × I => #(C.image (paired p.1 p.2))
  obtain ⟨⟨i,j⟩,_,hm⟩ := exists_max_image univ count univ_nonempty
  apply all_determined C i j
  intro k
  obtain ⟨u,v,D,hD⟩ := h i j k
  exact (image_bound C (paired u v) (triple i j k) D hD).trans (hm (u,v) (mem_univ _))

end Vary
end Cal

#print axioms Cal.both_of_diff
#print axioms Cal.arm_sum
#print axioms Cal.full_count
#print axioms Cal.all_determined
#print axioms Cal.saturated
#print axioms Cal.image_bound
#print axioms Cal.two_patterns
#print axioms Cal.vc_one
#print axioms Cal.adaptive_cap
#print axioms Cal.fixed_cap
