import Route
namespace Guard
open Finset
abbrev Item (s : ℕ) := Key × Fin s

def desired (s : ℕ) (g : Key) : Truth (Item s) := fun j => decide (j.1=g)
def world (s : ℕ) : Map Bool (Item s) := fun z => desired s (key z)
def target (s : ℕ) (g : Key) := ideal (desired s g)

theorem target_size (s : ℕ) (g : Key) : (target s g).card=4*s := by
  rw [target,total_bits]
  simp [Item,Key]

theorem mismatch {J : Type} [Fintype J] [DecidableEq J] (u v : Truth J) :
    (ideal u \ ideal v).card = (univ.filter fun j => u j≠v j).card := by
  let idx := fun j => (j,u j)
  have inj : Function.Injective idx := fun _ _ h => congrArg Prod.fst h
  have eq : ideal u \ ideal v=(univ.filter fun j => u j≠v j).image idx := by
    ext ⟨j,b⟩
    simp [idx,belongs,eq_comm]
    aesop
  rw [eq,card_image_of_injective _ inj]

theorem separated (s : ℕ) (x y : Key) (ne : x≠y) :
    dist (target s x) (target s y)=4*s := by
  have eq (a b : Key) (n : a≠b) :
      (ideal (desired s a) \ ideal (desired s b)).card = 2*s := by
    rw [mismatch]
    have product : (univ.filter fun j => desired s a j ≠ desired s b j) =
        ({a,b} : Finset Key) ×ˢ (univ : Finset (Fin s)) := by
      ext j
      by_cases u : j.1=a
      · simp [desired,u,n]
      · simp [desired,u]
    rw [product,card_product,card_insert_of_notMem (by simp [n]),card_singleton,
        card_univ,Fintype.card_fin]
  rw [target,target,dist,eq x y ne,eq y x ne.symm]
  omega

theorem diverse {s : ℕ} (q : Board (Item s)) :
    q.card ≤ ∑ g : Key, (q \ target s g).card := by
  have eq (g : Key) : q \ target s g = q.filter fun i => i∉target s g := by
    ext; simp
  simp only [eq,card_filter]
  rw [sum_comm]
  rw [card_eq_sum_ones q]
  apply sum_le_sum
  rintro ⟨⟨⟨a,b⟩,i⟩,v⟩ _
  have h : ∃ g : Key, (((a,b),i),v)∉target s g := by
    cases v
    · exact ⟨(a,b),by simp [target,belongs,desired]⟩
    · exact ⟨(!a,b),by simp [target,belongs,desired]⟩
  obtain ⟨g,n⟩ := h
  apply le_trans _ (single_le_sum (f:=fun l : Key =>
    if (((a,b),i),v)∉target s l then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ g))
  simp [n]

def field (s : ℕ) (w : Key → ℕ) : Board (Item s) :=
  (univ.filter (fun j : Item s => j.2.val < w j.1)).image (fun j => (j,false))

theorem field_mem (s : ℕ) (w : Key → ℕ) (j : Item s) (b : Bool) :
    (j,b)∈field s w ↔ j.2.val<w j.1 ∧ b=false := by
  constructor
  · intro yes
    obtain ⟨k,h,eq⟩ := mem_image.mp yes
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(mem_filter.mp h).2,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem first_count {s k : ℕ} (lim : k≤s) :
    (univ.filter fun i : Fin s => i.val<k).card=k := by
  let U := univ.filter fun i : Fin s => i.val<k
  have eq : U.image Fin.val=range k := by
    ext i
    simp only [mem_image,mem_range,U,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,a,rfl⟩;exact a
    · intro h;exact ⟨⟨i,by omega⟩,h,rfl⟩
  have q := congrArg card eq
  rw [card_image_of_injective _ (fun _ _ h => Fin.ext h),card_range] at q
  exact q

theorem field_size {s : ℕ} (w : Key → ℕ) (lim : ∀ g, w g ≤ s) :
    (field s w).card=∑ g, w g := by
  have inj : Function.Injective (fun j : Item s => (j,false)) := fun _ _ h => congrArg Prod.fst h
  rw [field,card_image_of_injective _ inj,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro g _
  simpa only [card_filter] using first_count (lim g)

theorem field_cost {s : ℕ} (w : Key → ℕ) (g : Key) (lim : w g ≤ s) :
    (field s w \ target s g).card=w g := by
  let f := fun i : Fin s => ((g,i),false)
  have inj : Function.Injective f := fun _ _ h =>
    congrArg (fun p : Item s × Bool => p.1.2) h
  have eq : field s w \ target s g=(univ.filter fun i : Fin s => i.val<w g).image f := by
    ext ⟨⟨a,i⟩,y⟩
    by_cases hit : a=g
    · subst a
      cases y <;> simp [field_mem,target,belongs,desired,f]
    · cases y <;> simp [field_mem,target,belongs,desired,f,hit,Ne.symm hit]
  rw [eq,card_image_of_injective _ inj,first_count lim]

#print axioms target_size
#print axioms mismatch
#print axioms separated
#print axioms diverse
#print axioms field_mem
#print axioms first_count
#print axioms field_size
#print axioms field_cost
end Guard
