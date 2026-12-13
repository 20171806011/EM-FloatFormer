import Pins
namespace Timing
open Finset
open scoped Classical

variable {k H q W : ℕ} {w : Writer k H} {p : Tree (Fin H) (Addr k)}
variable {x y : Addr k} {t : ℕ} {F : Finset (Fin k)}

def elapsed (w : Writer k H) (x : Addr k) (t : ℕ) :=
  ∑ i∈univ.filter (fun i : Fin k => i.val<t),toll w x i

theorem elapsed_step (w : Writer k H) (x : Addr k) (i : Fin k) :
    elapsed w x (i.val+1)=toll w x i+elapsed w x i.val := by
  have eq : (univ.filter fun j : Fin k => j.val<i.val+1)=
      insert i (univ.filter fun j : Fin k => j.val<i.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,←Fin.val_inj]
    omega
  unfold elapsed
  rw [eq,sum_insert (by simp)]

theorem elapsed_bound (pay : Pays w W) (x : Addr k) (t : ℕ) : elapsed w x t≤W := by
  apply le_trans _ (pay x)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem pin_prefix (ok : Fits (pipeline w p) k q) (x : Addr k) (ht : t≤k) :
    ∃ F : Finset (Fin k), F.card≤elapsed w x t ∧ Stable w x t F := by
  induction t with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro _ _ _ h
    omega
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    obtain ⟨F,b,cell⟩ := ih (by omega)
    obtain ⟨G,sub,d,_,m⟩ := pin_tree ok i.isLt.le (w i) cell
    refine ⟨G,?_,?_⟩
    · change G.card≤elapsed w x (i.val+1)
      rw [elapsed_step]
      change G.card≤toll w x i+elapsed w x t
      change G.card≤F.card+toll w x i at d
      omega
    intro y hy j hj
    by_cases r : j.val=t
    · have e : j=i := Fin.ext r
      rw [e]
      exact m _ hy
    exact cell _ (weaker sub hy) j (by omega)

theorem pin_last (ok : Fits (pipeline w p) k q) (pay : Pays w W) (x : Addr k) :
    ∃ F : Finset (Fin k),F.card≤W ∧ Stable w x k F := by
  obtain ⟨F,b,cell⟩ := pin_prefix ok x (le_refl k)
  exact ⟨F,b.trans (elapsed_bound pay x _),cell⟩

def other (w : Writer k H) (x : Addr k) (i : Fin k) := menu w x i (!x i)

def available (w : Writer k H) (x : Addr k) (F : Finset (Fin k)) :=
  cut w x ∪ (univ \ F).image (other w x)

theorem other_hit (cell : Stable w x k F) {i : Fin k} (hi : i∉F) :
    ∃ y,Pins x F y ∧ action w y i=other w x i := by
  let y := Function.update x i (!x i)
  have h : Pins x F y := by
    intro j hj
    exact Function.update_of_ne (show j≠i by rintro rfl;contradiction) _ _
  refine ⟨y,h,?_⟩
  change menu w y i (y i)=menu w x i (!x i)
  rw [cell y h i i.isLt,show y i=(!x i) from Function.update_self _ _ _]

theorem availability (cell : Stable w x k F) {a : Fin H} (ha : a∈available w x F) :
    ∃ y,Pins x F y ∧ a∈cut w y := by
  rcases mem_union.mp ha with h|h
  · exact ⟨x,self_pins _ _,h⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,e⟩ := other_hit cell (mem_sdiff.mp hi).2
  refine ⟨y,hy,?_⟩
  rw [physical]
  exact mem_image.mpr ⟨i,mem_univ _,e⟩

theorem available_size (ok : Fits (pipeline w p) k q) (cell : Stable w x k F) :
    (available w x F).card=k+(k-F.card) := by
  have dis : Disjoint (cut w x) ((univ \ F).image (other w x)) := by
    apply disjoint_left.mpr
    intro a m h
    rw [physical] at m
    obtain ⟨j,_,e⟩ := mem_image.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,f⟩ := other_hit cell (mem_sdiff.mp hi).2
    have same := cross ok cell (self_pins _ _) hy j.isLt i.isLt (e.trans f.symm)
    subst j
    exact Bool.not_ne_self (x i) (two_choices ok x i e.symm)
  have inj : Set.InjOn (other w x) ↑(univ \ F) := by
    intro i hi j hj e
    obtain ⟨y,hy,f⟩ := other_hit cell (mem_sdiff.mp hi).2
    obtain ⟨z,hz,g⟩ := other_hit cell (mem_sdiff.mp hj).2
    exact cross ok cell hy hz i.isLt j.isLt (f.trans (e.trans g.symm))
  rw [available,card_union_of_disjoint dis,card_image_iff.mpr inj,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,show (cut w x).card=k from ok.cut x]

theorem transfer (ok : Fits (pipeline w p) k q) (cell : Stable w x k F) :
    2*k≤H+F.card := by
  have g := card_le_univ (available w x F)
  rw [available_size ok cell,Fintype.card_fin] at g
  omega

theorem tight_hit (ok : Fits (pipeline w p) k q) (cell : Stable w x k F)
    (cap : H+F.card≤2*k) (a : Fin H) : ∃ y,Pins x F y ∧ a∈cut w y := by
  have eq : available w x F=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [available_size ok cell,card_univ,Fintype.card_fin]
    omega
  exact availability cell (by rw [eq];exact mem_univ _)

theorem serial_floor (r : Routed k H W q) : 2*k≤H+W := by
  obtain ⟨_,_,pay,ok⟩ := r
  obtain ⟨_,b,cell⟩ := pin_last ok pay (fun _ => false)
  exact (transfer ok cell).trans (Nat.add_le_add_left b H)

#print axioms elapsed_step
#print axioms elapsed_bound
#print axioms pin_prefix
#print axioms pin_last
#print axioms other_hit
#print axioms availability
#print axioms available_size
#print axioms transfer
#print axioms tight_hit
#print axioms serial_floor
end Timing
