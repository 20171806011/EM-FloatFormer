import CellCapacity

/-!
Two graphs on the same binary persistent cell. In both the agent must pass
four address checks to obtain a fresh bit. The only difference is whether
it can change its cell after the first accepted check.
-/
open Finset Real
noncomputable section
namespace AddressAudit

abbrev Three := Fin 3

def freeWrite : Graph Three Bool := fun _ _ _ _ => True
def latch : Graph Three Bool := fun t y _ z => (t = 3 ∨ y = z)
def blank : Three → Bool := fun _ => false

theorem size_unfold (g : Three → Bool) (i : Three) :
    size g i = ((if g 0 = g i then 1 else 0) + (if g 1 = g i then 1 else 0)
       + (if g 2 = g i then 1 else 0) : ℕ) := by
  rw [size,box,card_filter,Fin.sum_univ_three]

theorem three_row (g : Three → Bool) :
    4 ≤ (∏ i, size g i) ∧ 17 ≤ bill g 3 := by
  cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;>
    norm_num [bill, size_unfold, Fin.prod_univ_three, Fin.sum_univ_three,h0,h1,h2]

theorem three_volume (c : Fin 4 → Three → Bool) (hc : ∀ i, c 3 i = false) :
    1728 ≤ ∏ t, ∏ i, size (c t) i := by
  have ha := (three_row (c 0)).1
  have hb := (three_row (c 1)).1
  have hd := (three_row (c 2)).1
  have h3 : (∏ i, size (c 3) i) = 27 := by
    norm_num [size_unfold, Fin.prod_univ_three, Fin.sum_univ_three,hc]
  rw [Fin.prod_univ_four,h3]
  have hab := mul_le_mul ha hb (by norm_num) (by linarith)
  have habd := mul_le_mul hab hd (by norm_num) (by linarith)
  linarith

def cycleCell (t : Fin 4) (i : Three) : Bool := decide (i.val = t.val)

def cycleP (t : Fin 4) (i : Three) : ℝ :=
  if t.val = 3 then 1/3 else if t.val = i.val then 1 else 1/2

theorem cycle_diagram : cycleCell ∈ diagrams freeWrite 4 blank := by
  refine ⟨fun i t => decide (i.val+1 = t),?_,fun _ _ _ => trivial,?_⟩
  · intro i
    have hi := i.isLt
    simp [blank,show i.val+1 ≠ 4 by omega]
  intro t i
  simp [cycleCell]

theorem cycle_fits : fits cycleCell cycleP := by
  constructor
  · intro t i
    unfold cycleP
    split
    · norm_num
    split <;> norm_num
  intro t y
  rw [mass,box,sum_filter,Fin.sum_univ_three]
  fin_cases t <;> cases y <;> norm_num [cycleCell,cycleP]

theorem cycle_score (i : Three) : (∏ t, cycleP t i) = 1/12 := by
  fin_cases i <;> norm_num [cycleP, Fin.prod_univ_four]

theorem three_dynamic : IsGreatest (guarantees freeWrite 4 blank) (1/12) := by
  obtain ⟨P,hP,hp⟩ := diagram_to_kernel freeWrite 4 blank _ cycle_diagram _ cycle_fits
  refine ⟨⟨P,hP,fun i => (le_of_eq ((hp i).trans (cycle_score i)).symm)⟩, ?_⟩
  rintro s ⟨Q,hQ,hq⟩
  by_contra! h
  have hs : 0 < s := by linarith
  obtain ⟨c,⟨r,hr,_,hc⟩,p,hf,hg⟩ := kernel_to_diagram freeWrite 4 blank Q hQ s hs hq
  have h3 : ∀ i, c 3 i = false := fun i => (hc 3 i).trans (hr i)
  have hu := uniform_volume c p hf s hs hg
  rw [show Fintype.card Three = 3 by decide] at hu
  have he := (mul_le_mul_of_nonneg_left (three_volume c h3) (pow_pos hs 3).le).trans hu
  have hpos : 0 < (s-1/12)*(s^2+s/12+1/144) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  linarith

def singleCell (i : Three) := decide (i.val = 0)

theorem one_partition : fixed singleCell 3 false ∈ diagrams latch 4 blank := by
  refine ⟨fun i t => if t = 4 then false else singleCell i,fun i => by simp [blank],?_,?_⟩
  · intro i t ht
    by_cases he : t = 3
    · exact Or.inl he
    apply Or.inr
    simp [show t+1 ≠ 4 by omega, show t ≠ 4 by omega]
  intro t i
  simp [fixed]

theorem latch_structure (c : Fin 4 → Three → Bool) (hc : c ∈ diagrams latch 4 blank) :
    c = fixed (c 0) 3 false := by
  obtain ⟨r,hr,he,hc'⟩ := hc
  funext t i
  have ha : r i 2 = r i 1 := (he i 1 (by decide)).resolve_left (by decide)
  have hb : r i 3 = r i 2 := (he i 2 (by decide)).resolve_left (by decide)
  fin_cases t <;> norm_num [fixed,hc',ha,hb,hr,blank]

theorem three_latched : IsGreatest (guarantees latch 4 blank) (1/17) := by
  have hd : bill singleCell 3 = 17 := by
    norm_num [bill,size_unfold,Fin.sum_univ_three,singleCell]
  obtain ⟨p,hf,hs⟩ := (fixed_bill singleCell 3 false).1
  obtain ⟨P,hP,hp⟩ := diagram_to_kernel latch 4 blank _ one_partition p hf
  refine ⟨⟨P,hP,fun i => ?_⟩, ?_⟩
  · rw [hp,one_div,← hd]
    exact hs i
  rintro s ⟨Q,hQ,hq⟩
  rcases le_or_gt s 0 with h|h
  · linarith
  obtain ⟨c,hc,q,hq',hscore⟩ := kernel_to_diagram latch 4 blank Q hQ s h hq
  have he := latch_structure c hc
  let g := c 0
  have hf' : fits (fixed g 3 false) q := he ▸ hq'
  have hb := (fixed_bill g 3 false).2 ⟨q,hf',hscore⟩
  have h17 := (three_row g).2
  rw [one_div]
  exact hb.trans ((inv_le_inv₀ (by linarith) (by norm_num)).mpr h17)

theorem three_risks :
    IsLeast (risks freeWrite 4 blank) (11/24) ∧ IsLeast (risks latch 4 blank) (8/17) := by
  have ha := risk_from_hit _ _ _ three_dynamic
  have hb := risk_from_hit _ _ _ three_latched
  norm_num at ha hb
  exact ⟨ha,hb⟩

end AddressAudit
#print axioms AddressAudit.size_unfold
#print axioms AddressAudit.three_row
#print axioms AddressAudit.three_volume
#print axioms AddressAudit.cycle_diagram
#print axioms AddressAudit.cycle_fits
#print axioms AddressAudit.cycle_score
#print axioms AddressAudit.three_dynamic
#print axioms AddressAudit.one_partition
#print axioms AddressAudit.latch_structure
#print axioms AddressAudit.three_latched
#print axioms AddressAudit.three_risks
