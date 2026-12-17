import Repair
/- A geometric form of the information cut. All values are exact rationals.
   Taking logarithms and averaging independent seeds are written steps. -/
namespace Interface
set_option maxHeartbeats 2000000

def nonneg (xs : List Rat) := ∀ x ∈ xs, 0 ≤ x

theorem prod_nonneg (xs : List Rat) (h : nonneg xs) : 0 ≤ xs.prod := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Rat.mul_nonneg (h _ (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem prod_small (xs : List Rat) (h : nonneg xs)
    (hs : ∀ x ∈ xs, x ≤ 1) : xs.prod ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht : nonneg xs := fun y hy => h y (by simp [hy])
    have hp := ih ht (fun y hy => hs y (by simp [hy]))
    have hh := Rat.mul_le_mul_of_nonneg_right (hs x (by simp)) (prod_nonneg xs ht)
    rw [List.prod_cons]
    grind

theorem sum_large (xs : List Rat)
    (h : ∀ x ∈ xs, 1 ≤ x) : (xs.length:Rat) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hh := h x (by simp)
    rw [List.sum_cons,List.length_cons]; grind

theorem prod_join (s t : List Rat) : (s++t).prod = s.prod * t.prod := by
  induction s with
  | nil => rw [List.nil_append,List.prod_nil]; grind
  | cons x s ih =>
    rw [List.cons_append,List.prod_cons,List.prod_cons,ih]; grind

theorem extract (xs : List Rat) (x : Rat) (h : x ∈ xs) :
    ∃ ys : List Rat, ys ⊆ xs ∧ xs.length=ys.length+1 ∧
      xs.sum = x + ys.sum ∧ xs.prod = x * ys.prod := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
  refine ⟨s++t,?_,?_,?_,?_⟩
  · intro y hy; simp at hy ⊢; grind
  · simp; omega
  · simp; grind
  · rw [prod_join,List.prod_cons,prod_join]; grind

theorem amgm_aux (N : Nat) (xs : List Rat) (hn : xs.length ≤ N)
    (h : nonneg xs) (hs : xs.sum ≤ (xs.length : Rat)) : xs.prod ≤ 1 := by
  induction N generalizing xs with
  | zero => have hx : xs = [] := by simpa using hn
            simp [hx]
  | succ n ih =>
    by_cases hall : ∀ x ∈ xs, x ≤ 1
    · exact prod_small xs h hall
    have hsome : ∃ x ∈ xs, 1 < x := by
      apply Classical.byContradiction
      intro hn'
      exact hall (fun x hx => by
        have hnlt : ¬ 1 < x := fun hl => hn' ⟨x,hx,hl⟩
        grind)
    obtain ⟨x,hx,hgt⟩ := hsome
    obtain ⟨ys,hy,hylen,hys,hyp⟩ := extract xs x hx
    have hlt : ∃ y ∈ ys, y < 1 := by
      apply Classical.byContradiction
      intro hn'
      have hh := sum_large ys (fun y h' => by
        have hnlt : ¬ y < 1 := fun hl => hn' ⟨y,h',hl⟩
        grind)
      rw [hylen,hys] at hs
      grind
    obtain ⟨y,hy',hlt'⟩ := hlt
    obtain ⟨zs,hz,hzlen,hzs,hzp⟩ := extract ys y hy'
    have hnon : nonneg zs := fun z hz' => h z (hy (hz hz'))
    have hny := h y (hy hy')
    have hlarge : 0 ≤ x+y-1 := by grind
    have hnm : nonneg ((x+y-1)::zs) := by
      intro z hz'
      rcases List.mem_cons.mp hz' with hh|hh
      · exact hh.symm ▸ hlarge
      · exact hnon z hh
    have hnew : ((x+y-1)::zs).sum ≤ (((x+y-1)::zs).length : Rat) := by
      rw [hylen,hys,hzlen,hzs] at hs
      rw [List.sum_cons,List.length_cons]
      grind
    have hpr := ih _ (by rw [List.length_cons]; omega) hnm hnew
    rw [List.prod_cons] at hpr
    have p1 := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ 1-y by grind)
    have p2 := Rat.mul_le_mul_of_nonneg_right (show x*y ≤ x+y-1 by grind)
        (prod_nonneg zs hnon)
    rw [hyp,hzp]; grind

theorem amgm (xs : List Rat) (h : nonneg xs)
    (hs : xs.sum ≤ (xs.length : Rat)) : xs.prod ≤ 1 :=
  amgm_aux xs.length xs (by omega) h hs

theorem information_cut {I A : Type} [DecidableEq I] [DecidableEq A]
    (al : List A) (all : ∀ a, a ∈ al)
    (u : Rat) (hu : 0 ≤ u) (hu' : total al (fun _ => u) ≤ 1)
    (s : Script I A) (h : legal al (fun _ => false) s)
    (xs : List (I → A)) (hd : xs.Nodup) :
    (xs.map (fun x => (xs.length:Rat) * weight u x (fun _ => false) s)).prod ≤ 1 := by
  apply amgm
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact Rat.mul_nonneg Rat.natCast_nonneg (weight_nonneg hu x al _ s h)
  · rw [List.length_map]
    have hh := kraft al all u hu hu' _ s h xs hd (by
      intro x hx y hy i hi; contradiction)
    have hm := Rat.mul_le_mul_of_nonneg_left hh
      (Rat.natCast_nonneg (a:=xs.length))
    change total xs (fun x => (xs.length:Rat)*weight u x (fun _ => false) s) ≤ _
    rw [total_scale]; grind

end Interface
