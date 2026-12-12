import Exchange
namespace Timing
open Finset
open scoped Classical

variable {k H q W : ℕ} {w : Writer k H} {p : Tree (Fin H) (Addr k)}
variable {x y : Addr k} {i j : Fin k} {F : Finset (Fin k)}

theorem no_swap (ok : Fits (pipeline w p) k q) (cell : Stable w x i.val F)
    (hy : Pins x F y) (early : j.val<i.val) (diff : y j≠x j)
    (rest : ∀ l,l≠j → y l=x l) {b c : Bool}
    (first : menu w x i b=action w y j) (second : menu w y i c=action w x j) : False := by
  have same : ∀ l : Fin k,l.val<i.val → l≠j → action w y l=action w x l := by
    intro l h ne
    change menu w y l (y l)=menu w x l (x l)
    rw [cell _ hy _ h,rest _ ne]
  let u := Function.update x i b
  let v := Function.update y i c
  have eq : history w u (i.val+1)=history w v (i.val+1) := by
    unfold u v
    rw [insert_choice,insert_choice,first,second]
    ext a
    rw [mem_insert,mem_insert,membership _ _ i.isLt.le,membership _ _ i.isLt.le]
    constructor
    · rintro (rfl|⟨l,h,rfl⟩)
      · exact Or.inr ⟨j,early,rfl⟩
      by_cases r : l=j
      · exact Or.inl (by rw [r])
      exact Or.inr ⟨l,h,same l h r⟩
    rintro (rfl|⟨l,h,rfl⟩)
    · exact Or.inr ⟨j,early,rfl⟩
    by_cases r : l=j
    · exact Or.inl (by rw [r])
    exact Or.inr ⟨l,h,(same l h r).symm⟩
  have future : ∀ l : Fin k,i.val+1≤l.val → u l=v l := by
    intro l h
    have a : l≠i := fun e => by have r := congrArg Fin.val e;omega
    have d : l≠j := fun e => by have r := congrArg Fin.val e;omega
    simp [u,v,a,rest l d]
  have g := congrFun (inject_cut ok (coalesce i.isLt eq future)) j
  have a : j≠i := fun e => (ne_of_lt early) (congrArg Fin.val e)
  exact diff (by simpa [u,v,a] using g.symm)

/-- A real writer probe cannot realize equality. At the last probing
slot, equality would force the same physical union along two distinct
prefixes: add the missing opposite site on either side. -/
theorem no_equality (ok : Fits (pipeline w p) k q) (las : Last w i)
    (pay : Pays w W) (tight : H+W≤2*k) : False := by
  obtain ⟨x,_,small⟩ := exists_min_image univ (fun x => elapsed w x i.val) univ_nonempty
  obtain ⟨F,b,cell⟩ := pin_prefix ok x i.isLt.le
  have cost : ∀ y,F.card+toll w y i≤W := by
    intro y
    have u := elapsed_bound pay y (i.val+1)
    rw [elapsed_step] at u
    have r := small y (mem_univ _)
    omega
  obtain ⟨G,sub,g,past,full⟩ := last_cell ok las cell (cost x)
  have extra : ¬G⊆F := by
    intro s
    have h := card_le_card s
    have r := transfer ok full
    have a := las.1 x
    have u := cost x
    omega
  obtain ⟨j,fix,no⟩ := not_subset.mp extra
  have early := past j fix no
  let y := Function.update x j (!x j)
  have diff : y j≠x j := by simp [y]
  have rest : ∀ l,l≠j → y l=x l := fun _ h => Function.update_of_ne h _ _
  have hy : Pins x F y := fun l m => rest l (by rintro rfl;contradiction)
  obtain ⟨d,first⟩ := forced_swap ok las cell sub full (by omega) early fix hy diff
  have otherCell := recenter cell hy
  obtain ⟨T,s,t,_,alt⟩ := last_cell ok las otherCell (cost y)
  have also : j∈T := by
    by_contra out
    have hx : Pins y T x := fun l m => (rest l (by rintro rfl;contradiction)).symm
    rw [alt _ hx _ i.isLt] at first
    apply not_old ok y i d
    rw [first,membership _ _ i.isLt.le]
    exact ⟨j,early,rfl⟩
  have hx : Pins y F x := fun l m => (hy l m).symm
  obtain ⟨c,second⟩ := forced_swap ok las otherCell s alt (by omega) early also hx (Ne.symm diff)
  exact no_swap ok cell hy early diff rest first second

theorem strict_floor (r : Routed k H W q) (pos : 0<W) : 2*k<H+W := by
  obtain ⟨w,_,pay,ok⟩ := r
  rcases last_or_flat w with ⟨i,las⟩|flat
  · exact lt_of_not_ge (no_equality ok las pay)
  have h := transfer ok flat
  rw [card_empty] at h
  omega

theorem paid_floor (r : Routed k H W q) (save : H<2*k) : 2*k-H+1≤W := by
  have u := serial_floor r
  have v := strict_floor r (by omega)
  omega

#print axioms no_swap
#print axioms no_equality
#print axioms strict_floor
#print axioms paid_floor
end Timing
