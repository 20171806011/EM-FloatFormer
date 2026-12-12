import WriteHeader
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R t : ℕ} {M : Calendar k} {u : Routes k} {late : Bool}
variable {x y : World k}

theorem first_half (x : World k) (le : k≤t)
    (seen : ∀ y, same (stream M u late) t x y → x.2.1=y.2.1) :
    width (cell (stream M u late) x t)≤2 := by
  let q := fun b : Bool => (Sum.inr (x.2.1,b) : Wire k)
  let P := stream M u late
  have sub : univ \ ready P x t ⊆ univ.image q := by
    intro j g
    by_contra bad
    apply (mem_sdiff.mp g).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w a
    obtain ⟨y,h,rfl⟩ := (in_cell _ _ _ _).mp a
    change word y j=word x j
    cases j with
    | inl j => exact (congrFun (address_seen h le) j).symm
    | inr pair =>
      have ne : pair.1≠x.2.1 := by
        intro e
        exact bad (mem_image.mpr ⟨pair.2,mem_univ _,congrArg Sum.inr (Prod.ext e.symm rfl)⟩)
      have one : pair≠x.2 := fun e => ne (congrArg Prod.fst e)
      have two : pair≠y.2 := fun e => ne ((congrArg Prod.fst e).trans (seen y h).symm)
      simp [word,one,two]
  rw [directions]
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem all_seen (x : World k)
    (seen : ∀ y, same (stream M u late) t x y → x=y) :
    width (cell (stream M u late) x t)=0 := by
  rw [directions,card_eq_zero,sdiff_eq_empty_iff_subset]
  intro j _
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro w m
  obtain ⟨y,h,rfl⟩ := (in_cell _ _ _ _).mp m
  rw [seen _ h]

theorem through_gate (x : World k) (t : ℕ) (pos : 1≤M.length) (le : t<close M) :
    width (cell (stream M u late) x t)+t≤deadline M := by
  have g := card_le_card (segment_flat M u late x t)
  rw [segment_size] at g
  rw [width,wire_count]
  unfold deadline close
  unfold close at le
  omega

theorem plan_clean (cover : ∀ i, sees M (u i) i) :
    Limited (stream M u false) (flatSupply 1) (deadline M) 0 := by
  obtain ⟨j,m,_⟩ := cover (fun _ => false)
  have pos : 1≤M.length := by omega
  apply schedule_achieved
  constructor
  · simp only [wire_count,flatSupply,one_mul,deadline,close];omega
  intro x t le
  simp only [flatSupply,one_mul]
  by_cases early : t<close M
  · exact through_gate x t pos early
  have a := close_time M
  have first : ∀ y, same (stream M u false) t x y → x.2.1=y.2.1 :=
    fun _ h => gated_first cover h (by omega)
  by_cases part : t≤close M+1
  · have g := first_half x (by omega) first
    unfold deadline;omega
  have g := all_seen x (M:=M) (u:=u) (late:=false) (t:=t)
    (fun y h => Prod.ext (address_seen h (by omega))
      (Prod.ext (first y h) (second h (by omega))))
  rwa [g,zero_add]

theorem clean_deploy (ok : ∀ i, selectable M (u i)) (cover : ∀ i, sees M (u i) i)
    (cost : ∀ i, k+gates M (u i)+1≤R) : Deploy M R 0 (plan M u false) := by
  exact ⟨plan_legal ok (by simpa using cost),plan_clean cover⟩

#print axioms first_half
#print axioms all_seen
#print axioms through_gate
#print axioms plan_clean
#print axioms clean_deploy
end Reveal.Acquire
