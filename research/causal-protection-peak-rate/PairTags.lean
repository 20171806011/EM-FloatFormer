import ChargeWidth
import Mathlib.Data.Fintype.Sigma
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} [Fintype O] {p k n s t T L : ℕ}

abbrev PairTags (O : Type) (k L : ℕ) := Σ i : Fin L, Fin (k-2*i.val) → O

def snippet (x : Tape O k) (i : Fin L) : Fin (k-2*i.val) → O :=
  fun j => x (Fin.castLE (by omega) j)

def Hit (f : Fin p ↪ PairTags O k L) (x : Tape O k) (t : ℕ) (j : Fin p) :=
  L≤(f j).1.val+t ∧ (f j).2=snippet x (f j).1

noncomputable def committed (n : ℕ) (f : Fin p ↪ PairTags O k L) (a : O)
    (x : Tape O k) (t : ℕ) : Truth (TapeRows p n)
  | .inl i => decide (¬Hit f x t i)
  | .inr _ => decide (x 0≠a)

noncomputable def pairBook (n : ℕ) (f : Fin p ↪ PairTags O k L) (a : O) :
    Book (TapeRows p n) := univ.image (fun x => committed n f a x L)

noncomputable def pairAddress (n s : ℕ) (f : Fin p ↪ PairTags O k L) (a : O) :
    Process (pairBook n f a) (Tape O k) O where
  goal x := committed n f a x L
  signal := codeAt a s
  inside x := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  full w h := by obtain ⟨x,_,g⟩ := mem_image.mp h; exact ⟨x,g⟩

theorem count_sum (A r L : ℕ) : pairCount A r L=∑ i∈range L,A^(r-(2*i+1)) := by
  induction L with
  | zero => simp [pairCount]
  | succ i ih => rw [pairCount,ih,sum_range_succ]

theorem tag_count (O : Type) [Fintype O] (k L : ℕ) :
    Fintype.card (PairTags O k L)=pairCount (Fintype.card O) (k+1) L := by
  rw [Fintype.card_sigma,count_sum,
    ←Fin.sum_univ_eq_sum_range (fun i => Fintype.card O^(k+1-(2*i+1)))]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_fun,Fintype.card_fin,show k+1-(2*i.val+1)=k-2*i.val by omega]

variable {a b : O} {f : Fin p ↪ PairTags O k L} {x y : Tape O k}

omit [Fintype O] in
theorem always_hit (a : O) (f : Fin p ↪ PairTags O k L) (j : Fin p) :
    ∃ x, Hit f x L j := by
  let x : Tape O k := fun i =>
    if h : i.val<k-2*(f j).1.val then (f j).2 ⟨i.val,h⟩ else a
  refine ⟨x,by omega,?_⟩
  funext i
  simp [x,snippet,i.isLt]

omit [Fintype O] in
theorem also_miss (diff : a≠b) (room : 2*L≤k+1)
    (f : Fin p ↪ PairTags O k L) (j : Fin p) : ∃ x, ¬Hit f x L j := by
  let i : Fin (k-2*(f j).1.val) := ⟨0,by have h := (f j).1.isLt;omega⟩
  by_cases e : (f j).2 i=a
  · exact ⟨fun _ => b,fun h => diff (e.symm.trans (congrFun h.2 i))⟩
  exact ⟨fun _ => a,fun h => e (congrFun h.2 i)⟩

theorem pair_open (n s : ℕ) (f : Fin p ↪ PairTags O k L) (diff : a≠b)
    (room : 2*L≤k+1) (x : Tape O k) :
    width (cell (pairAddress n s f a) x s)=p+n := by
  have shared (y : Tape O k) : same (pairAddress n s f a) s x y := by
    intro i e
    simp [pairAddress,codeAt,show ¬s≤i by omega]
  rw [←pending_size]
  have all : pending (pairAddress n s f a) x s=univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    have eq (y z : Tape O k) : committed n f a y L j=committed n f a z L j :=
      ((mem_filter.mp m).2 _ (goal_at_prefix (shared y))).trans
        ((mem_filter.mp m).2 _ (goal_at_prefix (shared z))).symm
    cases j with
    | inl i =>
      obtain ⟨y,h⟩ := always_hit a f i
      obtain ⟨z,g⟩ := also_miss diff room f i
      have bad := eq y z
      simp [committed,g,h] at bad
    | inr i =>
      have bad := eq (fun _ => a) (fun _ => b)
      simp [committed,diff.symm] at bad
  rw [all,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

#print axioms count_sum
#print axioms tag_count
#print axioms always_hit
#print axioms also_miss
#print axioms pair_open
end Reveal
