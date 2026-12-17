import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sym
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace Q12WidthKernel
open Finset
abbrev Bit := ZMod 2
variable {V : Type*} [DecidableEq V]

def edge (B : Sym2 V → Bit) (x y : V) : Bit := B s(x,y)
def clique (B : Sym2 V → Bit) (S : Finset V) : Bit := ∑ e ∈ S.sym2, B e
def NoLoops (B : Sym2 V → Bit) : Prop := ∀ x : V, edge B x x=0
def Kernel (B : Sym2 V → Bit) (k : ℕ) : Prop := ∀ S : Finset V, S.card=k → clique B S=0

theorem bit_cancel (x : Bit) : x+x=0 := by
  rw [← two_mul,show (2:Bit)=0 from ZMod.natCast_self 2,zero_mul]

theorem bit_eq_of_add_zero {x y : Bit} (h : x+y=0) : x=y := by
  calc
    x=x+(y+y) := by rw [bit_cancel,add_zero]
    _=(x+y)+y := by ring
    _=y := by rw [h,zero_add]

omit [DecidableEq V] in
theorem edge_comm (B : Sym2 V → Bit) (x y : V) : edge B x y=edge B y x := by
  unfold edge
  rw [Sym2.eq_swap]

theorem clique_insert (B : Sym2 V → Bit) (hB : NoLoops B) (x : V) (S : Finset V) (hx : x∉S) :
    clique B (insert x S)=clique B S+∑ y ∈ S, edge B x y := by
  unfold clique
  rw [sym2_insert, sum_union (by simp [Finset.disjoint_left,hx])]
  have K : ((insert x S).image fun b => s(x,b)) = (insert x S).map (Sym2.mkEmbedding x) := by
    rw [map_eq_image]; rfl
  rw [K,sum_map,sum_insert hx]
  change edge B x x+(∑ y ∈ S, edge B x y)+_ = _
  rw [hB x,zero_add,add_comm]

theorem zero_star_difference (B : Sym2 V → Bit) (hB : NoLoops B)
    (k : ℕ) (hK : Kernel B k) (u v : V) (S : Finset V)
    (hs : S.card+1=k) (hu : u∉S) (hv : v∉S) :
    (∑ x ∈ S, (edge B u x+edge B v x))=0 := by
  have e := hK (insert u S) (by rw [card_insert_of_notMem hu,hs])
  have f := hK (insert v S) (by rw [card_insert_of_notMem hv,hs])
  rw [clique_insert B hB _ _ hu] at e
  rw [clique_insert B hB _ _ hv] at f
  have z : (∑ x ∈ S, edge B u x)=(∑ x ∈ S, edge B v x) := by
    exact add_left_cancel (e.trans f.symm)
  rw [sum_add_distrib,z,bit_cancel]

theorem four_distinct_rectangle [Fintype V] (B : Sym2 V → Bit) (hB : NoLoops B) (k : ℕ)
    (hk : 2≤k) (hn : k+2≤Fintype.card V) (hK : Kernel B k)
    (u v x y : V) (huv : u≠v) (hux : u≠x) (huy : u≠y)
    (hvx : v≠x) (hvy : v≠y) (hxy : x≠y) :
    edge B u x+edge B v x=edge B u y+edge B v y := by
  classical
  let A : Finset V := {u,v,x,y}
  have A4 : A.card=4 := by simp [A,huv,hux,huy,hvx,hvy,hxy]
  have C : k-2≤((univ : Finset V)\A).card := by
    rw [card_sdiff_of_subset (subset_univ A),card_univ,A4]
    omega
  obtain ⟨T,hT,t⟩ := exists_subset_card_eq C
  have fresh (z : V) (hz : z∈A) : z∉T := by
    intro g
    exact (mem_sdiff.mp (hT g)).2 hz
  have U : u∉T := fresh u (by simp [A])
  have V' : v∉T := fresh v (by simp [A])
  have X : x∉T := fresh x (by simp [A])
  have Y : y∉T := fresh y (by simp [A])
  have Xsz : (insert x T).card+1=k := by rw [card_insert_of_notMem X,t]; omega
  have Ysz : (insert y T).card+1=k := by rw [card_insert_of_notMem Y,t]; omega
  have h1 := zero_star_difference B hB k hK u v (insert x T) Xsz
    (by simp [hux,U]) (by simp [hvx,V'])
  have h2 := zero_star_difference B hB k hK u v (insert y T) Ysz
    (by simp [huy,U]) (by simp [hvy,V'])
  rw [sum_insert X] at h1
  rw [sum_insert Y] at h2
  exact add_right_cancel (h1.trans h2.symm)

def tri (B : Sym2 V → Bit) (a x y : V) : Bit := edge B a x+edge B a y+edge B x y

omit [DecidableEq V] in
theorem tri_swap (B : Sym2 V → Bit) (a x y : V) : tri B a x y=tri B a y x := by
  simp only [tri,edge_comm B y x]
  ring

def Rects (B : Sym2 V → Bit) : Prop :=
  ∀ u v x y : V, u≠v → u≠x → u≠y → v≠x → v≠y → x≠y →
    edge B u x+edge B v x=edge B u y+edge B v y

theorem shared_vertex_triangle (B : Sym2 V → Bit) (hr : Rects B)
    (a x y z : V) (xa : x≠a) (ya : y≠a) (za : z≠a) (xy : x≠y) (xz : x≠z) :
    tri B a x y=tri B a x z := by
  by_cases h : y=z
  · rw [h]
  · have H := hr y z a x h ya xy.symm za xz.symm xa.symm
    rw [edge_comm B y a,edge_comm B z a,edge_comm B y x,edge_comm B z x] at H
    unfold tri
    calc
      _ = edge B a x + ((edge B a y + edge B a z) + edge B a z + edge B x y) := by
        rw [add_assoc (edge B a y),bit_cancel,add_zero]
        ring
      _ = edge B a x + ((edge B x y + edge B x z) + edge B a z + edge B x y) := by rw [H]
      _ = edge B a x + ((edge B x y + edge B x y) + edge B x z + edge B a z) := by ring
      _ = _ := by rw [bit_cancel,zero_add]; ring

theorem all_anchor_triangles_agree (B : Sym2 V → Bit) (hr : Rects B)
    (a b c x y : V) (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (xa : x≠a) (ya : y≠a) (xy : x≠y) :
    tri B a x y=tri B a b c := by
  by_cases xb : x=b
  · subst x
    exact shared_vertex_triangle B hr a b y c ba ya ca xy bc
  · calc
      _ = tri B a x b := shared_vertex_triangle B hr a x y b xa ya ba xy xb
      _ = tri B a b x := tri_swap B a x b
      _ = _ := shared_vertex_triangle B hr a b x c ba xa ca (Ne.symm xb) bc

theorem affine_cut_representation (B : Sym2 V → Bit) (hr : Rects B)
    (a b c : V) (ba : b≠a) (ca : c≠a) (bc : b≠c) :
    ∃ (g : V → Bit) (t : Bit), ∀ x y : V, x≠y → edge B x y=g x+g y+t := by
  let T := tri B a b c
  let G := fun x : V => if x=a then T else edge B a x
  refine ⟨G,T,fun x y h => ?_⟩
  by_cases xa : x=a
  · subst x
    simp only [G,ite_eq_left rfl,ite_eq_right h.symm]
    calc
      _ = edge B a y+(T+T) := by rw [bit_cancel,add_zero]
      _ = _ := by ring
  · by_cases ya : y=a
    · subst y
      simp only [G,ite_eq_left rfl,ite_eq_right xa,edge_comm B x a]
      rw [add_assoc,bit_cancel,add_zero]
    · have e := all_anchor_triangles_agree B hr a b c x y ba ca bc xa ya h
      change (edge B a x+edge B a y)+edge B x y=T at e
      simp only [G,ite_eq_right xa,ite_eq_right ya]
      rw [← e,← add_assoc,bit_cancel,zero_add]

#print axioms bit_cancel
#print axioms bit_eq_of_add_zero
#print axioms edge_comm
#print axioms clique_insert
#print axioms zero_star_difference
#print axioms four_distinct_rectangle
#print axioms tri_swap
#print axioms shared_vertex_triangle
#print axioms all_anchor_triangles_agree
#print axioms affine_cut_representation
end Q12WidthKernel
