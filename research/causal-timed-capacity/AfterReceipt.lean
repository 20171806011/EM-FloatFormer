import PowerOrder
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U V : Supply} {T N t : ℕ}
variable {q : Policy X J} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def clipAt (T : ℕ) (q : Policy X J) : Policy X J := fun x t => q x (min t T)

omit [Fintype J] in
theorem track_frozen (V : Supply) (T : ℕ)
    (causal : ∀ t i j, same P t i j → q i t=q j t) :
    StopsReading P T (trackBoard V (clipAt T q)) := by
  intro t i j e
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : min t T≤min (t+1) T := by omega
    change advance _ (trackBoard _ _ i t) (q i (min (t+1) T))=
      advance _ (trackBoard _ _ j t) (q j (min (t+1) T))
    rw [ih (before e h),causal _ i j e]

omit [Fintype J] in
theorem spend_tail (V : Supply) (q : Policy X J) (i : X) (start : T≤t) :
    behind V (clipAt T q) i t≤behind V (clipAt T q) i T-(V t-V T) := by
  induction t,start using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rcases track_progress V (clipAt T q) i j with done|late
    · rw [done];omega
    have old : clipAt T q i j=clipAt T q i (j+1) := by
      simp [clipAt,min_eq_right le,min_eq_right (show T≤j+1 by omega)]
    rw [old,self_dist] at late
    have c := add_slots V j
    have prev := V.mono le
    omega

theorem finish_frozen (V : Supply) (time : T≤N)
    (causal : ∀ t i j, same P t i j → q i t=q j t)
    (done : ∀ x, q x T=ideal (P.goal x))
    (pay : ∀ x, behind V (clipAt T q) x T+V T≤V N) :
    ∃ z, EndOn P V N z ∧ StopsReading P T z := by
  have stop := track_frozen V T causal
  refine ⟨trackBoard V (clipAt T q),?_,stop⟩
  constructor
  · exact fun t x y h => stop t x y (before h (min_le_left _ _))
  · exact fun _ => rfl
  · exact fun x j _ => track_speed V _ x j
  intro x
  have h := spend_tail V q x time
  have cap := pay x
  have eq : behind V (clipAt T q) x N=0 := by omega
  have a := zero_dist_iff.mp eq
  exact a.trans (by rw [clipAt,min_eq_right time,done])

theorem gap_physical (A B : Board J) :
    gap (score (K:=K) A) (score B)≤(dist A B : K) := by
  have sum (C : Board J) : C.card=∑ j : J, ∑ c : Bool, if (j,c)∈C then 1 else 0 := by
    have aux := card_filter (fun p => p∈C) (univ : Board J)
    rw [Fintype.sum_prod_type,filter_mem_eq_inter,univ_inter] at aux
    exact aux
  rw [gap,dist,sum,sum,←sum_add_distrib,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  by_cases e : (j,true)∈A <;> by_cases f : (j,false)∈A <;>
    by_cases g : (j,true)∈B <;> by_cases h : (j,false)∈B <;>
    norm_num [score,mem_sdiff,e,f,g,h]

theorem project_hard (ok : EndOn P U T q) :
    SoftOn P U T (fun x t => score (K:=K) (q x t)) := by
  constructor
  · intro t x y e
    rw [ok.causal _ _ _ e]
  · intro x
    funext j
    simp [score,ok.init]
  · intro x t _ j
    rcases physical_three (K:=K) (q x t) j with a|a|a <;> rw [a] <;> constructor <;> norm_num
  · exact fun x t le => (gap_physical _ _).trans (Nat.cast_le.mpr (ok.speed x t le))
  intro x
  funext j
  rw [ok.done]
  cases g : P.goal x j <;> simp [score,target,signBit,belongs,g]

#print axioms track_frozen
#print axioms spend_tail
#print axioms finish_frozen
#print axioms gap_physical
#print axioms project_hard
end Reveal
