import Pricing
namespace Weave
open TapeGap
noncomputable section
variable {d m n L T k r w M : ℕ} {F : Word → Bool} {f : Colors m L}

theorem one_col (xs : Rows 1) : serial xs=col xs 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change List.ofFn a ++ serial xs=a 0 :: col xs 0
    rw [ih,List.ofFn_succ];simp

theorem solo {out : Word → Bool} :
    Solves 1 T F out ↔ ∀ x : Word, x.length=T → out x=F x := by
  have e (xs : Rows 1) : goal F xs=F (serial xs) := by
    rw [Bool.eq_iff_iff,goal_yes,one_col]
    exact ⟨fun a => a 0,fun a i => by rwa [Subsingleton.elim i 0]⟩
  constructor
  · intro g x l
    obtain ⟨xs,p,rfl⟩ := flat_exists (n:=T) (d:=1) x (by simpa using l)
    exact (g _ p).trans (e _)
  · intro g xs p
    exact (g _ (by rw [serial_len,p,Nat.mul_one])).trans (e xs).symm

theorem solo_min (h : Layout m L) (win : Windows f r) (len : k+2+r≤n)
    (count : (2*k+1)*(k+1)<m) (p : Det 1 (m+L+n) (target h f) w) :
    m*L+2+k+1≤w := by
  obtain ⟨V,_,D,s,o,cap,ok⟩ := p
  have eq : exactAt h f (m+L+n) D s o := solo.mp ok
  exact (autonomous_cost win len count eq).trans cap

theorem solo_max (h : Layout m L) (f : Colors m L) (cap : m*m+(m*L+2)≤w) :
    Det 1 (m+L+n) (target h f) w :=
  ⟨Extra m L,inferInstance,lifted h,copy (start h),output f,by rwa [count_extra],
    solo.mpr (autonomous_upper h f (by omega))⟩

theorem layout (M : ℕ) (p : 11637≤M) : Layout 7 (1661*M) := ⟨by decide,by omega⟩
def task (M : ℕ) (p : 11637≤M) : Word → Bool := target (layout M p) (color 7 1661 M)
def horizon (M : ℕ) := 7+1661*M+(2*M+3)

theorem family (cap : 11637≤M) (p : 0<d) :
    Band d (horizon M) (task M cap) (7*(1661*M)+1) 7 :=
  ring_band (layout M cap) (scenery (by decide) (by omega)) (by omega) (by omega) p

theorem solo_range (cap : 11637≤M) :
    (∀ w, Det 1 (horizon M) (task M cap) w → 7*(1661*M)+4≤w) ∧
    (∀ w, 7*(1661*M)+51≤w → Det 1 (horizon M) (task M cap) w) := by
  constructor
  · intro w p
    exact solo_min (layout M cap) (scenery (by decide) (by omega)) (k:=1) (n:=2*M+3)
      (by omega) (by decide) p
  · intro w p
    exact solo_max (layout M cap) _ (by omega)

def firstTask := task 184698 (by decide)
def secondTask := task 92349 (by decide)

theorem first_band (p : 0<d) : Band d 307152784 firstTask 2147483647 7 :=
  family (M:=184698) (by decide) p

theorem first_price :
    Price (Iid 1 307152784 firstTask) 31 ∧ Price (Det 1 307152784 firstTask) 32 := by
  obtain ⟨a,b⟩ := solo_range (M:=184698) (by decide)
  have c := (first_band (d:=1) (by decide)).iid
  exact ⟨price_of_interval (by decide) (fun w => (c w).mp) (fun w => (c w).mpr)
    (by decide) (by decide),price_of_interval (by decide) a b (by decide) (by decide)⟩

theorem erased (many : 2≤d) (few : d≤1073741824) :
    Price (Iid d 307152784 firstTask) (31*d) ∧ Price (Det d 307152784 firstTask) (31*d) :=
  below_dyadic (first_band (by omega)) (by decide) (by decide) many (by omega) (by decide)

theorem pair :
    Price (Iid 2 307152784 firstTask) 62 ∧ Price (Det 2 307152784 firstTask) 62 :=
  erased (by decide) (by decide)

theorem never_amplifies (p : 0<d) {b : ℕ} (paid : Iid d 307152784 firstTask (2^b)) :
    Det d 307152784 firstTask (2^(b+1)) :=
  one_bit_at_most (first_band p) (by decide) paid

theorem second_band (p : 0<d) : Band d 153576397 secondTask (2^30) 7 :=
  family (M:=92349) (by decide) p

theorem second_price (p : 0<d) :
    Price (Iid d 153576397 secondTask) (30*d+1) ∧
    Price (Det d 153576397 secondTask) (30*d+1) :=
  above_dyadic (second_band p) (by decide)

#print axioms one_col
#print axioms solo
#print axioms solo_min
#print axioms solo_max
#print axioms layout
#print axioms family
#print axioms solo_range
#print axioms first_band
#print axioms first_price
#print axioms erased
#print axioms pair
#print axioms never_amplifies
#print axioms second_band
#print axioms second_price
end
end Weave
