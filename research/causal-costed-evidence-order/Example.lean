import Gates
import Lottery

noncomputable section
namespace Buy

def nA := mass (1/4) (4/5) (3/16) (5/32)
def hA := bad (1/4) (4/5) (5/32)
def nB := mass (1/4) (2/3) (7/32) (1/32)
def hB := bad (1/4) (2/3) (1/32)

def sureA (c : ℝ) := max (1/20-c) (23/360-29/15*c)
def sureB (c : ℝ) := max (1/18-c) (23/360-109/72*c)
def sureM (c : ℝ) := max (1/18-c) (23/360-533/360*c)
def bayesA (c : ℝ) (w z : Mat) :=
  ask (1/3) c c nA hA (rows (prizes (1/3) w z))
def bayesB (c : ℝ) (w z : Mat) :=
  ask (1/3) c c nB hB (cols (prizes (1/3) w z))

theorem gate_example :
    trial (1/3) (1/4) (4/5) (3/16) (5/32) = 1/20 ∧
    trial (1/3) (1/4) (2/3) (7/32) (1/32) = 1/18 ∧
    forced (1/4) (4/5) (3/16) (5/32) = 1/20 ∧
    forced (1/4) (2/3) (7/32) (1/32) = 1/48 := by
  norm_num [trial,forced,gain,mass,bad,Fin.sum_univ_three,max_def]

/-- The first two bounds use fixed first actions (with randomized stopping);
    the last one randomizes order and stops deterministically given it. -/
theorem example_lower (c : ℝ) (w z : Mat) (ok : audit nA hA nB hB w z) :
    23/360-29/15*c ≤ playA (1/3) c (2/3) w z ∧
    23/360-109/72*c ≤ playB (1/3) c (1/3) w z ∧
    23/360-533/360*c ≤ play (1/3) c (1/3) 1 0 w z := by
  obtain ⟨nn,n,h,m,g⟩ := ok
  have unit : ∑ i, rows w i = 1 := by rw [n]; norm_num [nA,mass,Fin.sum_univ_three]
  have bound (u s t : ℝ) := guarantee (r:=1/3) (c:=c) (u:=u) (s:=s) (t:=t) nn unit
  rw [n,h,m,g] at bound
  refine ⟨?_,?_,?_⟩
  · have p := bound (u:=1) (s:=2/3) (t:=0) (by norm_num) (by norm_num)
    norm_num [slope,play,nA,hA,nB,hB,mass,bad] at p
    linarith
  · have p := bound (u:=0) (s:=0) (t:=1/3) (by norm_num) (by norm_num)
    norm_num [slope,play,nA,hA,nB,hB,mass,bad] at p
    linarith
  · have p := bound (u:=1/3) (s:=1) (t:=0) (by norm_num) (by norm_num)
    norm_num [slope,nA,hA,nB,hB,mass,bad] at p
    linarith

/-- Knot-mass rows: x and y are the extra gross gains on A's nonhit
    and hit rows, respectively. v and t are the corresponding gains for B. -/
def tabA (x y : ℝ) : Fin 3 → Mix :=
  ![![1/20+2*x/3, 3/20-4*x/3, 2*x/3, 0],
    ![13/40+7*x/3, 3/8-14*x/3, 7*x/3, 0],
    ![y, 0, 3/40-3*y, 1/40+2*y]]
def tabB (v t : ℝ) : Fin 3 → Mix :=
  ![![1/12+32*v/35, 1/4-48*v/35, 0, 16*v/35],
    ![1/3+38*v/35, 1/16-57*v/35, 0, 19*v/35],
    ![0, 5/48+3*t, 1/6-6*t, 3*t]]

theorem fitA {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/40) (hy : 0 ≤ y) (hv : y ≤ 1/40) :
    fits (1/3) nA hA (tabA x y) := by
  refine ⟨?_,?_,?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [tabA] <;> linarith
  · funext i
    fin_cases i <;> norm_num [nA,mass,tabA,total,Fin.sum_univ_four] <;> ring
  · funext i
    fin_cases i <;> norm_num [hA,bad,tabA,merge,inner,knot,Fin.sum_univ_four] <;> ring

theorem fitB {v t : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/30) (ht : 0 ≤ t) (hl : t ≤ 1/40) :
    fits (1/3) nB hB (tabB v t) := by
  refine ⟨?_,?_,?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [tabB] <;> linarith
  · funext i
    fin_cases i <;> norm_num [nB,mass,tabB,total,Fin.sum_univ_four] <;> ring
  · funext i
    fin_cases i <;> norm_num [hB,bad,tabB,merge,inner,knot,Fin.sum_univ_four] <;> ring

theorem synchronized {x y v t : ℝ} (hx : x = 1/72+2*v/3-y/3)
    (ht : t = 1/120+2*y/3-v/3) (k : Fin 4) :
    (∑ i, tabA x y i k) = ∑ j, tabB v t j k := by
  fin_cases k <;> norm_num [tabA,tabB,Fin.sum_univ_three] <;> linarith

theorem askA (c x y : ℝ) :
    ask (1/3) c c nA hA (merge (tabA x y) (worth (1/3))) =
      1/20 + max 0 (x-9*c/10) + max 0 (y-c/10) - c := by
  norm_num [ask,nA,hA,mass,bad,tabA,merge,inner,worth,gain,Fin.sum_univ_three,
    Fin.sum_univ_four,max_def]
  split_ifs <;> linarith

theorem askB (c v t : ℝ) :
    ask (1/3) c c nB hB (merge (tabB v t) (worth (1/3))) =
      1/18 + max 0 (v-35*c/48) + max 0 (t-13*c/48) - c := by
  norm_num [ask,nB,hB,mass,bad,tabB,merge,inner,worth,gain,Fin.sum_univ_three,
    Fin.sum_univ_four,max_def]
  split_ifs <;> linarith

end Buy
end
#print axioms Buy.gate_example
#print axioms Buy.example_lower
#print axioms Buy.fitA
#print axioms Buy.fitB
#print axioms Buy.synchronized
#print axioms Buy.askA
#print axioms Buy.askB
