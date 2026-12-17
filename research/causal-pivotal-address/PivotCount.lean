import PivotGame
namespace Pivotal

def guess (c : Site) := match c with
  | .pay _ a => a
  | .sel _ => 0

def decode (P : Policy) (z : Nat) : Answers := fun i => guess (P.cite z i)

theorem site_cap (G : Game) (x h i : Nat) (s : Site) :
    (changes G x h i s).toNat ≤ (G.bad h).toNat + matchBit (G.A x i) (guess s) := by
  cases s with
  | pay j a =>
    simp only [changes,guess,matchBit]
    by_cases e : G.A x i=a
    · rw [e];cases decide (i=j) <;> simp
    · simp [e]
  | sel c => simp only [changes];cases G.bad h <;> cases G.trigger x h i c <;> simp

theorem near_cap (m t : Nat) (a g : Answers) :
    hits m a g ≤ t + m*near m (t+1) a g := by
  have := hit_cap m a g
  unfold near;split <;> simp <;> omega

theorem layer_count {G : Game} {P : Policy} {M t L : Nat}
    (f : fits G P M) (l : Sparse G.N G.m (t+1) L G.A)
    (h : Nat) (s : h<G.H) :
    sigma G.N (fun x => hits G.m (G.A x) (decode P (P.tag x h))) ≤
      G.N*t + G.m*(M*L) := by
  have w (x : Nat) (p : x<G.N) :
      hits G.m (G.A x) (decode P (P.tag x h)) ≤
      t + G.m*sigma M (fun z => near G.m (t+1) (G.A x) (decode P z)) := by
    apply Nat.le_trans (near_cap _ _ _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (item (f _ _ p s)
      (fun z => near G.m (t+1) (G.A x) (decode P z)))) _
  have v := mono w
  rw [unionSum,constant,linear,exchange] at v
  have u := mono (n:=M) (fun z _ => l (decode P z))
  rw [constant] at u
  exact Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _)

theorem changes_cap {G : Game} {P : Policy} {M t L : Nat}
    (f : fits G P M) (l : Sparse G.N G.m (t+1) L G.A) :
    sigma G.H (fun h => sigma G.N (fun x =>
      sigma G.m (fun i => (changes G x h i (P.cite (P.tag x h) i)).toNat))) ≤
    (G.N*G.m) * sigma G.H (fun h => (G.bad h).toNat) +
    G.H*(G.N*t + G.m*(M*L)) := by
  have c (h : Nat) (s : h<G.H) :
      sigma G.N (fun x => sigma G.m (fun i => (changes G x h i (P.cite (P.tag x h) i)).toNat)) ≤
      (G.N*G.m)*(G.bad h).toNat + (G.N*t + G.m*(M*L)) := by
    have v (x : Nat) (_ : x<G.N) :
      sigma G.m (fun i => (changes G x h i (P.cite (P.tag x h) i)).toNat) ≤
      G.m*(G.bad h).toNat + hits G.m (G.A x) (decode P (P.tag x h)) := by
      have u := mono (n:=G.m) (fun i _ => site_cap G x h i (P.cite (P.tag x h) i))
      rw [unionSum,constant] at u
      exact u
    have w := mono v
    rw [unionSum,constant,←Nat.mul_assoc] at w
    exact Nat.le_trans w (Nat.add_le_add_left (layer_count f l h s) _)
  have z := mono c
  rw [unionSum,linear,constant] at z
  exact z

theorem audit_cap {G : Game} {P : Policy} {M t L : Nat}
    (f : fits G P M) (l : Sparse G.N G.m (t+1) L G.A) :
    total G P ≤ G.H*(G.N*(G.m*12)) +
    8*((G.N*G.m) * sigma G.H (fun h => (G.bad h).toNat) +
    G.H*(G.N*t + G.m*(M*L))) := by
  simp only [total,audit,unionSum,constant,linear]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (changes_cap f l)) _

end Pivotal

#print axioms Pivotal.site_cap
#print axioms Pivotal.near_cap
#print axioms Pivotal.layer_count
#print axioms Pivotal.changes_cap
#print axioms Pivotal.audit_cap
