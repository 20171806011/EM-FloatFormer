import Census
namespace M6Closure
def menu (q : Nat) : List Nat :=
  ((List.range 16).map (normals 1 1 1)).filter (near q)
def qs : List Nat := [51,83,99,115]
theorem four_hard : qs.all (hard 1 1 1) = true := by decide
theorem exact_four_menus :
  qs.map menu = [[48,63],[80,95],[96,111],[112,127]] := by decide

def choices : List (List Nat) := [[51,83,99],[51,83,115],[51,99,115],[83,99,115]]
def banks : List (List Nat) := [[48,80,111],[48,80,112],[48,96,112],[80,96,112]]
def directTriple (queries bank : List Nat) :=
  (List.range 3).all fun i =>
    let q := queries[i]?.getD 0
    let h := bank[i]?.getD 0
    let r := q ^^^ h
    decide (wt r = 2) && decide (proj 1 1 1 h = 0) &&
    (List.range 128).all (fun x => dot q x == (dot h x ^^^ dot r x))
theorem triples_work :
  (List.range 4).all (fun i => directTriple (choices[i]?.getD []) (banks[i]?.getD [])) = true := by decide
def canTriple (dir : Nat) (qs' : List Nat) :=
  (menu (qs'[0]?.getD 0)).any (fun h =>
    (menu (qs'[1]?.getD 0)).any (fun k =>
      (menu (qs'[2]?.getD 0)).any (fun l =>
          dot (8*dir) h == 0 && dot (8*dir) k == 0 && dot (8*dir) l == 0 &&
          h != k && h != l && k != l && h ^^^ k != l)))
theorem no_common_translation :
  (List.range 15).all (fun j => !(choices.all (canTriple (j+1)))) = true := by decide

#print axioms four_hard
#print axioms exact_four_menus
#print axioms triples_work
#print axioms no_common_translation
end M6Closure
