import Blowup
namespace Patch

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def ring32 (x : G) : Finset G :=
  ([{1,2,16,30,31},
    {0,2,3,17,31},
    {0,1,3,4,18},
    {1,2,4,5,19},
    {2,3,5,6,20},
    {3,4,6,7,21},
    {4,5,7,8,22},
    {5,6,8,9,23},
    {6,7,9,10,24},
    {7,8,10,11,25},
    {8,9,11,12,26},
    {9,10,12,13,27},
    {10,11,13,14,28},
    {11,12,14,15,29},
    {12,13,15,16,30},
    {13,14,16,17,31},
    {0,14,15,17,18},
    {1,15,16,18,19},
    {2,16,17,19,20},
    {3,17,18,20,21},
    {4,18,19,21,22},
    {5,19,20,22,23},
    {6,20,21,23,24},
    {7,21,22,24,25},
    {8,22,23,25,26},
    {9,23,24,26,27},
    {10,24,25,27,28},
    {11,25,26,28,29},
    {12,26,27,29,30},
    {13,27,28,30,31},
    {0,14,28,29,31},
    {0,1,15,29,30}] : List (Finset G)).getD x.val ∅

theorem ring32_regular : Regular ring32 := by
  constructor <;> decide +kernel

theorem ring32_narrow : Narrow ring32 5 := by
  unfold Narrow
  decide +kernel

def cube32 (x : G) : Finset G :=
  ([{16,17,18,20,24},
    {16,17,19,21,25},
    {16,18,19,22,26},
    {16,20,21,22,28},
    {16,24,25,26,28},
    {17,18,19,23,27},
    {17,20,21,23,29},
    {18,20,22,23,30},
    {19,21,22,23,31},
    {17,24,25,27,29},
    {18,24,26,27,30},
    {19,25,26,27,31},
    {20,24,28,29,30},
    {21,25,28,29,31},
    {22,26,28,30,31},
    {23,27,29,30,31},
    {0,1,2,3,4},
    {0,1,5,6,9},
    {0,2,5,7,10},
    {1,2,5,8,11},
    {0,3,6,7,12},
    {1,3,6,8,13},
    {2,3,7,8,14},
    {5,6,7,8,15},
    {0,4,9,10,12},
    {1,4,9,11,13},
    {2,4,10,11,14},
    {5,9,10,11,15},
    {3,4,12,13,14},
    {6,9,12,13,15},
    {7,10,12,14,15},
    {8,11,13,14,15}] : List (Finset G)).getD x.val ∅

theorem cube32_regular : Regular cube32 := by
  constructor <;> decide +kernel

theorem cube32_narrow : Narrow cube32 6 := by
  unfold Narrow
  decide +kernel

theorem cube32_dilates : Dilates cube32 := by
  unfold Dilates
  decide +kernel

#print axioms ring32_regular
#print axioms ring32_narrow
#print axioms cube32_regular
#print axioms cube32_narrow
#print axioms cube32_dilates
end Patch
