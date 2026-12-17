import PanelAudit

/-! Generated certificates over the full joint record histograms. -/
namespace M7.PanelCertificates
open M7.MultiShared M7.PanelAudit
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace f2450_snr0_QPSK_full
def rows : Rows := [(0, 1), (2, 1), (3, 5), (4, 1), (6, 1), (7, 5), (8, 3), (11, 9), (12, 4), (13, 3), (14, 1), (15, 36), (19, 1), (21, 4), (22, 2), (23, 2), (24, 1), (27, 2), (29, 2), (30, 1), (31, 9), (33, 1), (35, 2), (36, 2), (37, 1), (38, 2), (39, 1), (42, 3), (43, 6), (44, 2), (47, 9), (48, 4), (49, 2), (50, 1), (51, 11), (53, 2), (55, 8), (57, 2), (58, 1), (59, 10), (60, 10), (61, 7), (62, 6), (63, 52), (64, 3), (65, 1), (67, 4), (71, 4), (75, 2), (76, 7), (77, 3), (78, 2), (79, 30), (81, 1), (84, 2), (85, 2), (86, 3), (87, 2), (90, 1), (93, 1), (94, 1), (95, 4), (98, 1), (99, 4), (102, 2), (105, 1), (106, 3), (107, 5), (108, 1), (109, 1), (110, 4), (111, 10), (112, 1), (113, 4), (114, 1), (115, 22), (116, 3), (117, 3), (118, 2), (119, 6), (121, 2), (123, 7), (124, 9), (125, 7), (126, 7), (127, 54)]
def hi := weights rows 0 7 1
def lo := weights rows 0 7 0
def down : List Segment := [(3, 3, -3), (2, 2, -3), (6, 2, -2), (2, 2, -1), (37, 1, -1), (1, 1, 0), (183, 0, 0)]
def up : List Segment := [(2, 3, -3), (2, 2, -3), (7, 2, -2), (35, 1, -1), (11, 0, -1), (177, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-12, -12) ++
      List.replicate 1 (-18, -6) ++
      List.replicate 1 (-24, 0) ++
      List.replicate 1 (-30, 5) ++
      List.replicate 1 (-35, 9) ++
      List.replicate 1 (-39, 13) ++
      List.replicate 1 (-43, 17) ++
      List.replicate 1 (-47, 21) ++
      List.replicate 1 (-51, 25) ++
      List.replicate 1 (-55, 29) ++
      List.replicate 1 (-59, 33) ++
      List.replicate 1 (-62, 36) ++
      List.replicate 1 (-65, 38) ++
      List.replicate 1 (-68, 40) ++
      List.replicate 1 (-70, 42) ++
      List.replicate 1 (-72, 44) ++
      List.replicate 1 (-74, 46) ++
      List.replicate 1 (-76, 48) ++
      List.replicate 1 (-78, 50) ++
      List.replicate 1 (-80, 52) ++
      List.replicate 1 (-82, 54) ++
      List.replicate 1 (-84, 56) ++
      List.replicate 1 (-86, 58) ++
      List.replicate 1 (-88, 60) ++
      List.replicate 1 (-90, 62) ++
      List.replicate 1 (-92, 64) ++
      List.replicate 1 (-94, 66) ++
      List.replicate 1 (-96, 68) ++
      List.replicate 1 (-98, 70) ++
      List.replicate 1 (-100, 72) ++
      List.replicate 1 (-102, 74) ++
      List.replicate 1 (-104, 76) ++
      List.replicate 1 (-106, 78) ++
      List.replicate 1 (-108, 80) ++
      List.replicate 1 (-110, 82) ++
      List.replicate 1 (-112, 84) ++
      List.replicate 1 (-114, 86) ++
      List.replicate 1 (-116, 88) ++
      List.replicate 1 (-118, 90) ++
      List.replicate 1 (-120, 92) ++
      List.replicate 1 (-122, 94) ++
      List.replicate 1 (-124, 96) ++
      List.replicate 1 (-126, 98) ++
      List.replicate 1 (-128, 100) ++
      List.replicate 1 (-130, 102) ++
      List.replicate 1 (-132, 104) ++
      List.replicate 1 (-134, 106) ++
      List.replicate 1 (-136, 107) ++
      List.replicate 1 (-138, 108) ++
      List.replicate 1 (-140, 109) ++
      List.replicate 1 (-141, 110) ++
      List.replicate 1 (-142, 111) ++
      List.replicate 1 (-142, 112) ++
      List.replicate 1 (-142, 113) ++
      List.replicate 1 (-142, 114) ++
      List.replicate 1 (-142, 115) ++
      List.replicate 178 (-142, 116)
theorem counts : (successes rows 0 7, successes rows 4 4) = (1008, 1020) := by rfl
theorem primal : curve (-12) hi lo = bounds :=
  (fastCurve_eq_curve (-12) hi lo).symm.trans (show fastCurve (-12) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-12) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr0_QPSK_full

namespace f2450_snr0_QPSK_host32
def rows : Rows := [(0, 1), (3, 1), (11, 1), (15, 2), (23, 1), (47, 2), (51, 1), (60, 1), (62, 2), (63, 3), (64, 1), (79, 1), (90, 1), (93, 1), (106, 2), (110, 1), (113, 2), (115, 2), (116, 1), (119, 1), (125, 1), (126, 1), (127, 2)]
def hi := weights rows 0 7 1
def lo := weights rows 0 7 0
def down : List Segment := [(2, 3, -2), (1, 2, 0), (2, 1, 0), (11, 0, 0)]
def up : List Segment := [(1, 2, -3), (5, 1, -1), (10, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (1, 1) ++
      List.replicate 1 (-4, 4) ++
      List.replicate 1 (-7, 6) ++
      List.replicate 1 (-9, 8) ++
      List.replicate 1 (-10, 10) ++
      List.replicate 1 (-11, 12) ++
      List.replicate 10 (-11, 13)
theorem counts : (successes rows 0 7, successes rows 4 4) = (64, 63) := by rfl
theorem primal : curve (1) hi lo = bounds :=
  (fastCurve_eq_curve (1) hi lo).symm.trans (show fastCurve (1) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (1) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr0_QPSK_host32

namespace f2450_snr10_QPSK_full
def rows : Rows := [(3, 9), (5, 1), (7, 5), (11, 7), (12, 1), (15, 72), (23, 3), (31, 10), (43, 5), (47, 15), (51, 15), (55, 9), (59, 10), (62, 2), (63, 108), (67, 2), (71, 1), (75, 4), (79, 31), (95, 6), (111, 10), (113, 1), (115, 12), (119, 10), (123, 9), (126, 3), (127, 111)]
def hi := weights rows 6 3 1
def lo := weights rows 6 3 0
def down : List Segment := [(9, 1, -1), (13, 0, -1), (179, 0, 0)]
def up : List Segment := [(11, 1, -1), (5, 0, -1), (185, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-5, -5) ++
      List.replicate 1 (-7, -3) ++
      List.replicate 1 (-9, -1) ++
      List.replicate 1 (-11, 1) ++
      List.replicate 1 (-13, 3) ++
      List.replicate 1 (-15, 5) ++
      List.replicate 1 (-17, 7) ++
      List.replicate 1 (-19, 9) ++
      List.replicate 1 (-21, 11) ++
      List.replicate 1 (-23, 13) ++
      List.replicate 1 (-24, 15) ++
      List.replicate 1 (-25, 17) ++
      List.replicate 1 (-26, 18) ++
      List.replicate 1 (-27, 19) ++
      List.replicate 1 (-28, 20) ++
      List.replicate 1 (-29, 21) ++
      List.replicate 1 (-30, 21) ++
      List.replicate 1 (-31, 21) ++
      List.replicate 1 (-32, 21) ++
      List.replicate 1 (-33, 21) ++
      List.replicate 1 (-34, 21) ++
      List.replicate 180 (-35, 21)
theorem counts : (successes rows 6 3, successes rows 7 7) = (1188, 1193) := by rfl
theorem primal : curve (-5) hi lo = bounds :=
  (fastCurve_eq_curve (-5) hi lo).symm.trans (show fastCurve (-5) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-5) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr10_QPSK_full

namespace f2450_snr10_QPSK_host32
def rows : Rows := [(3, 2), (15, 2), (31, 1), (43, 1), (55, 1), (62, 1), (63, 8), (79, 3), (95, 1), (111, 1), (115, 1), (119, 2), (127, 8)]
def hi := weights rows 6 3 1
def lo := weights rows 6 3 0
def down : List Segment := [(1, 1, -1), (1, 0, -1), (15, 0, 0)]
def up : List Segment := [(1, 1, -1), (2, 0, -1), (14, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-1, -1) ++
      List.replicate 1 (-3, 1) ++
      List.replicate 15 (-3, 2)
theorem counts : (successes rows 6 3, successes rows 7 7) = (80, 81) := by rfl
theorem primal : curve (-1) hi lo = bounds :=
  (fastCurve_eq_curve (-1) hi lo).symm.trans (show fastCurve (-1) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-1) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr10_QPSK_host32

namespace f2450_snr20_QPSK_full
def rows : Rows := [(7, 2), (11, 3), (15, 61), (55, 2), (63, 70), (75, 7), (79, 143), (115, 1), (119, 5), (123, 1), (127, 177)]
def hi := weights rows 0 2 1
def lo := weights rows 0 2 0
def down : List Segment := [(5, 1, -1), (3, 1, 0), (131, 0, 0)]
def up : List Segment := [(4, 1, -1), (1, 1, 0), (134, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (1, 1) ++
      List.replicate 1 (-1, 3) ++
      List.replicate 1 (-3, 5) ++
      List.replicate 1 (-5, 7) ++
      List.replicate 1 (-7, 8) ++
      List.replicate 1 (-8, 9) ++
      List.replicate 1 (-9, 9) ++
      List.replicate 1 (-10, 9) ++
      List.replicate 131 (-11, 9)
theorem counts : (successes rows 0 2, successes rows 2 2) = (1191, 1190) := by rfl
theorem primal : curve (1) hi lo = bounds :=
  (fastCurve_eq_curve (1) hi lo).symm.trans (show fastCurve (1) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (1) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr20_QPSK_full

namespace f2450_snr20_QPSK_host32
def rows : Rows := [(15, 2), (63, 3), (79, 11), (119, 1), (127, 15)]
def hi := weights rows 0 2 1
def lo := weights rows 0 2 0
def down : List Segment := [(1, 0, -1), (5, 0, 0)]
def up : List Segment := [(1, 1, 0), (5, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0) ++
      List.replicate 5 (0, 1)
theorem counts : (successes rows 0 2, successes rows 2 2) = (82, 82) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f2450_snr20_QPSK_host32

namespace f433_snr0_QPSK_full
def rows : Rows := [(12, 2), (15, 6), (17, 1), (20, 1), (23, 2), (29, 2), (30, 1), (31, 6), (42, 3), (43, 1), (46, 4), (47, 5), (50, 1), (51, 4), (53, 1), (55, 2), (57, 2), (58, 2), (59, 6), (60, 1), (61, 11), (62, 4), (63, 90), (67, 6), (68, 1), (69, 1), (75, 3), (76, 2), (78, 1), (79, 14), (84, 1), (85, 2), (87, 6), (92, 1), (93, 3), (94, 2), (95, 13), (98, 1), (103, 3), (106, 2), (107, 3), (110, 6), (111, 11), (114, 1), (115, 13), (117, 2), (118, 2), (119, 17), (120, 3), (122, 3), (123, 7), (124, 8), (125, 14), (126, 10), (127, 211)]
def hi := weights rows 4 7 1
def lo := weights rows 4 7 0
def down : List Segment := [(2, 2, -2), (3, 2, -1), (16, 1, -1), (21, 1, 0), (117, 0, 0)]
def up : List Segment := [(5, 2, -2), (1, 1, -2), (17, 1, -1), (27, 1, 0), (109, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-6, -6) ++
      List.replicate 1 (-10, -2) ++
      List.replicate 1 (-13, 2) ++
      List.replicate 1 (-16, 6) ++
      List.replicate 1 (-19, 10) ++
      List.replicate 1 (-22, 14) ++
      List.replicate 1 (-24, 16) ++
      List.replicate 1 (-26, 18) ++
      List.replicate 1 (-28, 20) ++
      List.replicate 1 (-30, 22) ++
      List.replicate 1 (-32, 24) ++
      List.replicate 1 (-34, 26) ++
      List.replicate 1 (-36, 28) ++
      List.replicate 1 (-38, 30) ++
      List.replicate 1 (-40, 32) ++
      List.replicate 1 (-42, 34) ++
      List.replicate 1 (-44, 36) ++
      List.replicate 1 (-46, 38) ++
      List.replicate 1 (-48, 40) ++
      List.replicate 1 (-50, 42) ++
      List.replicate 1 (-52, 44) ++
      List.replicate 1 (-53, 46) ++
      List.replicate 1 (-54, 48) ++
      List.replicate 1 (-55, 49) ++
      List.replicate 1 (-56, 50) ++
      List.replicate 1 (-57, 51) ++
      List.replicate 1 (-58, 52) ++
      List.replicate 1 (-59, 53) ++
      List.replicate 1 (-60, 54) ++
      List.replicate 1 (-61, 55) ++
      List.replicate 1 (-62, 56) ++
      List.replicate 1 (-63, 57) ++
      List.replicate 1 (-64, 58) ++
      List.replicate 1 (-65, 59) ++
      List.replicate 1 (-66, 60) ++
      List.replicate 1 (-67, 61) ++
      List.replicate 1 (-68, 62) ++
      List.replicate 1 (-69, 63) ++
      List.replicate 1 (-70, 64) ++
      List.replicate 1 (-71, 65) ++
      List.replicate 1 (-72, 66) ++
      List.replicate 1 (-73, 67) ++
      List.replicate 1 (-74, 68) ++
      List.replicate 1 (-74, 69) ++
      List.replicate 1 (-74, 70) ++
      List.replicate 1 (-74, 71) ++
      List.replicate 1 (-74, 72) ++
      List.replicate 1 (-74, 73) ++
      List.replicate 1 (-74, 74) ++
      List.replicate 1 (-74, 75) ++
      List.replicate 109 (-74, 76)
theorem counts : (successes rows 4 7, successes rows 7 7) = (1383, 1389) := by rfl
theorem primal : curve (-6) hi lo = bounds :=
  (fastCurve_eq_curve (-6) hi lo).symm.trans (show fastCurve (-6) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-6) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr0_QPSK_full

namespace f433_snr0_QPSK_host32
def rows : Rows := [(42, 1), (51, 1), (63, 3), (67, 2), (79, 2), (95, 1), (103, 1), (115, 1), (117, 1), (123, 1), (127, 18)]
def hi := weights rows 4 7 1
def lo := weights rows 4 7 0
def down : List Segment := [(1, 1, -2), (5, 0, 0)]
def up : List Segment := [(1, 2, -2), (1, 1, -2), (4, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-2, -2) ++
      List.replicate 1 (-3, 2) ++
      List.replicate 4 (-3, 3)
theorem counts : (successes rows 4 7, successes rows 7 7) = (82, 84) := by rfl
theorem primal : curve (-2) hi lo = bounds :=
  (fastCurve_eq_curve (-2) hi lo).symm.trans (show fastCurve (-2) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-2) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr0_QPSK_host32

namespace f433_snr10_QPSK_full
def rows : Rows := [(31, 1), (47, 1), (51, 1), (55, 1), (59, 1), (61, 1), (62, 1), (63, 205), (95, 3), (119, 1), (123, 1), (125, 2), (127, 253)]
def hi := weights rows 4 3 1
def lo := weights rows 4 3 0
def down : List Segment := [(4, 1, -1), (209, 0, 0)]
def up : List Segment := [(3, 1, -1), (1, 0, -1), (209, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (3, 3) ++
      List.replicate 1 (1, 5) ++
      List.replicate 1 (-1, 7) ++
      List.replicate 1 (-3, 9) ++
      List.replicate 209 (-4, 9)
theorem counts : (successes rows 4 3, successes rows 7 7) = (1409, 1406) := by rfl
theorem primal : curve (3) hi lo = bounds :=
  (fastCurve_eq_curve (3) hi lo).symm.trans (show fastCurve (3) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (3) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr10_QPSK_full

namespace f433_snr10_QPSK_host32
def rows : Rows := [(62, 1), (63, 11), (127, 20)]
def hi := weights rows 4 3 1
def lo := weights rows 4 3 0
def down : List Segment := [(13, 0, 0)]
def up : List Segment := [(2, 0, -1), (11, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (-1, -1) ++
      List.replicate 12 (-1, 0)
theorem counts : (successes rows 4 3, successes rows 7 7) = (95, 96) := by rfl
theorem primal : curve (-1) hi lo = bounds :=
  (fastCurve_eq_curve (-1) hi lo).symm.trans (show fastCurve (-1) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (-1) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr10_QPSK_host32

namespace f433_snr20_QPSK_full
def rows : Rows := [(63, 531)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (1593, 1593) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr20_QPSK_full

namespace f433_snr20_QPSK_host32
def rows : Rows := [(63, 32)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (96, 96) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f433_snr20_QPSK_host32

namespace f708_snr0_QPSK_full
def rows : Rows := [(0, 3), (2, 2), (3, 4), (4, 1), (5, 2), (6, 1), (8, 3), (9, 1), (10, 2), (11, 1), (12, 3), (13, 2), (14, 2), (15, 9), (19, 1), (20, 3), (21, 7), (22, 3), (23, 5), (24, 1), (25, 3), (27, 6), (28, 1), (29, 1), (30, 5), (31, 3), (33, 2), (34, 2), (35, 2), (37, 1), (38, 4), (39, 3), (40, 3), (41, 3), (42, 2), (43, 3), (44, 2), (46, 3), (47, 5), (48, 4), (49, 2), (50, 2), (51, 9), (52, 4), (53, 2), (54, 2), (55, 5), (56, 3), (57, 4), (58, 4), (59, 8), (60, 7), (61, 5), (62, 8), (63, 20), (64, 1), (65, 1), (66, 1), (67, 9), (68, 1), (69, 2), (70, 1), (71, 3), (74, 2), (75, 2), (76, 11), (77, 1), (78, 1), (79, 17), (81, 4), (82, 2), (83, 3), (84, 4), (85, 8), (86, 11), (87, 2), (88, 1), (89, 7), (90, 2), (91, 1), (92, 1), (93, 3), (94, 2), (95, 10), (96, 1), (98, 3), (99, 1), (100, 1), (101, 4), (102, 3), (103, 1), (104, 2), (105, 4), (106, 3), (107, 4), (108, 1), (110, 3), (111, 12), (112, 6), (113, 1), (114, 3), (115, 18), (116, 3), (117, 2), (118, 4), (119, 6), (120, 4), (121, 3), (122, 1), (123, 7), (124, 13), (125, 6), (126, 7), (127, 32)]
def hi := weights rows 0 6 1
def lo := weights rows 0 6 0
def down : List Segment := [(13, 2, -2), (6, 1, -2), (28, 1, -1), (6, 1, 0), (147, 0, 0)]
def up : List Segment := [(12, 2, -2), (13, 2, -1), (29, 1, -1), (18, 1, 0), (128, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0) ++
      List.replicate 1 (-4, 4) ++
      List.replicate 1 (-8, 8) ++
      List.replicate 1 (-12, 12) ++
      List.replicate 1 (-16, 16) ++
      List.replicate 1 (-20, 20) ++
      List.replicate 1 (-24, 24) ++
      List.replicate 1 (-28, 28) ++
      List.replicate 1 (-32, 32) ++
      List.replicate 1 (-36, 36) ++
      List.replicate 1 (-40, 40) ++
      List.replicate 1 (-44, 44) ++
      List.replicate 1 (-48, 47) ++
      List.replicate 1 (-52, 50) ++
      List.replicate 1 (-55, 53) ++
      List.replicate 1 (-58, 56) ++
      List.replicate 1 (-61, 59) ++
      List.replicate 1 (-64, 62) ++
      List.replicate 1 (-67, 65) ++
      List.replicate 1 (-69, 68) ++
      List.replicate 1 (-71, 71) ++
      List.replicate 1 (-73, 74) ++
      List.replicate 1 (-75, 77) ++
      List.replicate 1 (-77, 80) ++
      List.replicate 1 (-79, 83) ++
      List.replicate 1 (-81, 86) ++
      List.replicate 1 (-83, 88) ++
      List.replicate 1 (-85, 90) ++
      List.replicate 1 (-87, 92) ++
      List.replicate 1 (-89, 94) ++
      List.replicate 1 (-91, 96) ++
      List.replicate 1 (-93, 98) ++
      List.replicate 1 (-95, 100) ++
      List.replicate 1 (-97, 102) ++
      List.replicate 1 (-99, 104) ++
      List.replicate 1 (-101, 106) ++
      List.replicate 1 (-103, 108) ++
      List.replicate 1 (-105, 110) ++
      List.replicate 1 (-107, 112) ++
      List.replicate 1 (-109, 114) ++
      List.replicate 1 (-111, 116) ++
      List.replicate 1 (-113, 118) ++
      List.replicate 1 (-115, 120) ++
      List.replicate 1 (-117, 122) ++
      List.replicate 1 (-119, 124) ++
      List.replicate 1 (-121, 126) ++
      List.replicate 1 (-123, 128) ++
      List.replicate 1 (-124, 130) ++
      List.replicate 1 (-125, 132) ++
      List.replicate 1 (-126, 134) ++
      List.replicate 1 (-127, 136) ++
      List.replicate 1 (-128, 138) ++
      List.replicate 1 (-129, 140) ++
      List.replicate 1 (-130, 142) ++
      List.replicate 1 (-130, 143) ++
      List.replicate 1 (-130, 144) ++
      List.replicate 1 (-130, 145) ++
      List.replicate 1 (-130, 146) ++
      List.replicate 1 (-130, 147) ++
      List.replicate 1 (-130, 148) ++
      List.replicate 1 (-130, 149) ++
      List.replicate 1 (-130, 150) ++
      List.replicate 1 (-130, 151) ++
      List.replicate 1 (-130, 152) ++
      List.replicate 1 (-130, 153) ++
      List.replicate 1 (-130, 154) ++
      List.replicate 1 (-130, 155) ++
      List.replicate 1 (-130, 156) ++
      List.replicate 1 (-130, 157) ++
      List.replicate 1 (-130, 158) ++
      List.replicate 1 (-130, 159) ++
      List.replicate 1 (-130, 160) ++
      List.replicate 128 (-130, 161)
theorem counts : (successes rows 0 6, successes rows 6 6) = (862, 862) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr0_QPSK_full

namespace f708_snr0_QPSK_host32
def rows : Rows := [(8, 1), (10, 1), (11, 1), (12, 1), (21, 1), (23, 1), (28, 1), (30, 1), (31, 2), (49, 1), (60, 1), (62, 2), (67, 1), (79, 1), (81, 1), (84, 1), (85, 1), (89, 1), (93, 2), (98, 1), (101, 1), (114, 1), (115, 1), (116, 1), (118, 1), (123, 2), (126, 1), (127, 1)]
def hi := weights rows 0 6 1
def lo := weights rows 0 6 0
def down : List Segment := [(3, 1, -2), (4, 0, -1), (8, 0, 0)]
def up : List Segment := [(2, 2, -1), (2, 1, -1), (3, 1, 0), (8, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (5, 5) ++
      List.replicate 1 (2, 8) ++
      List.replicate 1 (-1, 11) ++
      List.replicate 1 (-3, 13) ++
      List.replicate 1 (-4, 14) ++
      List.replicate 1 (-5, 15) ++
      List.replicate 1 (-6, 16) ++
      List.replicate 8 (-6, 17)
theorem counts : (successes rows 0 6, successes rows 6 6) = (56, 51) := by rfl
theorem primal : curve (5) hi lo = bounds :=
  (fastCurve_eq_curve (5) hi lo).symm.trans (show fastCurve (5) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (5) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr0_QPSK_host32

namespace f708_snr10_QPSK_full
def rows : Rows := [(3, 1), (7, 1), (14, 1), (15, 11), (22, 1), (23, 3), (31, 3), (43, 1), (47, 3), (51, 2), (55, 2), (60, 2), (62, 1), (63, 223), (67, 1), (79, 4), (87, 1), (95, 7), (107, 2), (111, 6), (115, 3), (119, 1), (123, 1), (125, 1), (126, 1), (127, 189)]
def hi := weights rows 1 7 1
def lo := weights rows 1 7 0
def down : List Segment := [(2, 2, -2), (3, 1, -2), (4, 1, -1), (2, 0, -1), (207, 0, 0)]
def up : List Segment := [(1, 2, -2), (1, 1, -2), (3, 1, -1), (4, 1, 0), (209, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (4, 4) ++
      List.replicate 1 (0, 8) ++
      List.replicate 1 (-4, 10) ++
      List.replicate 1 (-7, 12) ++
      List.replicate 1 (-10, 14) ++
      List.replicate 1 (-12, 15) ++
      List.replicate 1 (-14, 16) ++
      List.replicate 1 (-16, 17) ++
      List.replicate 1 (-18, 18) ++
      List.replicate 1 (-20, 19) ++
      List.replicate 208 (-21, 19)
theorem counts : (successes rows 1 7, successes rows 5 5) = (1372, 1368) := by rfl
theorem primal : curve (4) hi lo = bounds :=
  (fastCurve_eq_curve (4) hi lo).symm.trans (show fastCurve (4) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (4) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr10_QPSK_full

namespace f708_snr10_QPSK_host32
def rows : Rows := [(55, 1), (63, 14), (67, 1), (95, 1), (111, 1), (127, 14)]
def hi := weights rows 1 7 1
def lo := weights rows 1 7 0
def down : List Segment := [(1, 1, -1), (1, 0, -1), (14, 0, 0)]
def up : List Segment := [(1, 1, -1), (15, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0) ++
      List.replicate 15 (-2, 1)
theorem counts : (successes rows 1 7, successes rows 5 5) = (93, 93) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr10_QPSK_host32

namespace f708_snr20_QPSK_full
def rows : Rows := [(63, 472)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (1416, 1416) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr20_QPSK_full

namespace f708_snr20_QPSK_host32
def rows : Rows := [(63, 32)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (96, 96) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end f708_snr20_QPSK_host32

namespace ofdm_full
def rows : Rows := [(0, 1), (1, 1), (10, 1), (15, 3), (29, 1), (30, 1), (31, 2), (40, 1), (47, 2), (51, 1), (52, 1), (54, 1), (59, 2), (60, 1), (61, 4), (63, 45), (95, 2), (97, 1), (119, 1), (122, 1), (123, 5), (125, 1), (127, 41)]
def hi := weights rows 0 6 1
def lo := weights rows 0 6 0
def down : List Segment := [(7, 1, -1), (46, 0, 0)]
def up : List Segment := [(2, 1, -2), (1, 1, -1), (4, 0, -1), (46, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (6, 6) ++
      List.replicate 1 (4, 9) ++
      List.replicate 1 (2, 11) ++
      List.replicate 1 (0, 13) ++
      List.replicate 1 (-2, 14) ++
      List.replicate 1 (-4, 15) ++
      List.replicate 1 (-6, 16) ++
      List.replicate 46 (-7, 16)
theorem counts : (successes rows 0 6, successes rows 4 4) = (332, 326) := by rfl
theorem primal : curve (6) hi lo = bounds :=
  (fastCurve_eq_curve (6) hi lo).symm.trans (show fastCurve (6) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (6) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end ofdm_full

namespace ofdm_host32
def rows : Rows := [(59, 1), (61, 3), (63, 17), (122, 1), (123, 2), (127, 8)]
def hi := weights rows 0 6 1
def lo := weights rows 0 6 0
def down : List Segment := [(3, 1, 0), (9, 0, 0)]
def up : List Segment := [(2, 0, -1), (10, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (3, 3) ++
      List.replicate 1 (2, 4) ++
      List.replicate 1 (1, 4) ++
      List.replicate 9 (0, 4)
theorem counts : (successes rows 0 6, successes rows 4 4) = (94, 91) := by rfl
theorem primal : curve (3) hi lo = bounds :=
  (fastCurve_eq_curve (3) hi lo).symm.trans (show fastCurve (3) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (3) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end ofdm_host32

namespace pluto_full
def rows : Rows := [(63, 560)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (1680, 1680) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end pluto_full

namespace pluto_host32
def rows : Rows := [(63, 32)]
def hi := weights rows 0 4 1
def lo := weights rows 0 4 0
def down : List Segment := [(1, 0, 0)]
def up : List Segment := [(1, 0, 0)]
def bounds : List (Int × Int) :=
      List.replicate 1 (0, 0)
theorem counts : (successes rows 0 4, successes rows 0 0) = (96, 96) := by rfl
theorem primal : curve (0) hi lo = bounds :=
  (fastCurve_eq_curve (0) hi lo).symm.trans (show fastCurve (0) hi lo = bounds from rfl)
theorem dual : (legalPrices down && legalPrices up) = true ∧
    dualCurve (0) hi lo down up = bounds := ⟨by rfl, by rfl⟩
#print axioms counts
#print axioms primal
#print axioms dual
end pluto_host32

end M7.PanelCertificates
