import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B139 : Matrix 8 := fromRows 8 #[166, 73, 17, 18, 140, 65, 34, 17]

def tags139_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK139_2 : checkFootprintTags B139 2 tags139_2 = true := by decide +kernel
theorem labelsOK139_2 : checkTagLabels models2 tags139_2 = true := by decide +kernel

def tags139_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [0, 5, 4]), (0, [0, 4, 6]), (3, [7, 0, 4]), (3, [5, 0, 6]), (3, [0, 5, 7]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [4, 7, 1]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [4, 3, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [4, 7, 5]), (1, [4, 7, 6]), (1, [5, 6, 7])]
theorem tagsOK139_3 : checkFootprintTags B139 3 tags139_3 = true := by decide +kernel
theorem labelsOK139_3 : checkTagLabels models3 tags139_3 = true := by decide +kernel

def tags139_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (13, [0, 7, 4, 1]), (30, [0, 6, 1, 5]), (11, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [0, 2, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (30, [0, 4, 2, 7]), (13, [0, 5, 6, 2]), (11, [0, 2, 5, 7]), (3, [0, 2, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (13, [4, 7, 0, 3]), (3, [5, 0, 6, 3]), (3, [0, 5, 7, 3]), (1, [0, 7, 3, 6]), (3, [5, 0, 6, 4]), (13, [0, 7, 4, 5]), (3, [7, 0, 4, 6]), (13, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [4, 2, 7, 1]), (3, [6, 1, 5, 2]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (13, [3, 4, 7, 1]), (13, [1, 6, 5, 3]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (1, [4, 7, 1, 5]), (12, [1, 4, 7, 6]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (11, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (3, [4, 2, 7, 5]), (3, [4, 2, 7, 6]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (3, [4, 3, 7, 5]), (3, [4, 3, 7, 6]), (1, [5, 6, 3, 7]), (12, [4, 5, 6, 7])]
theorem tagsOK139_4 : checkFootprintTags B139 4 tags139_4 = true := by decide +kernel
theorem labelsOK139_4 : checkTagLabels models4 tags139_4 = true := by decide +kernel

def tags139_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (3308, [0, 4, 3, 1, 2, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1101, [0, 1, 3, 2, 5, 7]), (1109, [0, 1, 3, 6, 2, 7]), (3298, [0, 6, 2, 4, 1, 5]), (1118, [0, 4, 2, 7, 1, 5]), (3298, [0, 4, 1, 6, 2, 7]), (1118, [0, 6, 1, 5, 2, 7]), (3298, [1, 5, 3, 4, 0, 6]), (1260, [0, 3, 4, 7, 1, 5]), (1260, [1, 4, 7, 0, 3, 6]), (1197, [0, 1, 6, 5, 3, 7]), (3298, [0, 6, 7, 4, 1, 5]), (1196, [4, 5, 0, 2, 6, 3]), (1182, [0, 4, 2, 7, 3, 5]), (94, [4, 0, 2, 7, 3, 6]), (77, [0, 5, 6, 2, 7, 3]), (3298, [0, 4, 5, 6, 2, 7]), (1196, [4, 5, 0, 7, 6, 3]), (1196, [4, 6, 1, 3, 5, 2]), (77, [4, 3, 1, 2, 7, 5]), (1110, [4, 1, 3, 6, 2, 7]), (13, [1, 6, 5, 3, 2, 7]), (1108, [4, 6, 1, 5, 2, 7]), (1196, [4, 6, 1, 3, 5, 7]), (1100, [4, 5, 6, 2, 3, 7])]
theorem tagsOK139_6 : checkFootprintTags B139 6 tags139_6 = true := by decide +kernel
theorem labelsOK139_6 : checkTagLabels models6 tags139_6 = true := by decide +kernel


theorem score139_0 : Erdos23Certificate89H8.block0 B139 = (-21796682915108344320000000000000) := by decide +kernel


theorem score139_1 : fastTagged1 B139 tags139_4 + 0 = (1856321752826791122310400054400) := by decide +kernel


theorem score139_2 : Erdos23Certificate89H8.independentPairScore B139 + (tg3 B139 tags139_6 + 0) = (0) := by decide +kernel


theorem score139_3 : fastTagged4 B139 tags139_4 + 0 = (294019019257961510683741475520) := by decide +kernel


theorem score139_4 : taggedBlock4 B139 tags139_6 = (0) := by decide +kernel


theorem score139_5 : Erdos23Certificate89H8.block5 B139 = (-318543786906871680000000000000) := by decide +kernel


theorem score139_6 : taggedBlock6 B139 tags139_6 = (18529261254928116000000000000000) := by decide +kernel


theorem score139_7 : taggedBlock7 B139 tags139_6 = (0) := by decide +kernel


theorem score139_8 : fastTagged15 B139 tags139_4 + 0 = (14655750461769213460144859051520) := by decide +kernel


theorem score139_9 : taggedBlock9 B139 tags139_6 = (14961594320015001120000000000000) := by decide +kernel


theorem score139_10 : fastTagged21 B139 tags139_4 + 0 = (4893193394744221500522169996800) := by decide +kernel


theorem score139_11 : taggedBlock11 B139 tags139_6 = (-20608515005551184682354827520000) := by decide +kernel


theorem score139_12 : taggedBlock12 B139 tags139_6 = (-16184284487951165393710529088000) := by decide +kernel


theorem score139_13 : memoGram29 B139 tags139_3 + 0 = (-3041893831698029826096981494400) := by decide +kernel


theorem score139_14 : fusedGram30 B139 tags139_4 + 0 = (7021618653545288546785870164480) := by decide +kernel


theorem score139_15 : fastTagged31 B139 tags139_4 + 0 = (4490879049186009707085882629760) := by decide +kernel


theorem score139_16 : taggedBlock16 B139 tags139_6 = (111573100195850237163690240000) := by decide +kernel


theorem score139_17 : memoGram37 B139 tags139_3 + 0 = (9438229556794914985316598652800) := by decide +kernel


theorem score139_18 : taggedBlock18 B139 tags139_6 = (744648194692100160000000000000) := by decide +kernel


theorem score139_19 : fastTagged43 B139 tags139_4 + 0 = (2225411756527210031312421120000) := by decide +kernel


theorem score139_20 : taggedBlock20 B139 tags139_6 = (-12117899875180397760000000000000) := by decide +kernel


theorem score139_21 : memoGram48 B139 tags139_3 + 0 = (11266922945494277660679194083200) := by decide +kernel


theorem score139_22 : quadFast49 B139 tags139_2 + 0 = (-407926400677560265808393856000) := by decide +kernel


theorem score139_23 : taggedBlock23 B139 tags139_6 = (-1913639913880833600000000000000) := by decide +kernel


theorem score139_24 : memoGram51 B139 tags139_2 + 0 = (-1599485697451677344789541600000) := by decide +kernel


theorem score139_25 : Erdos23Certificate89H8.block25 B139 = (-11791598419118770560000000000000) := by decide +kernel


theorem score139_26 : taggedBlock26 B139 tags139_6 = (0) := by decide +kernel


theorem score139_27 : Erdos23Certificate89H8.compressedBlock27 B139 = (-826402092707600640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked139 : score (Erdos23Enumeration.matrix 8 0x2310713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B139 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B139 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B139 x y = Erdos23Certificate89H8Core.B139 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B139 symmetric Erdos23Certificate89H8Core.tags139_2  Erdos23Certificate89H8Core.tags139_3  Erdos23Certificate89H8Core.tags139_4  Erdos23Certificate89H8Core.tags139_6
    Erdos23Certificate89H8Core.tagsOK139_2 Erdos23Certificate89H8Core.labelsOK139_2 Erdos23Certificate89H8Core.tagsOK139_3 Erdos23Certificate89H8Core.labelsOK139_3 Erdos23Certificate89H8Core.tagsOK139_4 Erdos23Certificate89H8Core.labelsOK139_4 Erdos23Certificate89H8Core.tagsOK139_6 Erdos23Certificate89H8Core.labelsOK139_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score139_0, Erdos23Certificate89H8Core.score139_1, Erdos23Certificate89H8Core.score139_2, Erdos23Certificate89H8Core.score139_3, Erdos23Certificate89H8Core.score139_4, Erdos23Certificate89H8Core.score139_5, Erdos23Certificate89H8Core.score139_6, Erdos23Certificate89H8Core.score139_7, Erdos23Certificate89H8Core.score139_8, Erdos23Certificate89H8Core.score139_9, Erdos23Certificate89H8Core.score139_10, Erdos23Certificate89H8Core.score139_11, Erdos23Certificate89H8Core.score139_12, Erdos23Certificate89H8Core.score139_13, Erdos23Certificate89H8Core.score139_14, Erdos23Certificate89H8Core.score139_15, Erdos23Certificate89H8Core.score139_16, Erdos23Certificate89H8Core.score139_17, Erdos23Certificate89H8Core.score139_18, Erdos23Certificate89H8Core.score139_19, Erdos23Certificate89H8Core.score139_20, Erdos23Certificate89H8Core.score139_21, Erdos23Certificate89H8Core.score139_22, Erdos23Certificate89H8Core.score139_23, Erdos23Certificate89H8Core.score139_24, Erdos23Certificate89H8Core.score139_25, Erdos23Certificate89H8Core.score139_26, Erdos23Certificate89H8Core.score139_27]
  decide +kernel

end Erdos23Certificate89H8
