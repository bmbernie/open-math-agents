import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B323 : Matrix 8 := fromRows 8 #[6, 57, 25, 6, 6, 194, 32, 32]

def tags323_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK323_2 : checkFootprintTags B323 2 tags323_2 = true := by decide +kernel
theorem labelsOK323_2 : checkTagLabels models2 tags323_2 = true := by decide +kernel

def tags323_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (3, [5, 1, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK323_3 : checkFootprintTags B323 3 tags323_3 = true := by decide +kernel
theorem labelsOK323_3 : checkTagLabels models3 tags323_3 = true := by decide +kernel

def tags323_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [1, 5, 6, 0]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [5, 6, 0, 3]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (1, [5, 6, 0, 4]), (1, [5, 7, 0, 4]), (0, [0, 4, 6, 7]), (3, [5, 6, 7, 0]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 6, 2]), (3, [5, 1, 7, 2]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 5, 6, 3]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (13, [1, 5, 6, 4]), (13, [1, 5, 7, 4]), (1, [1, 4, 6, 7]), (11, [5, 1, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (12, [2, 5, 6, 3]), (12, [2, 5, 7, 3]), (1, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (1, [5, 6, 3, 4]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK323_4 : checkFootprintTags B323 4 tags323_4 = true := by decide +kernel
theorem labelsOK323_4 : checkTagLabels models4 tags323_4 = true := by decide +kernel

def tags323_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3298, [1, 2, 5, 6, 0, 3]), (3298, [1, 2, 5, 7, 0, 3]), (30, [0, 3, 1, 2, 6, 7]), (3298, [1, 2, 5, 6, 0, 4]), (3298, [1, 2, 5, 7, 0, 4]), (30, [0, 4, 1, 2, 6, 7]), (1110, [5, 0, 1, 2, 6, 7]), (1101, [1, 5, 6, 0, 3, 4]), (1101, [1, 5, 7, 0, 3, 4]), (11, [1, 0, 3, 4, 6, 7]), (1109, [1, 5, 6, 7, 0, 3]), (1109, [1, 5, 6, 7, 0, 4]), (1100, [2, 5, 6, 0, 3, 4]), (1100, [2, 5, 7, 0, 3, 4]), (11, [2, 0, 3, 4, 6, 7]), (1108, [2, 5, 6, 7, 0, 3]), (1108, [2, 5, 6, 7, 0, 4]), (3, [5, 6, 7, 0, 3, 4]), (3298, [1, 2, 5, 6, 3, 4]), (3298, [1, 2, 5, 7, 3, 4]), (30, [1, 2, 3, 4, 6, 7]), (1110, [5, 3, 1, 2, 6, 7]), (1110, [5, 4, 1, 2, 6, 7]), (1109, [1, 5, 6, 7, 3, 4]), (1108, [2, 5, 6, 7, 3, 4])]
theorem tagsOK323_6 : checkFootprintTags B323 6 tags323_6 = true := by decide +kernel
theorem labelsOK323_6 : checkTagLabels models6 tags323_6 = true := by decide +kernel


theorem score323_0 : Erdos23Certificate89H8.block0 B323 = (-8924626075477432320000000000000) := by decide +kernel


theorem score323_1 : fastTagged1 B323 tags323_4 + 0 = (1693872946648428918784807127040) := by decide +kernel


theorem score323_2 : Erdos23Certificate89H8.independentPairScore B323 + (tg3 B323 tags323_6 + 0) = (0) := by decide +kernel


theorem score323_3 : fastTagged4 B323 tags323_4 + 0 = (-559101409420987663646895420480) := by decide +kernel


theorem score323_4 : taggedBlock4 B323 tags323_6 = (0) := by decide +kernel


theorem score323_5 : Erdos23Certificate89H8.block5 B323 = (696644559708007680000000000000) := by decide +kernel


theorem score323_6 : taggedBlock6 B323 tags323_6 = (-3968522983508902155794274048000) := by decide +kernel


theorem score323_7 : taggedBlock7 B323 tags323_6 = (0) := by decide +kernel


theorem score323_8 : fastTagged15 B323 tags323_4 + 0 = (-2744147956412073554862480783360) := by decide +kernel


theorem score323_9 : taggedBlock9 B323 tags323_6 = (121915370795039680320000000000000) := by decide +kernel


theorem score323_10 : fastTagged21 B323 tags323_4 + 0 = (-16782089317527811321019273760000) := by decide +kernel


theorem score323_11 : taggedBlock11 B323 tags323_6 = (-79308233316577070885349946368000) := by decide +kernel


theorem score323_12 : taggedBlock12 B323 tags323_6 = (0) := by decide +kernel


theorem score323_13 : fastTagged29 B323 tags323_3 + 0 = (4189097451935516480231275958400) := by decide +kernel


theorem score323_14 : fastTagged30 B323 tags323_4 + 0 = (22988186411944986517937441771520) := by decide +kernel


theorem score323_15 : fastTagged31 B323 tags323_4 + 0 = (1114026538845729470636537533440) := by decide +kernel


theorem score323_16 : taggedBlock16 B323 tags323_6 = (-12966152505738666526814417280000) := by decide +kernel


theorem score323_17 : fastTagged37 B323 tags323_3 + 0 = (-31410079766905874636905608412800) := by decide +kernel


theorem score323_18 : taggedBlock18 B323 tags323_6 = (-9205721744446846080000000000000) := by decide +kernel


theorem score323_19 : fastTagged43 B323 tags323_4 + 0 = (29440561189770761308998797468160) := by decide +kernel


theorem score323_20 : taggedBlock20 B323 tags323_6 = (-5425633588819530240000000000000) := by decide +kernel


theorem score323_21 : fastTagged48 B323 tags323_3 + 0 = (-5398120476726059968299125712000) := by decide +kernel


theorem score323_22 : fastTagged49 B323 tags323_2 + 0 = (-6272306878532774253954018624000) := by decide +kernel


theorem score323_23 : taggedBlock23 B323 tags323_6 = (0) := by decide +kernel


theorem score323_24 : fastTagged51 B323 tags323_2 + 0 = (1349017449415891930466358336000) := by decide +kernel


theorem score323_25 : Erdos23Certificate89H8.block25 B323 = (-2362283627760080640000000000000) := by decide +kernel


theorem score323_26 : taggedBlock26 B323 tags323_6 = (0) := by decide +kernel


theorem score323_27 : Erdos23Certificate89H8.compressedBlock27 B323 = (-4975131164802321600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked323 : score (Erdos23Enumeration.matrix 8 0x41009b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B323 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B323 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B323 x y = Erdos23Certificate89H8Core.B323 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B323 symmetric Erdos23Certificate89H8Core.tags323_2  Erdos23Certificate89H8Core.tags323_3  Erdos23Certificate89H8Core.tags323_4  Erdos23Certificate89H8Core.tags323_6
    Erdos23Certificate89H8Core.tagsOK323_2 Erdos23Certificate89H8Core.labelsOK323_2 Erdos23Certificate89H8Core.tagsOK323_3 Erdos23Certificate89H8Core.labelsOK323_3 Erdos23Certificate89H8Core.tagsOK323_4 Erdos23Certificate89H8Core.labelsOK323_4 Erdos23Certificate89H8Core.tagsOK323_6 Erdos23Certificate89H8Core.labelsOK323_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score323_0, Erdos23Certificate89H8Core.score323_1, Erdos23Certificate89H8Core.score323_2, Erdos23Certificate89H8Core.score323_3, Erdos23Certificate89H8Core.score323_4, Erdos23Certificate89H8Core.score323_5, Erdos23Certificate89H8Core.score323_6, Erdos23Certificate89H8Core.score323_7, Erdos23Certificate89H8Core.score323_8, Erdos23Certificate89H8Core.score323_9, Erdos23Certificate89H8Core.score323_10, Erdos23Certificate89H8Core.score323_11, Erdos23Certificate89H8Core.score323_12, Erdos23Certificate89H8Core.score323_13, Erdos23Certificate89H8Core.score323_14, Erdos23Certificate89H8Core.score323_15, Erdos23Certificate89H8Core.score323_16, Erdos23Certificate89H8Core.score323_17, Erdos23Certificate89H8Core.score323_18, Erdos23Certificate89H8Core.score323_19, Erdos23Certificate89H8Core.score323_20, Erdos23Certificate89H8Core.score323_21, Erdos23Certificate89H8Core.score323_22, Erdos23Certificate89H8Core.score323_23, Erdos23Certificate89H8Core.score323_24, Erdos23Certificate89H8Core.score323_25, Erdos23Certificate89H8Core.score323_26, Erdos23Certificate89H8Core.score323_27]
  decide +kernel

end Erdos23Certificate89H8
