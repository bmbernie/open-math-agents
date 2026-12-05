import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B371 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 70, 137, 17, 32]

def tags371_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK371_2 : checkFootprintTags B371 2 tags371_2 = true := by decide +kernel
theorem labelsOK371_2 : checkTagLabels models2 tags371_2 = true := by decide +kernel

def tags371_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [5, 7, 4]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK371_3 : checkFootprintTags B371 3 tags371_3 = true := by decide +kernel
theorem labelsOK371_3 : checkTagLabels models3 tags371_3 = true := by decide +kernel

def tags371_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (11, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 6, 4, 5]), (3, [5, 0, 7, 4]), (3, [6, 0, 4, 7]), (13, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (12, [1, 5, 7, 4]), (3, [4, 1, 6, 7]), (1, [5, 7, 1, 6]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (3, [4, 2, 6, 7]), (1, [5, 7, 2, 6]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (1, [4, 6, 3, 7]), (3, [5, 3, 7, 6]), (12, [4, 5, 7, 6])]
theorem tagsOK371_4 : checkFootprintTags B371 4 tags371_4 = true := by decide +kernel
theorem labelsOK371_4 : checkTagLabels models4 tags371_4 = true := by decide +kernel

def tags371_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 5, 7, 1, 2]), (94, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 6, 5]), (3298, [0, 4, 5, 7, 1, 2]), (222, [0, 4, 1, 2, 6, 7]), (1101, [0, 5, 7, 1, 2, 6]), (3448, [0, 3, 4, 1, 6, 5]), (1182, [1, 5, 0, 3, 7, 4]), (94, [1, 6, 0, 4, 3, 7]), (1197, [0, 5, 3, 1, 7, 6]), (3298, [0, 4, 5, 7, 1, 6]), (3448, [0, 3, 4, 2, 6, 5]), (1182, [2, 5, 0, 3, 7, 4]), (94, [2, 6, 0, 4, 3, 7]), (1197, [0, 5, 3, 2, 7, 6]), (3298, [0, 4, 5, 7, 2, 6]), (1110, [5, 6, 0, 4, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (3298, [3, 4, 5, 7, 1, 2]), (94, [4, 3, 1, 2, 6, 7]), (77, [3, 5, 7, 1, 2, 6]), (1100, [4, 5, 7, 1, 2, 6]), (1196, [4, 5, 3, 1, 7, 6]), (1196, [4, 5, 3, 2, 7, 6])]
theorem tagsOK371_6 : checkFootprintTags B371 6 tags371_6 = true := by decide +kernel
theorem labelsOK371_6 : checkTagLabels models6 tags371_6 = true := by decide +kernel


theorem score371_0 : Erdos23Certificate89H8.block0 B371 = (-34668739754739256320000000000000) := by decide +kernel


theorem score371_1 : fastTagged1 B371 tags371_4 + 0 = (19769749381558199663004500815680) := by decide +kernel


theorem score371_2 : Erdos23Certificate89H8.independentPairScore B371 + (tg3 B371 tags371_6 + 0) = (0) := by decide +kernel


theorem score371_3 : fastTagged4 B371 tags371_4 + 0 = (598828370715965472755340655680) := by decide +kernel


theorem score371_4 : taggedBlock4 B371 tags371_6 = (25958577334408264784813430240000) := by decide +kernel


theorem score371_5 : Erdos23Certificate89H8.block5 B371 = (-820669439334729600000000000000) := by decide +kernel


theorem score371_6 : taggedBlock6 B371 tags371_6 = (-14978993576250471929180046720000) := by decide +kernel


theorem score371_7 : taggedBlock7 B371 tags371_6 = (0) := by decide +kernel


theorem score371_8 : fastTagged15 B371 tags371_4 + 0 = (-8502306092001920278904827449600) := by decide +kernel


theorem score371_9 : taggedBlock9 B371 tags371_6 = (16137702942495140160000000000000) := by decide +kernel


theorem score371_10 : fastTagged21 B371 tags371_4 + 0 = (1751711124544827406583650030080) := by decide +kernel


theorem score371_11 : taggedBlock11 B371 tags371_6 = (56503862851786292502007975296000) := by decide +kernel


theorem score371_12 : taggedBlock12 B371 tags371_6 = (2540138514850270862403410304000) := by decide +kernel


theorem score371_13 : fastTagged29 B371 tags371_3 + 0 = (-1982772283799610317102881161600) := by decide +kernel


theorem score371_14 : fastTagged30 B371 tags371_4 + 0 = (-3448428948432117303858376381440) := by decide +kernel


theorem score371_15 : fastTagged31 B371 tags371_4 + 0 = (4713863685317631559713448813440) := by decide +kernel


theorem score371_16 : taggedBlock16 B371 tags371_6 = (-3098281197434249385852733440000) := by decide +kernel


theorem score371_17 : fastTagged37 B371 tags371_3 + 0 = (-11680811134339681626773337964800) := by decide +kernel


theorem score371_18 : taggedBlock18 B371 tags371_6 = (-1589784129053366400000000000000) := by decide +kernel


theorem score371_19 : fastTagged43 B371 tags371_4 + 0 = (-5402768972656762625524567315200) := by decide +kernel


theorem score371_20 : taggedBlock20 B371 tags371_6 = (-2672228434607645760000000000000) := by decide +kernel


theorem score371_21 : fastTagged48 B371 tags371_3 + 0 = (-6438478966898037621794180995200) := by decide +kernel


theorem score371_22 : fastTagged49 B371 tags371_2 + 0 = (-9527269308065835148959643584000) := by decide +kernel


theorem score371_23 : taggedBlock23 B371 tags371_6 = (0) := by decide +kernel


theorem score371_24 : fastTagged51 B371 tags371_2 + 0 = (2691665266877991255161310739200) := by decide +kernel


theorem score371_25 : Erdos23Certificate89H8.block25 B371 = (-25936832572513632000000000000000) := by decide +kernel


theorem score371_26 : taggedBlock26 B371 tags371_6 = (0) := by decide +kernel


theorem score371_27 : Erdos23Certificate89H8.compressedBlock27 B371 = (-20269723188718080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked371 : score (Erdos23Enumeration.matrix 8 0x408a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B371 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B371 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B371 x y = Erdos23Certificate89H8Core.B371 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B371 symmetric Erdos23Certificate89H8Core.tags371_2  Erdos23Certificate89H8Core.tags371_3  Erdos23Certificate89H8Core.tags371_4  Erdos23Certificate89H8Core.tags371_6
    Erdos23Certificate89H8Core.tagsOK371_2 Erdos23Certificate89H8Core.labelsOK371_2 Erdos23Certificate89H8Core.tagsOK371_3 Erdos23Certificate89H8Core.labelsOK371_3 Erdos23Certificate89H8Core.tagsOK371_4 Erdos23Certificate89H8Core.labelsOK371_4 Erdos23Certificate89H8Core.tagsOK371_6 Erdos23Certificate89H8Core.labelsOK371_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score371_0, Erdos23Certificate89H8Core.score371_1, Erdos23Certificate89H8Core.score371_2, Erdos23Certificate89H8Core.score371_3, Erdos23Certificate89H8Core.score371_4, Erdos23Certificate89H8Core.score371_5, Erdos23Certificate89H8Core.score371_6, Erdos23Certificate89H8Core.score371_7, Erdos23Certificate89H8Core.score371_8, Erdos23Certificate89H8Core.score371_9, Erdos23Certificate89H8Core.score371_10, Erdos23Certificate89H8Core.score371_11, Erdos23Certificate89H8Core.score371_12, Erdos23Certificate89H8Core.score371_13, Erdos23Certificate89H8Core.score371_14, Erdos23Certificate89H8Core.score371_15, Erdos23Certificate89H8Core.score371_16, Erdos23Certificate89H8Core.score371_17, Erdos23Certificate89H8Core.score371_18, Erdos23Certificate89H8Core.score371_19, Erdos23Certificate89H8Core.score371_20, Erdos23Certificate89H8Core.score371_21, Erdos23Certificate89H8Core.score371_22, Erdos23Certificate89H8Core.score371_23, Erdos23Certificate89H8Core.score371_24, Erdos23Certificate89H8Core.score371_25, Erdos23Certificate89H8Core.score371_26, Erdos23Certificate89H8Core.score371_27]
  decide +kernel

end Erdos23Certificate89H8
