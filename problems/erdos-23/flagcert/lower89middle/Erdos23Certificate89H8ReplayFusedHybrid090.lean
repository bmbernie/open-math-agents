import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B90 : Matrix 8 := fromRows 8 #[70, 137, 17, 34, 36, 24, 129, 66]

def tags90_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK90_2 : checkFootprintTags B90 2 tags90_2 = true := by decide +kernel
theorem labelsOK90_2 : checkTagLabels models2 tags90_2 = true := by decide +kernel

def tags90_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (1, [1, 7, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (3, [7, 1, 6]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK90_3 : checkFootprintTags B90 3 tags90_3 = true := by decide +kernel
theorem labelsOK90_3 : checkTagLabels models3 tags90_3 = true := by decide +kernel

def tags90_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (3, [0, 1, 6, 5]), (3, [1, 0, 7, 5]), (30, [0, 7, 1, 6]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 6, 5]), (1, [0, 2, 5, 7]), (13, [0, 6, 7, 2]), (3, [5, 3, 4, 0]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (12, [0, 3, 5, 6]), (1, [3, 5, 0, 7]), (3, [6, 0, 7, 3]), (12, [0, 4, 5, 6]), (1, [4, 5, 0, 7]), (3, [6, 0, 7, 4]), (3, [6, 0, 7, 5]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (3, [1, 3, 7, 2]), (3, [4, 2, 5, 1]), (1, [2, 4, 1, 6]), (12, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (3, [7, 1, 6, 2]), (13, [3, 5, 4, 1]), (1, [1, 3, 4, 6]), (3, [1, 3, 7, 4]), (3, [3, 1, 5, 6]), (13, [1, 3, 5, 7]), (13, [1, 7, 6, 3]), (1, [4, 5, 1, 6]), (12, [1, 4, 5, 7]), (3, [7, 1, 6, 4]), (3, [7, 1, 6, 5]), (13, [4, 5, 3, 2]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (1, [3, 5, 2, 7]), (1, [6, 7, 2, 3]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (12, [2, 6, 7, 4]), (1, [6, 7, 2, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK90_4 : checkFootprintTags B90 4 tags90_4 = true := by decide +kernel
theorem labelsOK90_4 : checkTagLabels models4 tags90_4 = true := by decide +kernel

def tags90_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1187, [0, 1, 2, 4, 3, 6]), (1110, [1, 2, 0, 4, 3, 7]), (1110, [0, 3, 1, 5, 2, 6]), (1187, [1, 0, 3, 5, 2, 7]), (1197, [0, 1, 7, 6, 3, 2]), (1110, [0, 4, 2, 5, 1, 6]), (1196, [1, 4, 2, 0, 5, 7]), (3298, [0, 7, 2, 4, 1, 6]), (94, [0, 7, 1, 6, 2, 5]), (1196, [0, 5, 3, 1, 4, 6]), (1110, [1, 5, 3, 4, 0, 7]), (94, [1, 6, 0, 7, 3, 4]), (3298, [1, 6, 3, 5, 0, 7]), (3296, [0, 7, 4, 5, 1, 6]), (1196, [0, 5, 4, 2, 3, 6]), (86, [2, 5, 4, 3, 0, 7]), (86, [2, 6, 0, 7, 4, 3]), (1185, [0, 6, 3, 5, 7, 2]), (1196, [4, 6, 0, 2, 7, 5]), (1108, [5, 6, 0, 7, 3, 4]), (86, [3, 4, 5, 2, 1, 6]), (1196, [1, 4, 5, 3, 2, 7]), (1185, [1, 7, 2, 4, 6, 3]), (86, [3, 7, 1, 6, 5, 2]), (1108, [4, 7, 1, 6, 2, 5]), (1196, [5, 7, 1, 3, 6, 4]), (1185, [4, 5, 6, 7, 3, 2])]
theorem tagsOK90_6 : checkFootprintTags B90 6 tags90_6 = true := by decide +kernel
theorem labelsOK90_6 : checkTagLabels models6 tags90_6 = true := by decide +kernel


theorem score90_0 : Erdos23Certificate89H8.block0 B90 = (-8924626075477432320000000000000) := by decide +kernel


theorem score90_1 : fastTagged1 B90 tags90_4 + 0 = (-13260212592085423614515606294400) := by decide +kernel


theorem score90_2 : Erdos23Certificate89H8.independentPairScore B90 + (tg3 B90 tags90_6 + 0) = (0) := by decide +kernel


theorem score90_3 : fastTagged4 B90 tags90_4 + 0 = (-503860574835571224349209183360) := by decide +kernel


theorem score90_4 : taggedBlock4 B90 tags90_6 = (-11221287237069986654789238720000) := by decide +kernel


theorem score90_5 : Erdos23Certificate89H8.block5 B90 = (-180666625409867520000000000000) := by decide +kernel


theorem score90_6 : taggedBlock6 B90 tags90_6 = (0) := by decide +kernel


theorem score90_7 : taggedBlock7 B90 tags90_6 = (4065620332409541813584609856000) := by decide +kernel


theorem score90_8 : fastTagged15 B90 tags90_4 + 0 = (-5539474216903350401362759979520) := by decide +kernel


theorem score90_9 : taggedBlock9 B90 tags90_6 = (13636603015484137920000000000000) := by decide +kernel


theorem score90_10 : fastTagged21 B90 tags90_4 + 0 = (-6880925223579741324346749254400) := by decide +kernel


theorem score90_11 : taggedBlock11 B90 tags90_6 = (59432326921183026489812888832000) := by decide +kernel


theorem score90_12 : taggedBlock12 B90 tags90_6 = (3314427468693616810825944192000) := by decide +kernel


theorem score90_13 : memoGram29 B90 tags90_3 + 0 = (1427038563651219976607777088000) := by decide +kernel


theorem score90_14 : fusedGram30 B90 tags90_4 + 0 = (-4956364639785404493769907681280) := by decide +kernel


theorem score90_15 : fastTagged31 B90 tags90_4 + 0 = (4083635503523194955715167120640) := by decide +kernel


theorem score90_16 : taggedBlock16 B90 tags90_6 = (1707454823590288839121070400000) := by decide +kernel


theorem score90_17 : memoGram37 B90 tags90_3 + 0 = (-1995527559319088629611774412800) := by decide +kernel


theorem score90_18 : taggedBlock18 B90 tags90_6 = (-15208602223322692800000000000000) := by decide +kernel


theorem score90_19 : fastTagged43 B90 tags90_4 + 0 = (284192562676529296795864320000) := by decide +kernel


theorem score90_20 : taggedBlock20 B90 tags90_6 = (-8755757368101152640000000000000) := by decide +kernel


theorem score90_21 : memoGram48 B90 tags90_3 + 0 = (3096408902091654587972686521600) := by decide +kernel


theorem score90_22 : quadFast49 B90 tags90_2 + 0 = (390599491402407583822280832000) := by decide +kernel


theorem score90_23 : taggedBlock23 B90 tags90_6 = (0) := by decide +kernel


theorem score90_24 : memoGram51 B90 tags90_2 + 0 = (-3213425082801461361621355814400) := by decide +kernel


theorem score90_25 : Erdos23Certificate89H8.block25 B90 = (-12757646382759919872000000000000) := by decide +kernel


theorem score90_26 : taggedBlock26 B90 tags90_6 = (0) := by decide +kernel


theorem score90_27 : Erdos23Certificate89H8.compressedBlock27 B90 = (1839477379376165760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked90 : score (Erdos23Enumeration.matrix 8 0x840e113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B90 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B90 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B90 x y = Erdos23Certificate89H8Core.B90 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B90 symmetric Erdos23Certificate89H8Core.tags90_2  Erdos23Certificate89H8Core.tags90_3  Erdos23Certificate89H8Core.tags90_4  Erdos23Certificate89H8Core.tags90_6
    Erdos23Certificate89H8Core.tagsOK90_2 Erdos23Certificate89H8Core.labelsOK90_2 Erdos23Certificate89H8Core.tagsOK90_3 Erdos23Certificate89H8Core.labelsOK90_3 Erdos23Certificate89H8Core.tagsOK90_4 Erdos23Certificate89H8Core.labelsOK90_4 Erdos23Certificate89H8Core.tagsOK90_6 Erdos23Certificate89H8Core.labelsOK90_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score90_0, Erdos23Certificate89H8Core.score90_1, Erdos23Certificate89H8Core.score90_2, Erdos23Certificate89H8Core.score90_3, Erdos23Certificate89H8Core.score90_4, Erdos23Certificate89H8Core.score90_5, Erdos23Certificate89H8Core.score90_6, Erdos23Certificate89H8Core.score90_7, Erdos23Certificate89H8Core.score90_8, Erdos23Certificate89H8Core.score90_9, Erdos23Certificate89H8Core.score90_10, Erdos23Certificate89H8Core.score90_11, Erdos23Certificate89H8Core.score90_12, Erdos23Certificate89H8Core.score90_13, Erdos23Certificate89H8Core.score90_14, Erdos23Certificate89H8Core.score90_15, Erdos23Certificate89H8Core.score90_16, Erdos23Certificate89H8Core.score90_17, Erdos23Certificate89H8Core.score90_18, Erdos23Certificate89H8Core.score90_19, Erdos23Certificate89H8Core.score90_20, Erdos23Certificate89H8Core.score90_21, Erdos23Certificate89H8Core.score90_22, Erdos23Certificate89H8Core.score90_23, Erdos23Certificate89H8Core.score90_24, Erdos23Certificate89H8Core.score90_25, Erdos23Certificate89H8Core.score90_26, Erdos23Certificate89H8Core.score90_27]
  decide +kernel

end Erdos23Certificate89H8
