import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B127 : Matrix 8 := fromRows 8 #[22, 9, 9, 6, 97, 144, 144, 96]

def tags127_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK127_2 : checkFootprintTags B127 2 tags127_2 = true := by decide +kernel
theorem labelsOK127_2 : checkTagLabels models2 tags127_2 = true := by decide +kernel

def tags127_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [4, 0, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (1, [6, 7, 0]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [4, 6, 1]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (1, [6, 7, 3]), (3, [4, 5, 6]), (3, [5, 4, 7]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK127_3 : checkFootprintTags B127 3 tags127_3 = true := by decide +kernel
theorem labelsOK127_3 : checkTagLabels models3 tags127_3 = true := by decide +kernel

def tags127_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 4, 5, 1]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (12, [0, 5, 7, 1]), (12, [0, 6, 7, 1]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 4, 5, 2]), (13, [0, 4, 6, 2]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (12, [0, 6, 7, 2]), (3, [4, 0, 5, 3]), (3, [4, 0, 6, 3]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (1, [6, 7, 0, 3]), (11, [4, 0, 5, 6]), (13, [4, 5, 7, 0]), (13, [4, 6, 7, 0]), (3, [7, 5, 6, 0]), (3, [3, 1, 2, 4]), (3, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (1, [4, 5, 1, 2]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (12, [1, 4, 5, 3]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (1, [1, 3, 5, 6]), (12, [1, 5, 7, 3]), (12, [1, 6, 7, 3]), (3, [4, 5, 6, 1]), (3, [5, 4, 7, 1]), (3, [6, 4, 7, 1]), (3, [7, 5, 6, 1]), (12, [2, 4, 5, 3]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (12, [2, 5, 7, 3]), (12, [2, 6, 7, 3]), (3, [4, 5, 6, 2]), (3, [5, 4, 7, 2]), (3, [6, 4, 7, 2]), (3, [7, 5, 6, 2]), (3, [4, 5, 6, 3]), (3, [5, 4, 7, 3]), (3, [6, 4, 7, 3]), (3, [7, 5, 6, 3]), (30, [4, 7, 5, 6])]
theorem tagsOK127_4 : checkFootprintTags B127 4 tags127_4 = true := by decide +kernel
theorem labelsOK127_4 : checkTagLabels models4 tags127_4 = true := by decide +kernel

def tags127_6 : List (RootTag 8) := [(3298, [0, 3, 4, 5, 1, 2]), (3298, [0, 3, 4, 6, 1, 2]), (94, [0, 3, 1, 2, 4, 7]), (30, [0, 3, 1, 2, 5, 6]), (3296, [0, 3, 5, 7, 1, 2]), (3296, [0, 3, 6, 7, 1, 2]), (1109, [0, 4, 5, 6, 1, 2]), (1110, [0, 5, 4, 7, 1, 2]), (1110, [0, 6, 4, 7, 1, 2]), (1108, [0, 7, 5, 6, 1, 2]), (1110, [4, 1, 0, 3, 5, 6]), (1196, [1, 5, 4, 0, 7, 3]), (1196, [1, 6, 4, 0, 7, 3]), (1108, [1, 7, 5, 6, 0, 3]), (3298, [4, 7, 0, 1, 5, 6]), (1110, [4, 2, 0, 3, 5, 6]), (1196, [2, 5, 4, 0, 7, 3]), (1196, [2, 6, 4, 0, 7, 3]), (1108, [2, 7, 5, 6, 0, 3]), (3298, [4, 7, 0, 2, 5, 6]), (94, [4, 7, 5, 6, 0, 3]), (1108, [3, 4, 5, 6, 1, 2]), (1108, [3, 5, 4, 7, 1, 2]), (1108, [3, 6, 4, 7, 1, 2]), (1108, [3, 7, 5, 6, 1, 2]), (30, [4, 7, 5, 6, 1, 2]), (3296, [4, 7, 1, 3, 5, 6]), (3296, [4, 7, 2, 3, 5, 6])]
theorem tagsOK127_6 : checkFootprintTags B127 6 tags127_6 = true := by decide +kernel
theorem labelsOK127_6 : checkTagLabels models6 tags127_6 = true := by decide +kernel


theorem score127_0 : Erdos23Certificate89H8.block0 B127 = (-8924626075477432320000000000000) := by decide +kernel


theorem score127_1 : fastTagged1 B127 tags127_4 + 0 = (14801655824475466924137192721920) := by decide +kernel


theorem score127_2 : Erdos23Certificate89H8.independentPairScore B127 + (tg3 B127 tags127_6 + 0) = (0) := by decide +kernel


theorem score127_3 : fastTagged4 B127 tags127_4 + 0 = (572188734781084416952762713600) := by decide +kernel


theorem score127_4 : taggedBlock4 B127 tags127_6 = (-23493759841397522116214869248000) := by decide +kernel


theorem score127_5 : Erdos23Certificate89H8.block5 B127 = (-180666625409867520000000000000) := by decide +kernel


theorem score127_6 : taggedBlock6 B127 tags127_6 = (0) := by decide +kernel


theorem score127_7 : taggedBlock7 B127 tags127_6 = (0) := by decide +kernel


theorem score127_8 : fastTagged15 B127 tags127_4 + 0 = (-305908986477930695349349305600) := by decide +kernel


theorem score127_9 : taggedBlock9 B127 tags127_6 = (-12019730631841215360000000000000) := by decide +kernel


theorem score127_10 : fastTagged21 B127 tags127_4 + 0 = (-3588602063961424354578557429760) := by decide +kernel


theorem score127_11 : taggedBlock11 B127 tags127_6 = (51962116734943381522102821120000) := by decide +kernel


theorem score127_12 : taggedBlock12 B127 tags127_6 = (1031139075346981488460032768000) := by decide +kernel


theorem score127_13 : memoGram29 B127 tags127_3 + 0 = (8078858702680312186069297190400) := by decide +kernel


theorem score127_14 : fusedGram30 B127 tags127_4 + 0 = (12933092391136358352287371269120) := by decide +kernel


theorem score127_15 : fastTagged31 B127 tags127_4 + 0 = (-7843171430069344444670037273600) := by decide +kernel


theorem score127_16 : taggedBlock16 B127 tags127_6 = (-1849866590778877440000000000000) := by decide +kernel


theorem score127_17 : memoGram37 B127 tags127_3 + 0 = (14633119221145684752129330355200) := by decide +kernel


theorem score127_18 : taggedBlock18 B127 tags127_6 = (-12693620666386598400000000000000) := by decide +kernel


theorem score127_19 : fastTagged43 B127 tags127_4 + 0 = (-10416516364914638248673139179520) := by decide +kernel


theorem score127_20 : taggedBlock20 B127 tags127_6 = (-9751654260020977920000000000000) := by decide +kernel


theorem score127_21 : memoGram48 B127 tags127_3 + 0 = (4677276139099707787967992838400) := by decide +kernel


theorem score127_22 : quadFast49 B127 tags127_2 + 0 = (4217895837539492177898170496000) := by decide +kernel


theorem score127_23 : taggedBlock23 B127 tags127_6 = (0) := by decide +kernel


theorem score127_24 : memoGram51 B127 tags127_2 + 0 = (-2944864355299549566102376819200) := by decide +kernel


theorem score127_25 : Erdos23Certificate89H8.block25 B127 = (-21223691492999466240000000000000) := by decide +kernel


theorem score127_26 : taggedBlock26 B127 tags127_6 = (0) := by decide +kernel


theorem score127_27 : Erdos23Certificate89H8.compressedBlock27 B127 = (2204332396773091200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked127 : score (Erdos23Enumeration.matrix 8 0xc084073) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B127 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B127 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B127 x y = Erdos23Certificate89H8Core.B127 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B127 symmetric Erdos23Certificate89H8Core.tags127_2  Erdos23Certificate89H8Core.tags127_3  Erdos23Certificate89H8Core.tags127_4  Erdos23Certificate89H8Core.tags127_6
    Erdos23Certificate89H8Core.tagsOK127_2 Erdos23Certificate89H8Core.labelsOK127_2 Erdos23Certificate89H8Core.tagsOK127_3 Erdos23Certificate89H8Core.labelsOK127_3 Erdos23Certificate89H8Core.tagsOK127_4 Erdos23Certificate89H8Core.labelsOK127_4 Erdos23Certificate89H8Core.tagsOK127_6 Erdos23Certificate89H8Core.labelsOK127_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score127_0, Erdos23Certificate89H8Core.score127_1, Erdos23Certificate89H8Core.score127_2, Erdos23Certificate89H8Core.score127_3, Erdos23Certificate89H8Core.score127_4, Erdos23Certificate89H8Core.score127_5, Erdos23Certificate89H8Core.score127_6, Erdos23Certificate89H8Core.score127_7, Erdos23Certificate89H8Core.score127_8, Erdos23Certificate89H8Core.score127_9, Erdos23Certificate89H8Core.score127_10, Erdos23Certificate89H8Core.score127_11, Erdos23Certificate89H8Core.score127_12, Erdos23Certificate89H8Core.score127_13, Erdos23Certificate89H8Core.score127_14, Erdos23Certificate89H8Core.score127_15, Erdos23Certificate89H8Core.score127_16, Erdos23Certificate89H8Core.score127_17, Erdos23Certificate89H8Core.score127_18, Erdos23Certificate89H8Core.score127_19, Erdos23Certificate89H8Core.score127_20, Erdos23Certificate89H8Core.score127_21, Erdos23Certificate89H8Core.score127_22, Erdos23Certificate89H8Core.score127_23, Erdos23Certificate89H8Core.score127_24, Erdos23Certificate89H8Core.score127_25, Erdos23Certificate89H8Core.score127_26, Erdos23Certificate89H8Core.score127_27]
  decide +kernel

end Erdos23Certificate89H8
