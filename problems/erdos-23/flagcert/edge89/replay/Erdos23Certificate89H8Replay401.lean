import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B401 : Matrix 8 := fromRows 8 #[38, 89, 89, 38, 38, 153, 134, 96]

def tags401_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK401_2 : checkFootprintTags B401 2 tags401_2 = true := by decide +kernel
theorem labelsOK401_2 : checkTagLabels models2 tags401_2 = true := by decide +kernel

def tags401_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (3, [6, 1, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (3, [6, 2, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (3, [5, 4, 7]), (1, [6, 7, 4]), (3, [7, 5, 6])]
theorem tagsOK401_3 : checkFootprintTags B401 3 tags401_3 = true := by decide +kernel
theorem labelsOK401_3 : checkTagLabels models3 tags401_3 = true := by decide +kernel

def tags401_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 5, 7, 1]), (13, [1, 6, 7, 0]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (13, [0, 5, 7, 2]), (13, [2, 6, 7, 0]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (11, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (3, [5, 0, 4, 6]), (11, [5, 0, 4, 7]), (1, [6, 7, 0, 4]), (13, [5, 7, 6, 0]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (1, [5, 7, 1, 2]), (11, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [3, 5, 7, 1]), (13, [1, 6, 7, 3]), (13, [1, 4, 5, 6]), (13, [4, 5, 7, 1]), (13, [1, 6, 7, 4]), (13, [6, 7, 5, 1]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (13, [3, 5, 7, 2]), (13, [2, 6, 7, 3]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (13, [2, 6, 7, 4]), (13, [6, 7, 5, 2]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (13, [5, 7, 6, 3]), (13, [5, 7, 6, 4])]
theorem tagsOK401_4 : checkFootprintTags B401 4 tags401_4 = true := by decide +kernel
theorem labelsOK401_4 : checkTagLabels models4 tags401_4 = true := by decide +kernel

def tags401_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3302, [0, 3, 5, 7, 1, 2]), (3302, [1, 2, 6, 7, 0, 3]), (3576, [0, 4, 6, 1, 2, 5]), (3302, [0, 4, 5, 7, 1, 2]), (3302, [1, 2, 6, 7, 0, 4]), (3308, [0, 6, 7, 5, 1, 2]), (1246, [1, 5, 0, 3, 4, 6]), (1246, [5, 1, 0, 3, 4, 7]), (1101, [1, 6, 7, 0, 3, 4]), (3308, [1, 5, 7, 6, 0, 3]), (3308, [1, 5, 7, 6, 0, 4]), (1246, [2, 5, 0, 3, 4, 6]), (1246, [5, 2, 0, 3, 4, 7]), (1101, [2, 6, 7, 0, 3, 4]), (3308, [2, 5, 7, 6, 0, 3]), (3308, [2, 5, 7, 6, 0, 4]), (1101, [5, 7, 6, 0, 3, 4]), (3576, [1, 2, 5, 3, 4, 6]), (3302, [3, 4, 5, 7, 1, 2]), (3302, [1, 2, 6, 7, 3, 4]), (3308, [3, 6, 7, 5, 1, 2]), (3308, [4, 6, 7, 5, 1, 2]), (3308, [1, 5, 7, 6, 3, 4]), (3308, [2, 5, 7, 6, 3, 4])]
theorem tagsOK401_6 : checkFootprintTags B401 6 tags401_6 = true := by decide +kernel
theorem labelsOK401_6 : checkTagLabels models6 tags401_6 = true := by decide +kernel


theorem score401_0 : Erdos23Certificate89H8.block0 B401 = (-60412853434001080320000000000000) := by decide +kernel


theorem score401_1 : fastTagged1 B401 tags401_4 + 0 = (0) := by decide +kernel


theorem score401_2 : Erdos23Certificate89H8.independentPairScore B401 + (tg3 B401 tags401_6 + 0) = (0) := by decide +kernel


theorem score401_3 : fastTagged4 B401 tags401_4 + 0 = (1561021695949342579504972136640) := by decide +kernel


theorem score401_4 : taggedBlock4 B401 tags401_6 = (-15533812257099196391277895872000) := by decide +kernel


theorem score401_5 : Erdos23Certificate89H8.block5 B401 = (5037711000342007680000000000000) := by decide +kernel


theorem score401_6 : taggedBlock6 B401 tags401_6 = (252151962604734519772198871040000) := by decide +kernel


theorem score401_7 : taggedBlock7 B401 tags401_6 = (0) := by decide +kernel


theorem score401_8 : fastTagged15 B401 tags401_4 + 0 = (-19782943965810568803539981560320) := by decide +kernel


theorem score401_9 : taggedBlock9 B401 tags401_6 = (0) := by decide +kernel


theorem score401_10 : fastTagged21 B401 tags401_4 + 0 = (30254971142512227143655241597440) := by decide +kernel


theorem score401_11 : taggedBlock11 B401 tags401_6 = (-3508736040854795520000000000000) := by decide +kernel


theorem score401_12 : taggedBlock12 B401 tags401_6 = (-124187790678971785920000000000000) := by decide +kernel


theorem score401_13 : fastTagged29 B401 tags401_3 + 0 = (4511394489072698550740621635200) := by decide +kernel


theorem score401_14 : fastTagged30 B401 tags401_4 + 0 = (345400234098477442304393191680) := by decide +kernel


theorem score401_15 : fastTagged31 B401 tags401_4 + 0 = (-11401384376640176116362808680960) := by decide +kernel


theorem score401_16 : taggedBlock16 B401 tags401_6 = (0) := by decide +kernel


theorem score401_17 : fastTagged37 B401 tags401_3 + 0 = (6291747451986956470627961644800) := by decide +kernel


theorem score401_18 : taggedBlock18 B401 tags401_6 = (-19979652479994318696149537280000) := by decide +kernel


theorem score401_19 : fastTagged43 B401 tags401_4 + 0 = (-10610778764572519067290278673920) := by decide +kernel


theorem score401_20 : taggedBlock20 B401 tags401_6 = (25359624813197062080000000000000) := by decide +kernel


theorem score401_21 : fastTagged48 B401 tags401_3 + 0 = (-7720591284629392155309828489600) := by decide +kernel


theorem score401_22 : fastTagged49 B401 tags401_2 + 0 = (-3043419726244173560083533888000) := by decide +kernel


theorem score401_23 : taggedBlock23 B401 tags401_6 = (0) := by decide +kernel


theorem score401_24 : fastTagged51 B401 tags401_2 + 0 = (769416085061704288254066451200) := by decide +kernel


theorem score401_25 : Erdos23Certificate89H8.block25 B401 = (-9338057993195737344000000000000) := by decide +kernel


theorem score401_26 : taggedBlock26 B401 tags401_6 = (0) := by decide +kernel


theorem score401_27 : Erdos23Certificate89H8.compressedBlock27 B401 = (-40860474966316938240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked401 : score (Erdos23Enumeration.matrix 8 0xc0365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B401 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B401 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B401 x y = Erdos23Certificate89H8Core.B401 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B401 symmetric Erdos23Certificate89H8Core.tags401_2  Erdos23Certificate89H8Core.tags401_3  Erdos23Certificate89H8Core.tags401_4  Erdos23Certificate89H8Core.tags401_6
    Erdos23Certificate89H8Core.tagsOK401_2 Erdos23Certificate89H8Core.labelsOK401_2 Erdos23Certificate89H8Core.tagsOK401_3 Erdos23Certificate89H8Core.labelsOK401_3 Erdos23Certificate89H8Core.tagsOK401_4 Erdos23Certificate89H8Core.labelsOK401_4 Erdos23Certificate89H8Core.tagsOK401_6 Erdos23Certificate89H8Core.labelsOK401_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score401_0, Erdos23Certificate89H8Core.score401_1, Erdos23Certificate89H8Core.score401_2, Erdos23Certificate89H8Core.score401_3, Erdos23Certificate89H8Core.score401_4, Erdos23Certificate89H8Core.score401_5, Erdos23Certificate89H8Core.score401_6, Erdos23Certificate89H8Core.score401_7, Erdos23Certificate89H8Core.score401_8, Erdos23Certificate89H8Core.score401_9, Erdos23Certificate89H8Core.score401_10, Erdos23Certificate89H8Core.score401_11, Erdos23Certificate89H8Core.score401_12, Erdos23Certificate89H8Core.score401_13, Erdos23Certificate89H8Core.score401_14, Erdos23Certificate89H8Core.score401_15, Erdos23Certificate89H8Core.score401_16, Erdos23Certificate89H8Core.score401_17, Erdos23Certificate89H8Core.score401_18, Erdos23Certificate89H8Core.score401_19, Erdos23Certificate89H8Core.score401_20, Erdos23Certificate89H8Core.score401_21, Erdos23Certificate89H8Core.score401_22, Erdos23Certificate89H8Core.score401_23, Erdos23Certificate89H8Core.score401_24, Erdos23Certificate89H8Core.score401_25, Erdos23Certificate89H8Core.score401_26, Erdos23Certificate89H8Core.score401_27]
  decide +kernel

end Erdos23Certificate89H8
