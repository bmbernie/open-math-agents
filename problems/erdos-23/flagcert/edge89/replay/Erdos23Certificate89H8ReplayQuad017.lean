import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B17 : Matrix 8 := fromRows 8 #[50, 65, 136, 4, 1, 1, 2, 4]

def tags17_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK17_2 : checkFootprintTags B17 2 tags17_2 = true := by decide +kernel
theorem labelsOK17_2 : checkTagLabels models2 tags17_2 = true := by decide +kernel

def tags17_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (0, [0, 2, 6]), (1, [2, 7, 0]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK17_3 : checkFootprintTags B17 3 tags17_3 = true := by decide +kernel
theorem labelsOK17_3 : checkTagLabels models3 tags17_3 = true := by decide +kernel

def tags17_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (3, [1, 0, 6, 2]), (12, [0, 2, 7, 1]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (3, [1, 0, 6, 3]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (1, [2, 3, 0, 6]), (3, [2, 3, 7, 0]), (3, [0, 4, 5, 2]), (1, [0, 4, 2, 6]), (12, [0, 2, 7, 4]), (1, [0, 5, 2, 6]), (12, [0, 2, 7, 5]), (1, [2, 7, 0, 6]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (12, [1, 2, 3, 6]), (3, [2, 3, 7, 1]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [2, 7, 1, 4]), (1, [1, 6, 2, 5]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (1, [1, 6, 3, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (3, [2, 3, 7, 4]), (1, [2, 3, 5, 6]), (3, [2, 3, 7, 5]), (3, [2, 3, 7, 6]), (0, [2, 4, 5, 6]), (1, [2, 7, 4, 5]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK17_4 : checkFootprintTags B17 4 tags17_4 = true := by decide +kernel
theorem labelsOK17_4 : checkTagLabels models4 tags17_4 = true := by decide +kernel

def tags17_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1185, [0, 1, 2, 3, 6, 4]), (1108, [0, 2, 3, 7, 1, 4]), (1185, [0, 1, 2, 3, 6, 5]), (1108, [0, 2, 3, 7, 1, 5]), (1108, [1, 2, 3, 7, 0, 6]), (77, [0, 1, 6, 4, 5, 2]), (1100, [0, 2, 7, 1, 4, 5]), (1185, [0, 1, 2, 7, 6, 4]), (1185, [0, 1, 2, 7, 6, 5]), (77, [0, 1, 6, 4, 5, 3]), (11, [0, 1, 4, 5, 3, 7]), (13, [0, 1, 6, 4, 3, 7]), (13, [0, 1, 6, 5, 3, 7]), (77, [0, 1, 6, 4, 5, 7]), (76, [0, 2, 3, 4, 5, 6]), (1108, [0, 2, 3, 7, 4, 5]), (76, [2, 0, 4, 3, 7, 6]), (76, [2, 0, 5, 3, 7, 6]), (76, [0, 2, 7, 4, 5, 6]), (3, [0, 4, 5, 3, 6, 7]), (12, [1, 2, 3, 6, 4, 5]), (3, [2, 3, 7, 1, 4, 5]), (76, [2, 1, 6, 3, 7, 4]), (76, [2, 1, 6, 3, 7, 5]), (12, [1, 2, 7, 6, 4, 5]), (1, [1, 6, 3, 4, 5, 7]), (3, [2, 3, 7, 4, 5, 6])]
theorem tagsOK17_6 : checkFootprintTags B17 6 tags17_6 = true := by decide +kernel
theorem labelsOK17_6 : checkTagLabels models6 tags17_6 = true := by decide +kernel


theorem score17_0 : Erdos23Certificate89H8.block0 B17 = (29691544443415303680000000000000) := by decide +kernel


theorem score17_1 : fastTagged1 B17 tags17_4 + 0 = (1367468804006301502769645733120) := by decide +kernel


theorem score17_2 : Erdos23Certificate89H8.independentPairScore B17 + (tg3 B17 tags17_6 + 0) = (0) := by decide +kernel


theorem score17_3 : fastTagged4 B17 tags17_4 + 0 = (-2368564856801102025017684853120) := by decide +kernel


theorem score17_4 : taggedBlock4 B17 tags17_6 = (0) := by decide +kernel


theorem score17_5 : Erdos23Certificate89H8.block5 B17 = (-556263030867223680000000000000) := by decide +kernel


theorem score17_6 : taggedBlock6 B17 tags17_6 = (-24492619366072149432026380032000) := by decide +kernel


theorem score17_7 : taggedBlock7 B17 tags17_6 = (0) := by decide +kernel


theorem score17_8 : fastTagged15 B17 tags17_4 + 0 = (0) := by decide +kernel


theorem score17_9 : taggedBlock9 B17 tags17_6 = (-3321143274509786880000000000000) := by decide +kernel


theorem score17_10 : fastTagged21 B17 tags17_4 + 0 = (4802589955346299269061957171200) := by decide +kernel


theorem score17_11 : taggedBlock11 B17 tags17_6 = (2671848088701961132428385536000) := by decide +kernel


theorem score17_12 : taggedBlock12 B17 tags17_6 = (0) := by decide +kernel


theorem score17_13 : fastTagged29 B17 tags17_3 + 0 = (1917239736192572264744080656000) := by decide +kernel


theorem score17_14 : fastTagged30 B17 tags17_4 + 0 = (8117752840198530614402097876480) := by decide +kernel


theorem score17_15 : fastTagged31 B17 tags17_4 + 0 = (985926460386805043748795901440) := by decide +kernel


theorem score17_16 : taggedBlock16 B17 tags17_6 = (-33127252510817493876405317760000) := by decide +kernel


theorem score17_17 : fastTagged37 B17 tags17_3 + 0 = (4944477786539889076551058694400) := by decide +kernel


theorem score17_18 : taggedBlock18 B17 tags17_6 = (0) := by decide +kernel


theorem score17_19 : fastTagged43 B17 tags17_4 + 0 = (12978808282695787060510257534720) := by decide +kernel


theorem score17_20 : taggedBlock20 B17 tags17_6 = (13649604203764932480000000000000) := by decide +kernel


theorem score17_21 : fastTagged48 B17 tags17_3 + 0 = (-6775101925354094224117117939200) := by decide +kernel


theorem score17_22 : quadFast49 B17 tags17_2 + 0 = (-4620830480747660121906370176000) := by decide +kernel


theorem score17_23 : taggedBlock23 B17 tags17_6 = (0) := by decide +kernel


theorem score17_24 : fastTagged51 B17 tags17_2 + 0 = (2002394882006873189577398764800) := by decide +kernel


theorem score17_25 : Erdos23Certificate89H8.block25 B17 = (-12493967806051699968000000000000) := by decide +kernel


theorem score17_26 : taggedBlock26 B17 tags17_6 = (0) := by decide +kernel


theorem score17_27 : Erdos23Certificate89H8.compressedBlock27 B17 = (4500240507238069440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked17 : score (Erdos23Enumeration.matrix 8 0x810461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B17 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B17 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B17 x y = Erdos23Certificate89H8Core.B17 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B17 symmetric Erdos23Certificate89H8Core.tags17_2  Erdos23Certificate89H8Core.tags17_3  Erdos23Certificate89H8Core.tags17_4  Erdos23Certificate89H8Core.tags17_6
    Erdos23Certificate89H8Core.tagsOK17_2 Erdos23Certificate89H8Core.labelsOK17_2 Erdos23Certificate89H8Core.tagsOK17_3 Erdos23Certificate89H8Core.labelsOK17_3 Erdos23Certificate89H8Core.tagsOK17_4 Erdos23Certificate89H8Core.labelsOK17_4 Erdos23Certificate89H8Core.tagsOK17_6 Erdos23Certificate89H8Core.labelsOK17_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score17_0, Erdos23Certificate89H8Core.score17_1, Erdos23Certificate89H8Core.score17_2, Erdos23Certificate89H8Core.score17_3, Erdos23Certificate89H8Core.score17_4, Erdos23Certificate89H8Core.score17_5, Erdos23Certificate89H8Core.score17_6, Erdos23Certificate89H8Core.score17_7, Erdos23Certificate89H8Core.score17_8, Erdos23Certificate89H8Core.score17_9, Erdos23Certificate89H8Core.score17_10, Erdos23Certificate89H8Core.score17_11, Erdos23Certificate89H8Core.score17_12, Erdos23Certificate89H8Core.score17_13, Erdos23Certificate89H8Core.score17_14, Erdos23Certificate89H8Core.score17_15, Erdos23Certificate89H8Core.score17_16, Erdos23Certificate89H8Core.score17_17, Erdos23Certificate89H8Core.score17_18, Erdos23Certificate89H8Core.score17_19, Erdos23Certificate89H8Core.score17_20, Erdos23Certificate89H8Core.score17_21, Erdos23Certificate89H8Core.score17_22, Erdos23Certificate89H8Core.score17_23, Erdos23Certificate89H8Core.score17_24, Erdos23Certificate89H8Core.score17_25, Erdos23Certificate89H8Core.score17_26, Erdos23Certificate89H8Core.score17_27]
  decide +kernel

end Erdos23Certificate89H8

