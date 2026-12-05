import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B82 : Matrix 8 := fromRows 8 #[6, 9, 17, 34, 36, 24, 0, 0]

def tags82_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK82_2 : checkFootprintTags B82 2 tags82_2 = true := by decide +kernel
theorem labelsOK82_2 : checkTagLabels models2 tags82_2 = true := by decide +kernel

def tags82_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK82_3 : checkFootprintTags B82 3 tags82_3 = true := by decide +kernel
theorem labelsOK82_3 : checkTagLabels models3 tags82_3 = true := by decide +kernel

def tags82_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [3, 5, 4, 1]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [4, 5, 3, 2]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (1, [3, 5, 2, 7]), (0, [2, 3, 6, 7]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK82_4 : checkFootprintTags B82 4 tags82_4 = true := by decide +kernel
theorem labelsOK82_4 : checkTagLabels models4 tags82_4 = true := by decide +kernel

def tags82_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (86, [1, 2, 0, 4, 3, 6]), (86, [1, 2, 0, 4, 3, 7]), (86, [0, 3, 1, 5, 2, 6]), (86, [0, 3, 1, 5, 2, 7]), (13, [0, 1, 3, 2, 6, 7]), (86, [0, 4, 2, 5, 1, 6]), (86, [0, 4, 2, 5, 1, 7]), (13, [0, 2, 4, 1, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (86, [1, 5, 3, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (3, [1, 0, 3, 4, 6, 7]), (13, [1, 3, 5, 0, 6, 7]), (12, [0, 4, 5, 1, 6, 7]), (86, [2, 5, 4, 3, 0, 6]), (86, [2, 5, 4, 3, 0, 7]), (3, [2, 0, 4, 3, 6, 7]), (12, [0, 3, 5, 2, 6, 7]), (13, [2, 4, 5, 0, 6, 7]), (3, [5, 3, 4, 0, 6, 7]), (86, [3, 4, 5, 2, 1, 6]), (86, [3, 4, 5, 2, 1, 7]), (12, [1, 2, 4, 3, 6, 7]), (3, [3, 1, 5, 2, 6, 7]), (3, [4, 2, 5, 1, 6, 7]), (13, [3, 5, 4, 1, 6, 7]), (13, [4, 5, 3, 2, 6, 7])]
theorem tagsOK82_6 : checkFootprintTags B82 6 tags82_6 = true := by decide +kernel
theorem labelsOK82_6 : checkTagLabels models6 tags82_6 = true := by decide +kernel


theorem score82_0 : Erdos23Certificate89H8.block0 B82 = (29691544443415303680000000000000) := by decide +kernel


theorem score82_1 : fastTagged1 B82 tags82_4 + 0 = (-9445542563558210877822536697600) := by decide +kernel


theorem score82_2 : Erdos23Certificate89H8.independentPairScore B82 + (tg3 B82 tags82_6 + 0) = (0) := by decide +kernel


theorem score82_3 : fastTagged4 B82 tags82_4 + 0 = (10220967813723445239152711120640) := by decide +kernel


theorem score82_4 : taggedBlock4 B82 tags82_6 = (0) := by decide +kernel


theorem score82_5 : Erdos23Certificate89H8.block5 B82 = (0) := by decide +kernel


theorem score82_6 : taggedBlock6 B82 tags82_6 = (-85998677264604997729438694400000) := by decide +kernel


theorem score82_7 : taggedBlock7 B82 tags82_6 = (-6159104071115260390309800000000) := by decide +kernel


theorem score82_8 : fastTagged15 B82 tags82_4 + 0 = (0) := by decide +kernel


theorem score82_9 : taggedBlock9 B82 tags82_6 = (39933135130433086080000000000000) := by decide +kernel


theorem score82_10 : fastTagged21 B82 tags82_4 + 0 = (-10912461418698728394401313707520) := by decide +kernel


theorem score82_11 : taggedBlock11 B82 tags82_6 = (0) := by decide +kernel


theorem score82_12 : taggedBlock12 B82 tags82_6 = (0) := by decide +kernel


theorem score82_13 : fastTagged29 B82 tags82_3 + 0 = (3912449594507244220470127718400) := by decide +kernel


theorem score82_14 : fastTagged30 B82 tags82_4 + 0 = (-8725921042203606001598176711680) := by decide +kernel


theorem score82_15 : fastTagged31 B82 tags82_4 + 0 = (0) := by decide +kernel


theorem score82_16 : taggedBlock16 B82 tags82_6 = (0) := by decide +kernel


theorem score82_17 : fastTagged37 B82 tags82_3 + 0 = (-11955141277853392350587409523200) := by decide +kernel


theorem score82_18 : taggedBlock18 B82 tags82_6 = (0) := by decide +kernel


theorem score82_19 : fastTagged43 B82 tags82_4 + 0 = (42810026946317018913789999060480) := by decide +kernel


theorem score82_20 : taggedBlock20 B82 tags82_6 = (0) := by decide +kernel


theorem score82_21 : fastTagged48 B82 tags82_3 + 0 = (4934147836703745475309910169600) := by decide +kernel


theorem score82_22 : quadFast49 B82 tags82_2 + 0 = (5963237167517867415717266112000) := by decide +kernel


theorem score82_23 : taggedBlock23 B82 tags82_6 = (0) := by decide +kernel


theorem score82_24 : fastTagged51 B82 tags82_2 + 0 = (-4705782345296142437589647616000) := by decide +kernel


theorem score82_25 : Erdos23Certificate89H8.block25 B82 = (-10570018898784635136000000000000) := by decide +kernel


theorem score82_26 : taggedBlock26 B82 tags82_6 = (0) := by decide +kernel


theorem score82_27 : Erdos23Certificate89H8.compressedBlock27 B82 = (10854436767558531840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked82 : score (Erdos23Enumeration.matrix 8 0x6113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B82 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B82 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B82 x y = Erdos23Certificate89H8Core.B82 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B82 symmetric Erdos23Certificate89H8Core.tags82_2  Erdos23Certificate89H8Core.tags82_3  Erdos23Certificate89H8Core.tags82_4  Erdos23Certificate89H8Core.tags82_6
    Erdos23Certificate89H8Core.tagsOK82_2 Erdos23Certificate89H8Core.labelsOK82_2 Erdos23Certificate89H8Core.tagsOK82_3 Erdos23Certificate89H8Core.labelsOK82_3 Erdos23Certificate89H8Core.tagsOK82_4 Erdos23Certificate89H8Core.labelsOK82_4 Erdos23Certificate89H8Core.tagsOK82_6 Erdos23Certificate89H8Core.labelsOK82_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score82_0, Erdos23Certificate89H8Core.score82_1, Erdos23Certificate89H8Core.score82_2, Erdos23Certificate89H8Core.score82_3, Erdos23Certificate89H8Core.score82_4, Erdos23Certificate89H8Core.score82_5, Erdos23Certificate89H8Core.score82_6, Erdos23Certificate89H8Core.score82_7, Erdos23Certificate89H8Core.score82_8, Erdos23Certificate89H8Core.score82_9, Erdos23Certificate89H8Core.score82_10, Erdos23Certificate89H8Core.score82_11, Erdos23Certificate89H8Core.score82_12, Erdos23Certificate89H8Core.score82_13, Erdos23Certificate89H8Core.score82_14, Erdos23Certificate89H8Core.score82_15, Erdos23Certificate89H8Core.score82_16, Erdos23Certificate89H8Core.score82_17, Erdos23Certificate89H8Core.score82_18, Erdos23Certificate89H8Core.score82_19, Erdos23Certificate89H8Core.score82_20, Erdos23Certificate89H8Core.score82_21, Erdos23Certificate89H8Core.score82_22, Erdos23Certificate89H8Core.score82_23, Erdos23Certificate89H8Core.score82_24, Erdos23Certificate89H8Core.score82_25, Erdos23Certificate89H8Core.score82_26, Erdos23Certificate89H8Core.score82_27]
  decide +kernel

end Erdos23Certificate89H8

