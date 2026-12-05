import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B40 : Matrix 8 := fromRows 8 #[62, 65, 1, 1, 1, 1, 130, 64]

def tags40_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK40_2 : checkFootprintTags B40 2 tags40_2 = true := by decide +kernel
theorem labelsOK40_2 : checkTagLabels models2 tags40_2 = true := by decide +kernel

def tags40_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK40_3 : checkFootprintTags B40 3 tags40_3 = true := by decide +kernel
theorem labelsOK40_3 : checkTagLabels models3 tags40_3 = true := by decide +kernel

def tags40_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (13, [1, 6, 7, 0]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (11, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (3, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (12, [0, 6, 7, 3]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (12, [0, 6, 7, 4]), (12, [0, 6, 7, 5]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (1, [1, 6, 2, 3]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 7, 2]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (3, [6, 1, 7, 3]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (3, [6, 1, 7, 4]), (3, [6, 1, 7, 5]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (1, [6, 7, 2, 3]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (1, [6, 7, 2, 4]), (1, [6, 7, 2, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK40_4 : checkFootprintTags B40 4 tags40_4 = true := by decide +kernel
theorem labelsOK40_4 : checkTagLabels models4 tags40_4 = true := by decide +kernel

def tags40_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1101, [0, 1, 6, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 7]), (1101, [0, 1, 6, 2, 3, 5]), (75, [0, 1, 2, 3, 5, 7]), (1110, [0, 6, 1, 7, 2, 3]), (1101, [0, 1, 6, 2, 4, 5]), (75, [0, 1, 2, 4, 5, 7]), (1110, [0, 6, 1, 7, 2, 4]), (1110, [0, 6, 1, 7, 2, 5]), (1101, [0, 1, 6, 3, 4, 5]), (75, [0, 1, 3, 4, 5, 7]), (1110, [0, 6, 1, 7, 3, 4]), (1110, [0, 6, 1, 7, 3, 5]), (1110, [0, 6, 1, 7, 4, 5]), (75, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (1100, [0, 6, 7, 2, 3, 4]), (1100, [0, 6, 7, 2, 3, 5]), (1100, [0, 6, 7, 2, 4, 5]), (1100, [0, 6, 7, 3, 4, 5]), (1, [1, 6, 2, 3, 4, 5]), (0, [1, 2, 3, 4, 5, 7]), (3, [6, 1, 7, 2, 3, 4]), (3, [6, 1, 7, 2, 3, 5]), (3, [6, 1, 7, 2, 4, 5]), (3, [6, 1, 7, 3, 4, 5]), (1, [6, 7, 2, 3, 4, 5])]
theorem tagsOK40_6 : checkFootprintTags B40 6 tags40_6 = true := by decide +kernel
theorem labelsOK40_6 : checkTagLabels models6 tags40_6 = true := by decide +kernel


theorem score40_0 : Erdos23Certificate89H8.block0 B40 = (16819487603784391680000000000000) := by decide +kernel


theorem score40_1 : fastTagged1 B40 tags40_4 + 0 = (12763219773205386681920459366400) := by decide +kernel


theorem score40_2 : Erdos23Certificate89H8.independentPairScore B40 + (tg3 B40 tags40_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score40_3 : fastTagged4 B40 tags40_4 + 0 = (10602865228087954667803116741120) := by decide +kernel


theorem score40_4 : taggedBlock4 B40 tags40_6 = (0) := by decide +kernel


theorem score40_5 : Erdos23Certificate89H8.block5 B40 = (-503964797195946240000000000000) := by decide +kernel


theorem score40_6 : taggedBlock6 B40 tags40_6 = (-22908504623527353600000000000000) := by decide +kernel


theorem score40_7 : taggedBlock7 B40 tags40_6 = (0) := by decide +kernel


theorem score40_8 : fastTagged15 B40 tags40_4 + 0 = (0) := by decide +kernel


theorem score40_9 : taggedBlock9 B40 tags40_6 = (0) := by decide +kernel


theorem score40_10 : fastTagged21 B40 tags40_4 + 0 = (-3648339479235078314518451558400) := by decide +kernel


theorem score40_11 : taggedBlock11 B40 tags40_6 = (-7387286920369392960000000000000) := by decide +kernel


theorem score40_12 : taggedBlock12 B40 tags40_6 = (0) := by decide +kernel


theorem score40_13 : fastTagged29 B40 tags40_3 + 0 = (6554136373520065271198101152000) := by decide +kernel


theorem score40_14 : fastTagged30 B40 tags40_4 + 0 = (-10934439551082252313508958243840) := by decide +kernel


theorem score40_15 : fastTagged31 B40 tags40_4 + 0 = (32892957470120149153723518328320) := by decide +kernel


theorem score40_16 : taggedBlock16 B40 tags40_6 = (-29738903570233187836975096320000) := by decide +kernel


theorem score40_17 : fastTagged37 B40 tags40_3 + 0 = (36172241150431702497105262060800) := by decide +kernel


theorem score40_18 : taggedBlock18 B40 tags40_6 = (-2502860810299597440000000000000) := by decide +kernel


theorem score40_19 : fastTagged43 B40 tags40_4 + 0 = (1966507681251040381657011916800) := by decide +kernel


theorem score40_20 : taggedBlock20 B40 tags40_6 = (-15323323769574670080000000000000) := by decide +kernel


theorem score40_21 : fastTagged48 B40 tags40_3 + 0 = (1452728352374385678797861779200) := by decide +kernel


theorem score40_22 : quadFast49 B40 tags40_2 + 0 = (16098380968661279517935502720000) := by decide +kernel


theorem score40_23 : taggedBlock23 B40 tags40_6 = (0) := by decide +kernel


theorem score40_24 : fastTagged51 B40 tags40_2 + 0 = (-5746815190834622643242289139200) := by decide +kernel


theorem score40_25 : Erdos23Certificate89H8.block25 B40 = (41617725215744418048000000000000) := by decide +kernel


theorem score40_26 : taggedBlock26 B40 tags40_6 = (-6077659322531522880000000000000) := by decide +kernel


theorem score40_27 : Erdos23Certificate89H8.compressedBlock27 B40 = (-15166458416615647680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked40 : score (Erdos23Enumeration.matrix 8 0x801044b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B40 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B40 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B40 x y = Erdos23Certificate89H8Core.B40 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B40 symmetric Erdos23Certificate89H8Core.tags40_2  Erdos23Certificate89H8Core.tags40_3  Erdos23Certificate89H8Core.tags40_4  Erdos23Certificate89H8Core.tags40_6
    Erdos23Certificate89H8Core.tagsOK40_2 Erdos23Certificate89H8Core.labelsOK40_2 Erdos23Certificate89H8Core.tagsOK40_3 Erdos23Certificate89H8Core.labelsOK40_3 Erdos23Certificate89H8Core.tagsOK40_4 Erdos23Certificate89H8Core.labelsOK40_4 Erdos23Certificate89H8Core.tagsOK40_6 Erdos23Certificate89H8Core.labelsOK40_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score40_0, Erdos23Certificate89H8Core.score40_1, Erdos23Certificate89H8Core.score40_2, Erdos23Certificate89H8Core.score40_3, Erdos23Certificate89H8Core.score40_4, Erdos23Certificate89H8Core.score40_5, Erdos23Certificate89H8Core.score40_6, Erdos23Certificate89H8Core.score40_7, Erdos23Certificate89H8Core.score40_8, Erdos23Certificate89H8Core.score40_9, Erdos23Certificate89H8Core.score40_10, Erdos23Certificate89H8Core.score40_11, Erdos23Certificate89H8Core.score40_12, Erdos23Certificate89H8Core.score40_13, Erdos23Certificate89H8Core.score40_14, Erdos23Certificate89H8Core.score40_15, Erdos23Certificate89H8Core.score40_16, Erdos23Certificate89H8Core.score40_17, Erdos23Certificate89H8Core.score40_18, Erdos23Certificate89H8Core.score40_19, Erdos23Certificate89H8Core.score40_20, Erdos23Certificate89H8Core.score40_21, Erdos23Certificate89H8Core.score40_22, Erdos23Certificate89H8Core.score40_23, Erdos23Certificate89H8Core.score40_24, Erdos23Certificate89H8Core.score40_25, Erdos23Certificate89H8Core.score40_26, Erdos23Certificate89H8Core.score40_27]
  decide +kernel

end Erdos23Certificate89H8

