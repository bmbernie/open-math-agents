import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B42 : Matrix 8 := fromRows 8 #[30, 97, 1, 1, 1, 2, 2, 0]

def tags42_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK42_2 : checkFootprintTags B42 2 tags42_2 = true := by decide +kernel
theorem labelsOK42_2 : checkTagLabels models2 tags42_2 = true := by decide +kernel

def tags42_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (1, [1, 6, 3]), (0, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK42_3 : checkFootprintTags B42 3 tags42_3 = true := by decide +kernel
theorem labelsOK42_3 : checkTagLabels models3 tags42_3 = true := by decide +kernel

def tags42_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [1, 6, 2, 3]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (3, [1, 5, 6, 2]), (1, [1, 5, 2, 7]), (1, [1, 6, 2, 7]), (1, [1, 5, 3, 4]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (3, [1, 5, 6, 3]), (1, [1, 5, 3, 7]), (1, [1, 6, 3, 7]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK42_4 : checkFootprintTags B42 4 tags42_4 = true := by decide +kernel
theorem labelsOK42_4 : checkTagLabels models4 tags42_4 = true := by decide +kernel

def tags42_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 7]), (1109, [0, 1, 5, 6, 2, 3]), (77, [0, 1, 5, 2, 3, 7]), (77, [0, 1, 6, 2, 3, 7]), (1109, [0, 1, 5, 6, 2, 4]), (77, [0, 1, 5, 2, 4, 7]), (77, [0, 1, 6, 2, 4, 7]), (77, [1, 0, 2, 5, 6, 7]), (1109, [0, 1, 5, 6, 3, 4]), (77, [0, 1, 5, 3, 4, 7]), (77, [0, 1, 6, 3, 4, 7]), (77, [1, 0, 3, 5, 6, 7]), (77, [1, 0, 4, 5, 6, 7]), (11, [0, 2, 3, 4, 5, 6]), (11, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (3, [0, 2, 4, 5, 6, 7]), (3, [0, 3, 4, 5, 6, 7]), (3, [1, 5, 6, 2, 3, 4]), (1, [1, 5, 2, 3, 4, 7]), (1, [1, 6, 2, 3, 4, 7]), (3, [1, 5, 6, 2, 3, 7]), (3, [1, 5, 6, 2, 4, 7]), (3, [1, 5, 6, 3, 4, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK42_6 : checkFootprintTags B42 6 tags42_6 = true := by decide +kernel
theorem labelsOK42_6 : checkTagLabels models6 tags42_6 = true := by decide +kernel


theorem score42_0 : Erdos23Certificate89H8.block0 B42 = (29691544443415303680000000000000) := by decide +kernel


theorem score42_1 : fastTagged1 B42 tags42_4 + 0 = (0) := by decide +kernel


theorem score42_2 : Erdos23Certificate89H8.independentPairScore B42 + (tg3 B42 tags42_6 + 0) = (318632418032397638400000000000000) := by decide +kernel


theorem score42_3 : fastTagged4 B42 tags42_4 + 0 = (4480831705201726885249183781760) := by decide +kernel


theorem score42_4 : taggedBlock4 B42 tags42_6 = (0) := by decide +kernel


theorem score42_5 : Erdos23Certificate89H8.block5 B42 = (-1297947072023521920000000000000) := by decide +kernel


theorem score42_6 : taggedBlock6 B42 tags42_6 = (-48219881234616907200000000000000) := by decide +kernel


theorem score42_7 : taggedBlock7 B42 tags42_6 = (0) := by decide +kernel


theorem score42_8 : fastTagged15 B42 tags42_4 + 0 = (0) := by decide +kernel


theorem score42_9 : taggedBlock9 B42 tags42_6 = (-61618500873647403840000000000000) := by decide +kernel


theorem score42_10 : fastTagged21 B42 tags42_4 + 0 = (-9564316848554495407227221552640) := by decide +kernel


theorem score42_11 : taggedBlock11 B42 tags42_6 = (-53432095768858699200000000000000) := by decide +kernel


theorem score42_12 : taggedBlock12 B42 tags42_6 = (0) := by decide +kernel


theorem score42_13 : fastTagged29 B42 tags42_3 + 0 = (-6992377578152874255286809763200) := by decide +kernel


theorem score42_14 : fastTagged30 B42 tags42_4 + 0 = (-77065141178414283157474321017600) := by decide +kernel


theorem score42_15 : fastTagged31 B42 tags42_4 + 0 = (-5421138511352442280467500413440) := by decide +kernel


theorem score42_16 : taggedBlock16 B42 tags42_6 = (0) := by decide +kernel


theorem score42_17 : fastTagged37 B42 tags42_3 + 0 = (-27284781030656527251993221625600) := by decide +kernel


theorem score42_18 : taggedBlock18 B42 tags42_6 = (1431187240860558720000000000000) := by decide +kernel


theorem score42_19 : fastTagged43 B42 tags42_4 + 0 = (24259646527366392030212520134400) := by decide +kernel


theorem score42_20 : taggedBlock20 B42 tags42_6 = (-59999280645619687680000000000000) := by decide +kernel


theorem score42_21 : fastTagged48 B42 tags42_3 + 0 = (-13842792683091609724211926924800) := by decide +kernel


theorem score42_22 : quadFast49 B42 tags42_2 + 0 = (-7423003865359807019657607168000) := by decide +kernel


theorem score42_23 : taggedBlock23 B42 tags42_6 = (0) := by decide +kernel


theorem score42_24 : fastTagged51 B42 tags42_2 + 0 = (2417191623467359230322792684800) := by decide +kernel


theorem score42_25 : Erdos23Certificate89H8.block25 B42 = (12921478963930817280000000000000) := by decide +kernel


theorem score42_26 : taggedBlock26 B42 tags42_6 = (0) := by decide +kernel


theorem score42_27 : Erdos23Certificate89H8.compressedBlock27 B42 = (-21803706882892851840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked42 : score (Erdos23Enumeration.matrix 8 0x1084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B42 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B42 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B42 x y = Erdos23Certificate89H8Core.B42 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B42 symmetric Erdos23Certificate89H8Core.tags42_2  Erdos23Certificate89H8Core.tags42_3  Erdos23Certificate89H8Core.tags42_4  Erdos23Certificate89H8Core.tags42_6
    Erdos23Certificate89H8Core.tagsOK42_2 Erdos23Certificate89H8Core.labelsOK42_2 Erdos23Certificate89H8Core.tagsOK42_3 Erdos23Certificate89H8Core.labelsOK42_3 Erdos23Certificate89H8Core.tagsOK42_4 Erdos23Certificate89H8Core.labelsOK42_4 Erdos23Certificate89H8Core.tagsOK42_6 Erdos23Certificate89H8Core.labelsOK42_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score42_0, Erdos23Certificate89H8Core.score42_1, Erdos23Certificate89H8Core.score42_2, Erdos23Certificate89H8Core.score42_3, Erdos23Certificate89H8Core.score42_4, Erdos23Certificate89H8Core.score42_5, Erdos23Certificate89H8Core.score42_6, Erdos23Certificate89H8Core.score42_7, Erdos23Certificate89H8Core.score42_8, Erdos23Certificate89H8Core.score42_9, Erdos23Certificate89H8Core.score42_10, Erdos23Certificate89H8Core.score42_11, Erdos23Certificate89H8Core.score42_12, Erdos23Certificate89H8Core.score42_13, Erdos23Certificate89H8Core.score42_14, Erdos23Certificate89H8Core.score42_15, Erdos23Certificate89H8Core.score42_16, Erdos23Certificate89H8Core.score42_17, Erdos23Certificate89H8Core.score42_18, Erdos23Certificate89H8Core.score42_19, Erdos23Certificate89H8Core.score42_20, Erdos23Certificate89H8Core.score42_21, Erdos23Certificate89H8Core.score42_22, Erdos23Certificate89H8Core.score42_23, Erdos23Certificate89H8Core.score42_24, Erdos23Certificate89H8Core.score42_25, Erdos23Certificate89H8Core.score42_26, Erdos23Certificate89H8Core.score42_27]
  decide +kernel

end Erdos23Certificate89H8

