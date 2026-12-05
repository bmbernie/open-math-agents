import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B326 : Matrix 8 := fromRows 8 #[6, 57, 57, 6, 6, 6, 128, 64]

def tags326_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK326_2 : checkFootprintTags B326 2 tags326_2 = true := by decide +kernel
theorem labelsOK326_2 : checkTagLabels models2 tags326_2 = true := by decide +kernel

def tags326_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK326_3 : checkFootprintTags B326 3 tags326_3 = true := by decide +kernel
theorem labelsOK326_3 : checkTagLabels models3 tags326_3 = true := by decide +kernel

def tags326_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (12, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (1, [6, 7, 0, 3]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (12, [1, 6, 7, 4]), (12, [1, 6, 7, 5]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK326_4 : checkFootprintTags B326 4 tags326_4 = true := by decide +kernel
theorem labelsOK326_4 : checkTagLabels models4 tags326_4 = true := by decide +kernel

def tags326_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (222, [1, 2, 0, 3, 5, 6]), (222, [1, 2, 0, 3, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (222, [1, 2, 0, 4, 5, 6]), (222, [1, 2, 0, 4, 5, 7]), (3296, [0, 4, 6, 7, 1, 2]), (3296, [0, 5, 6, 7, 1, 2]), (75, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (1100, [1, 6, 7, 0, 3, 4]), (1100, [1, 6, 7, 0, 3, 5]), (1100, [1, 6, 7, 0, 4, 5]), (75, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 5, 7]), (1100, [2, 6, 7, 0, 3, 4]), (1100, [2, 6, 7, 0, 3, 5]), (1100, [2, 6, 7, 0, 4, 5]), (1, [6, 7, 0, 3, 4, 5]), (222, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (3296, [1, 2, 6, 7, 3, 5]), (3296, [1, 2, 6, 7, 4, 5]), (1100, [1, 6, 7, 3, 4, 5]), (1100, [2, 6, 7, 3, 4, 5])]
theorem tagsOK326_6 : checkFootprintTags B326 6 tags326_6 = true := by decide +kernel
theorem labelsOK326_6 : checkTagLabels models6 tags326_6 = true := by decide +kernel


theorem score326_0 : Erdos23Certificate89H8.block0 B326 = (-8924626075477432320000000000000) := by decide +kernel


theorem score326_1 : fastTagged1 B326 tags326_4 + 0 = (-2419386403585921403652574617600) := by decide +kernel


theorem score326_2 : Erdos23Certificate89H8.independentPairScore B326 + (tg3 B326 tags326_6 + 0) = (0) := by decide +kernel


theorem score326_3 : fastTagged4 B326 tags326_4 + 0 = (-9586963522446595517109150282240) := by decide +kernel


theorem score326_4 : taggedBlock4 B326 tags326_6 = (39671485162122224352441443328000) := by decide +kernel


theorem score326_5 : Erdos23Certificate89H8.block5 B326 = (-565047881940326400000000000000) := by decide +kernel


theorem score326_6 : taggedBlock6 B326 tags326_6 = (-212513865574125511113567252480000) := by decide +kernel


theorem score326_7 : taggedBlock7 B326 tags326_6 = (0) := by decide +kernel


theorem score326_8 : fastTagged15 B326 tags326_4 + 0 = (38050961331318091218960891840000) := by decide +kernel


theorem score326_9 : taggedBlock9 B326 tags326_6 = (0) := by decide +kernel


theorem score326_10 : fastTagged21 B326 tags326_4 + 0 = (0) := by decide +kernel


theorem score326_11 : taggedBlock11 B326 tags326_6 = (-23699962965641276160000000000000) := by decide +kernel


theorem score326_12 : taggedBlock12 B326 tags326_6 = (0) := by decide +kernel


theorem score326_13 : fastTagged29 B326 tags326_3 + 0 = (0) := by decide +kernel


theorem score326_14 : fastTagged30 B326 tags326_4 + 0 = (14379885794135723626446762769920) := by decide +kernel


theorem score326_15 : fastTagged31 B326 tags326_4 + 0 = (-22165730791811651755604288102400) := by decide +kernel


theorem score326_16 : taggedBlock16 B326 tags326_6 = (-80719981014358714035912791040000) := by decide +kernel


theorem score326_17 : fastTagged37 B326 tags326_3 + 0 = (-12738553426235804424248739686400) := by decide +kernel


theorem score326_18 : taggedBlock18 B326 tags326_6 = (-730179603670809600000000000000) := by decide +kernel


theorem score326_19 : fastTagged43 B326 tags326_4 + 0 = (-47290330471262813692536747386880) := by decide +kernel


theorem score326_20 : taggedBlock20 B326 tags326_6 = (41096668111427174400000000000000) := by decide +kernel


theorem score326_21 : fastTagged48 B326 tags326_3 + 0 = (11889965031719027903045818329600) := by decide +kernel


theorem score326_22 : fastTagged49 B326 tags326_2 + 0 = (3708702818833808174278040064000) := by decide +kernel


theorem score326_23 : taggedBlock23 B326 tags326_6 = (0) := by decide +kernel


theorem score326_24 : fastTagged51 B326 tags326_2 + 0 = (-498791584319191306869116160000) := by decide +kernel


theorem score326_25 : Erdos23Certificate89H8.block25 B326 = (20332426286087967744000000000000) := by decide +kernel


theorem score326_26 : taggedBlock26 B326 tags326_6 = (0) := by decide +kernel


theorem score326_27 : Erdos23Certificate89H8.compressedBlock27 B326 = (4597607570412447360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked326 : score (Erdos23Enumeration.matrix 8 0x80019b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B326 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B326 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B326 x y = Erdos23Certificate89H8Core.B326 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B326 symmetric Erdos23Certificate89H8Core.tags326_2  Erdos23Certificate89H8Core.tags326_3  Erdos23Certificate89H8Core.tags326_4  Erdos23Certificate89H8Core.tags326_6
    Erdos23Certificate89H8Core.tagsOK326_2 Erdos23Certificate89H8Core.labelsOK326_2 Erdos23Certificate89H8Core.tagsOK326_3 Erdos23Certificate89H8Core.labelsOK326_3 Erdos23Certificate89H8Core.tagsOK326_4 Erdos23Certificate89H8Core.labelsOK326_4 Erdos23Certificate89H8Core.tagsOK326_6 Erdos23Certificate89H8Core.labelsOK326_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score326_0, Erdos23Certificate89H8Core.score326_1, Erdos23Certificate89H8Core.score326_2, Erdos23Certificate89H8Core.score326_3, Erdos23Certificate89H8Core.score326_4, Erdos23Certificate89H8Core.score326_5, Erdos23Certificate89H8Core.score326_6, Erdos23Certificate89H8Core.score326_7, Erdos23Certificate89H8Core.score326_8, Erdos23Certificate89H8Core.score326_9, Erdos23Certificate89H8Core.score326_10, Erdos23Certificate89H8Core.score326_11, Erdos23Certificate89H8Core.score326_12, Erdos23Certificate89H8Core.score326_13, Erdos23Certificate89H8Core.score326_14, Erdos23Certificate89H8Core.score326_15, Erdos23Certificate89H8Core.score326_16, Erdos23Certificate89H8Core.score326_17, Erdos23Certificate89H8Core.score326_18, Erdos23Certificate89H8Core.score326_19, Erdos23Certificate89H8Core.score326_20, Erdos23Certificate89H8Core.score326_21, Erdos23Certificate89H8Core.score326_22, Erdos23Certificate89H8Core.score326_23, Erdos23Certificate89H8Core.score326_24, Erdos23Certificate89H8Core.score326_25, Erdos23Certificate89H8Core.score326_26, Erdos23Certificate89H8Core.score326_27]
  decide +kernel

end Erdos23Certificate89H8
