import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B50 : Matrix 8 := fromRows 8 #[30, 33, 1, 1, 1, 194, 32, 32]

def tags50_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK50_2 : checkFootprintTags B50 2 tags50_2 = true := by decide +kernel
theorem labelsOK50_2 : checkTagLabels models2 tags50_2 = true := by decide +kernel

def tags50_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [5, 6, 0]), (1, [5, 7, 0]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK50_3 : checkFootprintTags B50 3 tags50_3 = true := by decide +kernel
theorem labelsOK50_3 : checkTagLabels models3 tags50_3 = true := by decide +kernel

def tags50_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (13, [1, 5, 6, 0]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (12, [0, 5, 6, 2]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (12, [0, 5, 6, 3]), (12, [0, 5, 7, 3]), (1, [0, 3, 6, 7]), (12, [0, 5, 6, 4]), (12, [0, 5, 7, 4]), (1, [0, 4, 6, 7]), (3, [5, 6, 7, 0]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (3, [5, 1, 6, 2]), (3, [5, 1, 7, 2]), (0, [1, 2, 6, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (3, [5, 1, 6, 3]), (3, [5, 1, 7, 3]), (0, [1, 3, 6, 7]), (3, [5, 1, 6, 4]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (11, [5, 1, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (1, [5, 6, 2, 4]), (1, [5, 7, 2, 4]), (0, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (1, [5, 6, 3, 4]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK50_4 : checkFootprintTags B50 4 tags50_4 = true := by decide +kernel
theorem labelsOK50_4 : checkTagLabels models4 tags50_4 = true := by decide +kernel

def tags50_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (1110, [0, 5, 1, 6, 2, 3]), (1110, [0, 5, 1, 7, 2, 3]), (11, [0, 1, 2, 3, 6, 7]), (1110, [0, 5, 1, 6, 2, 4]), (1110, [0, 5, 1, 7, 2, 4]), (11, [0, 1, 2, 4, 6, 7]), (1110, [5, 0, 1, 2, 6, 7]), (1110, [0, 5, 1, 6, 3, 4]), (1110, [0, 5, 1, 7, 3, 4]), (11, [0, 1, 3, 4, 6, 7]), (1110, [5, 0, 1, 3, 6, 7]), (1110, [5, 0, 1, 4, 6, 7]), (1100, [0, 5, 6, 2, 3, 4]), (1100, [0, 5, 7, 2, 3, 4]), (11, [0, 2, 3, 4, 6, 7]), (1108, [0, 5, 6, 7, 2, 3]), (1108, [0, 5, 6, 7, 2, 4]), (1108, [0, 5, 6, 7, 3, 4]), (3, [5, 1, 6, 2, 3, 4]), (3, [5, 1, 7, 2, 3, 4]), (0, [1, 2, 3, 4, 6, 7]), (11, [5, 1, 6, 7, 2, 3]), (11, [5, 1, 6, 7, 2, 4]), (11, [5, 1, 6, 7, 3, 4]), (3, [5, 6, 7, 2, 3, 4])]
theorem tagsOK50_6 : checkFootprintTags B50 6 tags50_6 = true := by decide +kernel
theorem labelsOK50_6 : checkTagLabels models6 tags50_6 = true := by decide +kernel


theorem score50_0 : Erdos23Certificate89H8.block0 B50 = (16819487603784391680000000000000) := by decide +kernel


theorem score50_1 : fastTagged1 B50 tags50_4 + 0 = (28617033743989554944427527980800) := by decide +kernel


theorem score50_2 : Erdos23Certificate89H8.independentPairScore B50 + (tg3 B50 tags50_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score50_3 : fastTagged4 B50 tags50_4 + 0 = (512900662478287407090573723840) := by decide +kernel


theorem score50_4 : taggedBlock4 B50 tags50_6 = (0) := by decide +kernel


theorem score50_5 : Erdos23Certificate89H8.block5 B50 = (-893824357290923520000000000000) := by decide +kernel


theorem score50_6 : taggedBlock6 B50 tags50_6 = (1437878597357220480000000000000) := by decide +kernel


theorem score50_7 : taggedBlock7 B50 tags50_6 = (0) := by decide +kernel


theorem score50_8 : fastTagged15 B50 tags50_4 + 0 = (0) := by decide +kernel


theorem score50_9 : taggedBlock9 B50 tags50_6 = (0) := by decide +kernel


theorem score50_10 : fastTagged21 B50 tags50_4 + 0 = (19759429534241560568302103754240) := by decide +kernel


theorem score50_11 : taggedBlock11 B50 tags50_6 = (41045442295390818420641004576000) := by decide +kernel


theorem score50_12 : taggedBlock12 B50 tags50_6 = (0) := by decide +kernel


theorem score50_13 : fastTagged29 B50 tags50_3 + 0 = (-409892905716665963888862720000) := by decide +kernel


theorem score50_14 : fastTagged30 B50 tags50_4 + 0 = (-1453998950844281777465930695680) := by decide +kernel


theorem score50_15 : fastTagged31 B50 tags50_4 + 0 = (1986663183171711599937939701760) := by decide +kernel


theorem score50_16 : taggedBlock16 B50 tags50_6 = (-5654839960930023139509192960000) := by decide +kernel


theorem score50_17 : fastTagged37 B50 tags50_3 + 0 = (-7221583446714858776972237251200) := by decide +kernel


theorem score50_18 : taggedBlock18 B50 tags50_6 = (-40629197620387363680000000000000) := by decide +kernel


theorem score50_19 : fastTagged43 B50 tags50_4 + 0 = (503708476452954714753614288640) := by decide +kernel


theorem score50_20 : taggedBlock20 B50 tags50_6 = (-3337343400764862720000000000000) := by decide +kernel


theorem score50_21 : fastTagged48 B50 tags50_3 + 0 = (-6854741974810164948556616496000) := by decide +kernel


theorem score50_22 : quadFast49 B50 tags50_2 + 0 = (1777662585940183032469446144000) := by decide +kernel


theorem score50_23 : taggedBlock23 B50 tags50_6 = (0) := by decide +kernel


theorem score50_24 : fastTagged51 B50 tags50_2 + 0 = (1971916429453616836391098867200) := by decide +kernel


theorem score50_25 : Erdos23Certificate89H8.block25 B50 = (20697856525359167616000000000000) := by decide +kernel


theorem score50_26 : taggedBlock26 B50 tags50_6 = (0) := by decide +kernel


theorem score50_27 : Erdos23Certificate89H8.compressedBlock27 B50 = (-11651109280743683520000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked50 : score (Erdos23Enumeration.matrix 8 0x410084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B50 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B50 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B50 x y = Erdos23Certificate89H8Core.B50 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B50 symmetric Erdos23Certificate89H8Core.tags50_2  Erdos23Certificate89H8Core.tags50_3  Erdos23Certificate89H8Core.tags50_4  Erdos23Certificate89H8Core.tags50_6
    Erdos23Certificate89H8Core.tagsOK50_2 Erdos23Certificate89H8Core.labelsOK50_2 Erdos23Certificate89H8Core.tagsOK50_3 Erdos23Certificate89H8Core.labelsOK50_3 Erdos23Certificate89H8Core.tagsOK50_4 Erdos23Certificate89H8Core.labelsOK50_4 Erdos23Certificate89H8Core.tagsOK50_6 Erdos23Certificate89H8Core.labelsOK50_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score50_0, Erdos23Certificate89H8Core.score50_1, Erdos23Certificate89H8Core.score50_2, Erdos23Certificate89H8Core.score50_3, Erdos23Certificate89H8Core.score50_4, Erdos23Certificate89H8Core.score50_5, Erdos23Certificate89H8Core.score50_6, Erdos23Certificate89H8Core.score50_7, Erdos23Certificate89H8Core.score50_8, Erdos23Certificate89H8Core.score50_9, Erdos23Certificate89H8Core.score50_10, Erdos23Certificate89H8Core.score50_11, Erdos23Certificate89H8Core.score50_12, Erdos23Certificate89H8Core.score50_13, Erdos23Certificate89H8Core.score50_14, Erdos23Certificate89H8Core.score50_15, Erdos23Certificate89H8Core.score50_16, Erdos23Certificate89H8Core.score50_17, Erdos23Certificate89H8Core.score50_18, Erdos23Certificate89H8Core.score50_19, Erdos23Certificate89H8Core.score50_20, Erdos23Certificate89H8Core.score50_21, Erdos23Certificate89H8Core.score50_22, Erdos23Certificate89H8Core.score50_23, Erdos23Certificate89H8Core.score50_24, Erdos23Certificate89H8Core.score50_25, Erdos23Certificate89H8Core.score50_26, Erdos23Certificate89H8Core.score50_27]
  decide +kernel

end Erdos23Certificate89H8

