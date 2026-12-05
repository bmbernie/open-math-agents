import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B5 : Matrix 8 := fromRows 8 #[66, 1, 8, 4, 32, 16, 1, 0]

def tags5_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK5_2 : checkFootprintTags B5 2 tags5_2 = true := by decide +kernel
theorem labelsOK5_2 : checkTagLabels models2 tags5_2 = true := by decide +kernel

def tags5_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (1, [0, 6, 2]), (0, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [4, 5, 0]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK5_3 : checkFootprintTags B5 3 tags5_3 = true := by decide +kernel
theorem labelsOK5_3 : checkTagLabels models3 tags5_3 = true := by decide +kernel

def tags5_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (1, [0, 1, 2, 4]), (1, [0, 1, 2, 5]), (3, [0, 1, 6, 2]), (1, [0, 1, 2, 7]), (1, [0, 1, 3, 4]), (1, [0, 1, 3, 5]), (3, [0, 1, 6, 3]), (1, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (3, [0, 1, 6, 5]), (1, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (1, [2, 3, 0, 4]), (1, [2, 3, 0, 5]), (12, [0, 2, 3, 6]), (1, [2, 3, 0, 7]), (1, [4, 5, 0, 2]), (1, [0, 6, 2, 4]), (0, [0, 2, 4, 7]), (1, [0, 6, 2, 5]), (0, [0, 2, 5, 7]), (1, [0, 6, 2, 7]), (1, [4, 5, 0, 3]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (12, [0, 4, 5, 6]), (1, [4, 5, 0, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (1, [2, 3, 1, 6]), (1, [2, 3, 1, 7]), (1, [4, 5, 1, 2]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [4, 5, 1, 3]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (1, [2, 3, 4, 6]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK5_4 : checkFootprintTags B5 4 tags5_4 = true := by decide +kernel
theorem labelsOK5_4 : checkTagLabels models4 tags5_4 = true := by decide +kernel

def tags5_6 : List (RootTag 8) := [(1184, [0, 2, 4, 5, 3, 1]), (76, [0, 2, 3, 1, 6, 4]), (12, [0, 2, 3, 1, 4, 7]), (76, [0, 2, 3, 1, 6, 5]), (12, [0, 2, 3, 1, 5, 7]), (76, [0, 2, 3, 1, 6, 7]), (76, [0, 4, 5, 1, 6, 2]), (12, [0, 4, 5, 1, 2, 7]), (3, [0, 1, 6, 2, 4, 7]), (3, [0, 1, 6, 2, 5, 7]), (76, [0, 4, 5, 1, 6, 3]), (12, [0, 4, 5, 1, 3, 7]), (3, [0, 1, 6, 3, 4, 7]), (3, [0, 1, 6, 3, 5, 7]), (76, [0, 4, 5, 1, 6, 7]), (1184, [0, 2, 4, 5, 3, 6]), (12, [2, 4, 5, 3, 0, 7]), (12, [0, 2, 3, 6, 4, 7]), (12, [0, 2, 3, 6, 5, 7]), (12, [0, 4, 5, 6, 2, 7]), (12, [0, 4, 5, 6, 3, 7]), (12, [2, 4, 5, 3, 1, 6]), (12, [2, 4, 5, 3, 1, 7]), (1, [2, 3, 1, 4, 6, 7]), (1, [2, 3, 1, 5, 6, 7]), (1, [4, 5, 1, 2, 6, 7]), (1, [4, 5, 1, 3, 6, 7]), (12, [2, 4, 5, 3, 6, 7])]
theorem tagsOK5_6 : checkFootprintTags B5 6 tags5_6 = true := by decide +kernel
theorem labelsOK5_6 : checkTagLabels models6 tags5_6 = true := by decide +kernel


theorem score5_0 : Erdos23Certificate89H8.block0 B5 = (55435658122677127680000000000000) := by decide +kernel


theorem score5_1 : fastTagged1 B5 tags5_4 + 0 = (16566561205353948031821108115200) := by decide +kernel


theorem score5_2 : Erdos23Certificate89H8.independentPairScore B5 + (tg3 B5 tags5_6 + 0) = (-12115649570455472313659498496000) := by decide +kernel


theorem score5_3 : fastTagged4 B5 tags5_4 + 0 = (3421109704364314467080152684800) := by decide +kernel


theorem score5_4 : taggedBlock4 B5 tags5_6 = (0) := by decide +kernel


theorem score5_5 : Erdos23Certificate89H8.block5 B5 = (0) := by decide +kernel


theorem score5_6 : taggedBlock6 B5 tags5_6 = (14405281623015716510126413056000) := by decide +kernel


theorem score5_7 : taggedBlock7 B5 tags5_6 = (0) := by decide +kernel


theorem score5_8 : fastTagged15 B5 tags5_4 + 0 = (0) := by decide +kernel


theorem score5_9 : taggedBlock9 B5 tags5_6 = (0) := by decide +kernel


theorem score5_10 : fastTagged21 B5 tags5_4 + 0 = (0) := by decide +kernel


theorem score5_11 : taggedBlock11 B5 tags5_6 = (-98830278925721038080000000000000) := by decide +kernel


theorem score5_12 : taggedBlock12 B5 tags5_6 = (0) := by decide +kernel


theorem score5_13 : fastTagged29 B5 tags5_3 + 0 = (0) := by decide +kernel


theorem score5_14 : fastTagged30 B5 tags5_4 + 0 = (20534030580974280715855090183680) := by decide +kernel


theorem score5_15 : fastTagged31 B5 tags5_4 + 0 = (0) := by decide +kernel


theorem score5_16 : taggedBlock16 B5 tags5_6 = (45065464259482275840000000000000) := by decide +kernel


theorem score5_17 : fastTagged37 B5 tags5_3 + 0 = (3327301701362720199070357574400) := by decide +kernel


theorem score5_18 : taggedBlock18 B5 tags5_6 = (0) := by decide +kernel


theorem score5_19 : fastTagged43 B5 tags5_4 + 0 = (15108506675189251921442542878720) := by decide +kernel


theorem score5_20 : taggedBlock20 B5 tags5_6 = (0) := by decide +kernel


theorem score5_21 : fastTagged48 B5 tags5_3 + 0 = (3677150893363761400910237376000) := by decide +kernel


theorem score5_22 : fastTagged49 B5 tags5_2 + 0 = (-4468600228293665224438974912000) := by decide +kernel


theorem score5_23 : taggedBlock23 B5 tags5_6 = (0) := by decide +kernel


theorem score5_24 : fastTagged51 B5 tags5_2 + 0 = (211087995565238805095647488000) := by decide +kernel


theorem score5_25 : Erdos23Certificate89H8.block25 B5 = (-84991231071621084672000000000000) := by decide +kernel


theorem score5_26 : taggedBlock26 B5 tags5_6 = (0) := by decide +kernel


theorem score5_27 : Erdos23Certificate89H8.compressedBlock27 B5 = (22521110300036409600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked5 : score (Erdos23Enumeration.matrix 8 0xc021) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B5 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B5 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B5 x y = Erdos23Certificate89H8Core.B5 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B5 symmetric Erdos23Certificate89H8Core.tags5_2  Erdos23Certificate89H8Core.tags5_3  Erdos23Certificate89H8Core.tags5_4  Erdos23Certificate89H8Core.tags5_6
    Erdos23Certificate89H8Core.tagsOK5_2 Erdos23Certificate89H8Core.labelsOK5_2 Erdos23Certificate89H8Core.tagsOK5_3 Erdos23Certificate89H8Core.labelsOK5_3 Erdos23Certificate89H8Core.tagsOK5_4 Erdos23Certificate89H8Core.labelsOK5_4 Erdos23Certificate89H8Core.tagsOK5_6 Erdos23Certificate89H8Core.labelsOK5_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score5_0, Erdos23Certificate89H8Core.score5_1, Erdos23Certificate89H8Core.score5_2, Erdos23Certificate89H8Core.score5_3, Erdos23Certificate89H8Core.score5_4, Erdos23Certificate89H8Core.score5_5, Erdos23Certificate89H8Core.score5_6, Erdos23Certificate89H8Core.score5_7, Erdos23Certificate89H8Core.score5_8, Erdos23Certificate89H8Core.score5_9, Erdos23Certificate89H8Core.score5_10, Erdos23Certificate89H8Core.score5_11, Erdos23Certificate89H8Core.score5_12, Erdos23Certificate89H8Core.score5_13, Erdos23Certificate89H8Core.score5_14, Erdos23Certificate89H8Core.score5_15, Erdos23Certificate89H8Core.score5_16, Erdos23Certificate89H8Core.score5_17, Erdos23Certificate89H8Core.score5_18, Erdos23Certificate89H8Core.score5_19, Erdos23Certificate89H8Core.score5_20, Erdos23Certificate89H8Core.score5_21, Erdos23Certificate89H8Core.score5_22, Erdos23Certificate89H8Core.score5_23, Erdos23Certificate89H8Core.score5_24, Erdos23Certificate89H8Core.score5_25, Erdos23Certificate89H8Core.score5_26, Erdos23Certificate89H8Core.score5_27]
  decide +kernel

end Erdos23Certificate89H8
