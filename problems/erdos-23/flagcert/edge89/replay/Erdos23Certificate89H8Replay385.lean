import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B385 : Matrix 8 := fromRows 8 #[230, 25, 25, 38, 38, 25, 1, 1]

def tags385_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK385_2 : checkFootprintTags B385 2 tags385_2 = true := by decide +kernel
theorem labelsOK385_2 : checkTagLabels models2 tags385_2 = true := by decide +kernel

def tags385_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [0, 7, 3]), (3, [5, 0, 4]), (1, [0, 6, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK385_3 : checkFootprintTags B385 3 tags385_3 = true := by decide +kernel
theorem labelsOK385_3 : checkTagLabels models3 tags385_3 = true := by decide +kernel

def tags385_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (13, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [0, 2, 3, 7]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (1, [0, 7, 3, 4]), (13, [0, 5, 3, 6]), (13, [0, 5, 3, 7]), (3, [0, 6, 7, 3]), (13, [0, 5, 4, 6]), (13, [0, 5, 4, 7]), (3, [0, 6, 7, 4]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK385_4 : checkFootprintTags B385 4 tags385_4 = true := by decide +kernel
theorem labelsOK385_4 : checkTagLabels models4 tags385_4 = true := by decide +kernel

def tags385_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 0, 7, 3, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [0, 3, 1, 2, 5, 7]), (1118, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 5, 6]), (1246, [0, 4, 1, 2, 5, 7]), (1118, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (3302, [1, 5, 0, 6, 3, 4]), (3302, [1, 5, 0, 7, 3, 4]), (1109, [0, 1, 3, 4, 6, 7]), (1118, [0, 3, 1, 5, 6, 7]), (1118, [0, 4, 1, 5, 6, 7]), (3302, [2, 5, 0, 6, 3, 4]), (3302, [2, 5, 0, 7, 3, 4]), (1109, [0, 2, 3, 4, 6, 7]), (1118, [0, 3, 2, 5, 6, 7]), (1118, [0, 4, 2, 5, 6, 7]), (1109, [0, 5, 3, 4, 6, 7]), (222, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 5, 6, 7]), (30, [1, 5, 3, 4, 6, 7]), (30, [2, 5, 3, 4, 6, 7])]
theorem tagsOK385_6 : checkFootprintTags B385 6 tags385_6 = true := by decide +kernel
theorem labelsOK385_6 : checkTagLabels models6 tags385_6 = true := by decide +kernel


theorem score385_0 : Erdos23Certificate89H8.block0 B385 = (-34668739754739256320000000000000) := by decide +kernel


theorem score385_1 : fastTagged1 B385 tags385_4 + 0 = (0) := by decide +kernel


theorem score385_2 : Erdos23Certificate89H8.independentPairScore B385 + (tg3 B385 tags385_6 + 0) = (0) := by decide +kernel


theorem score385_3 : fastTagged4 B385 tags385_4 + 0 = (299073579034754807301410219520) := by decide +kernel


theorem score385_4 : taggedBlock4 B385 tags385_6 = (0) := by decide +kernel


theorem score385_5 : Erdos23Certificate89H8.block5 B385 = (-1253748901479782400000000000000) := by decide +kernel


theorem score385_6 : taggedBlock6 B385 tags385_6 = (26659943261661312925007938560000) := by decide +kernel


theorem score385_7 : taggedBlock7 B385 tags385_6 = (0) := by decide +kernel


theorem score385_8 : fastTagged15 B385 tags385_4 + 0 = (1294430617484755494535601187840) := by decide +kernel


theorem score385_9 : taggedBlock9 B385 tags385_6 = (-23616614489981103360000000000000) := by decide +kernel


theorem score385_10 : fastTagged21 B385 tags385_4 + 0 = (613054515214592580426643906560) := by decide +kernel


theorem score385_11 : taggedBlock11 B385 tags385_6 = (-3223179467554273920000000000000) := by decide +kernel


theorem score385_12 : taggedBlock12 B385 tags385_6 = (-55957701321635984640000000000000) := by decide +kernel


theorem score385_13 : fastTagged29 B385 tags385_3 + 0 = (7158529013826588975540373132800) := by decide +kernel


theorem score385_14 : fastTagged30 B385 tags385_4 + 0 = (-8423355243424628609874324241920) := by decide +kernel


theorem score385_15 : fastTagged31 B385 tags385_4 + 0 = (75563251904559624429744458104320) := by decide +kernel


theorem score385_16 : taggedBlock16 B385 tags385_6 = (6460944918349078080000000000000) := by decide +kernel


theorem score385_17 : fastTagged37 B385 tags385_3 + 0 = (16538110588255054248389468390400) := by decide +kernel


theorem score385_18 : taggedBlock18 B385 tags385_6 = (27052990426813002730400399616000) := by decide +kernel


theorem score385_19 : fastTagged43 B385 tags385_4 + 0 = (11736242359504715176532022827520) := by decide +kernel


theorem score385_20 : taggedBlock20 B385 tags385_6 = (0) := by decide +kernel


theorem score385_21 : fastTagged48 B385 tags385_3 + 0 = (-11075831263683437550161314636800) := by decide +kernel


theorem score385_22 : fastTagged49 B385 tags385_2 + 0 = (3752416557673421216703683328000) := by decide +kernel


theorem score385_23 : taggedBlock23 B385 tags385_6 = (-10935085222176192000000000000000) := by decide +kernel


theorem score385_24 : fastTagged51 B385 tags385_2 + 0 = (-1456160274397726914096063244800) := by decide +kernel


theorem score385_25 : Erdos23Certificate89H8.block25 B385 = (-23884174836072182016000000000000) := by decide +kernel


theorem score385_26 : taggedBlock26 B385 tags385_6 = (1700484991796384640000000000000) := by decide +kernel


theorem score385_27 : Erdos23Certificate89H8.compressedBlock27 B385 = (-4458977142175321920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked385 : score (Erdos23Enumeration.matrix 8 0x20e5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B385 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B385 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B385 x y = Erdos23Certificate89H8Core.B385 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B385 symmetric Erdos23Certificate89H8Core.tags385_2  Erdos23Certificate89H8Core.tags385_3  Erdos23Certificate89H8Core.tags385_4  Erdos23Certificate89H8Core.tags385_6
    Erdos23Certificate89H8Core.tagsOK385_2 Erdos23Certificate89H8Core.labelsOK385_2 Erdos23Certificate89H8Core.tagsOK385_3 Erdos23Certificate89H8Core.labelsOK385_3 Erdos23Certificate89H8Core.tagsOK385_4 Erdos23Certificate89H8Core.labelsOK385_4 Erdos23Certificate89H8Core.tagsOK385_6 Erdos23Certificate89H8Core.labelsOK385_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score385_0, Erdos23Certificate89H8Core.score385_1, Erdos23Certificate89H8Core.score385_2, Erdos23Certificate89H8Core.score385_3, Erdos23Certificate89H8Core.score385_4, Erdos23Certificate89H8Core.score385_5, Erdos23Certificate89H8Core.score385_6, Erdos23Certificate89H8Core.score385_7, Erdos23Certificate89H8Core.score385_8, Erdos23Certificate89H8Core.score385_9, Erdos23Certificate89H8Core.score385_10, Erdos23Certificate89H8Core.score385_11, Erdos23Certificate89H8Core.score385_12, Erdos23Certificate89H8Core.score385_13, Erdos23Certificate89H8Core.score385_14, Erdos23Certificate89H8Core.score385_15, Erdos23Certificate89H8Core.score385_16, Erdos23Certificate89H8Core.score385_17, Erdos23Certificate89H8Core.score385_18, Erdos23Certificate89H8Core.score385_19, Erdos23Certificate89H8Core.score385_20, Erdos23Certificate89H8Core.score385_21, Erdos23Certificate89H8Core.score385_22, Erdos23Certificate89H8Core.score385_23, Erdos23Certificate89H8Core.score385_24, Erdos23Certificate89H8Core.score385_25, Erdos23Certificate89H8Core.score385_26, Erdos23Certificate89H8Core.score385_27]
  decide +kernel

end Erdos23Certificate89H8
