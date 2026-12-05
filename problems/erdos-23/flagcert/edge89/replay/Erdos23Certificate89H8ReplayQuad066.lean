import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B66 : Matrix 8 := fromRows 8 #[14, 17, 1, 1, 34, 16, 0, 0]

def tags66_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK66_2 : checkFootprintTags B66 2 tags66_2 = true := by decide +kernel
theorem labelsOK66_2 : checkTagLabels models2 tags66_2 = true := by decide +kernel

def tags66_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK66_3 : checkFootprintTags B66 3 tags66_3 = true := by decide +kernel
theorem labelsOK66_3 : checkTagLabels models3 tags66_3 = true := by decide +kernel

def tags66_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [1, 4, 5, 0]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (12, [0, 4, 5, 2]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 4, 5, 3]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (3, [4, 1, 5, 2]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [4, 1, 5, 3]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [4, 5, 2, 3]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [4, 5, 2, 6]), (1, [4, 5, 2, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [4, 5, 3, 6]), (1, [4, 5, 3, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK66_4 : checkFootprintTags B66 4 tags66_4 = true := by decide +kernel
theorem labelsOK66_4 : checkTagLabels models4 tags66_4 = true := by decide +kernel

def tags66_6 : List (RootTag 8) := [(1110, [0, 4, 1, 5, 2, 3]), (77, [0, 1, 4, 2, 3, 6]), (77, [0, 1, 4, 2, 3, 7]), (11, [0, 1, 2, 3, 5, 6]), (11, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (86, [0, 4, 1, 5, 2, 6]), (86, [0, 4, 1, 5, 2, 7]), (13, [0, 1, 4, 2, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (86, [0, 4, 1, 5, 3, 6]), (86, [0, 4, 1, 5, 3, 7]), (13, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 3, 5, 6, 7]), (13, [1, 4, 5, 0, 6, 7]), (76, [0, 4, 5, 2, 3, 6]), (76, [0, 4, 5, 2, 3, 7]), (3, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (12, [0, 4, 5, 2, 6, 7]), (12, [0, 4, 5, 3, 6, 7]), (3, [4, 1, 5, 2, 3, 6]), (3, [4, 1, 5, 2, 3, 7]), (1, [1, 4, 2, 3, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (3, [4, 1, 5, 2, 6, 7]), (3, [4, 1, 5, 3, 6, 7]), (1, [4, 5, 2, 3, 6, 7])]
theorem tagsOK66_6 : checkFootprintTags B66 6 tags66_6 = true := by decide +kernel
theorem labelsOK66_6 : checkTagLabels models6 tags66_6 = true := by decide +kernel


theorem score66_0 : Erdos23Certificate89H8.block0 B66 = (42563601283046215680000000000000) := by decide +kernel


theorem score66_1 : fastTagged1 B66 tags66_4 + 0 = (4912005373959922320117876382080) := by decide +kernel


theorem score66_2 : Erdos23Certificate89H8.independentPairScore B66 + (tg3 B66 tags66_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score66_3 : fastTagged4 B66 tags66_4 + 0 = (5145457954903399318573531799040) := by decide +kernel


theorem score66_4 : taggedBlock4 B66 tags66_6 = (0) := by decide +kernel


theorem score66_5 : Erdos23Certificate89H8.block5 B66 = (394613944974184320000000000000) := by decide +kernel


theorem score66_6 : taggedBlock6 B66 tags66_6 = (1468816093040232652761830400000) := by decide +kernel


theorem score66_7 : taggedBlock7 B66 tags66_6 = (0) := by decide +kernel


theorem score66_8 : fastTagged15 B66 tags66_4 + 0 = (0) := by decide +kernel


theorem score66_9 : taggedBlock9 B66 tags66_6 = (-8248505588766495360000000000000) := by decide +kernel


theorem score66_10 : fastTagged21 B66 tags66_4 + 0 = (4993421492272370587426068145920) := by decide +kernel


theorem score66_11 : taggedBlock11 B66 tags66_6 = (-8037747424491523200000000000000) := by decide +kernel


theorem score66_12 : taggedBlock12 B66 tags66_6 = (0) := by decide +kernel


theorem score66_13 : fastTagged29 B66 tags66_3 + 0 = (-1073071868464418998298669884800) := by decide +kernel


theorem score66_14 : fastTagged30 B66 tags66_4 + 0 = (28720429056609531581112707531520) := by decide +kernel


theorem score66_15 : fastTagged31 B66 tags66_4 + 0 = (1706989937272399160976558163200) := by decide +kernel


theorem score66_16 : taggedBlock16 B66 tags66_6 = (-8760746537418839040000000000000) := by decide +kernel


theorem score66_17 : fastTagged37 B66 tags66_3 + 0 = (14912862363887538105627771830400) := by decide +kernel


theorem score66_18 : taggedBlock18 B66 tags66_6 = (-5689355209341471360000000000000) := by decide +kernel


theorem score66_19 : fastTagged43 B66 tags66_4 + 0 = (-3997741045474428458424136047360) := by decide +kernel


theorem score66_20 : taggedBlock20 B66 tags66_6 = (-12127848865760960640000000000000) := by decide +kernel


theorem score66_21 : fastTagged48 B66 tags66_3 + 0 = (4386128801150456121357943670400) := by decide +kernel


theorem score66_22 : quadFast49 B66 tags66_2 + 0 = (862157908162538378149163328000) := by decide +kernel


theorem score66_23 : taggedBlock23 B66 tags66_6 = (0) := by decide +kernel


theorem score66_24 : fastTagged51 B66 tags66_2 + 0 = (975184224803187752187328032000) := by decide +kernel


theorem score66_25 : Erdos23Certificate89H8.block25 B66 = (-14036270695496590464000000000000) := by decide +kernel


theorem score66_26 : taggedBlock26 B66 tags66_6 = (0) := by decide +kernel


theorem score66_27 : Erdos23Certificate89H8.compressedBlock27 B66 = (7935234669040472640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked66 : score (Erdos23Enumeration.matrix 8 0x408b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B66 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B66 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B66 x y = Erdos23Certificate89H8Core.B66 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B66 symmetric Erdos23Certificate89H8Core.tags66_2  Erdos23Certificate89H8Core.tags66_3  Erdos23Certificate89H8Core.tags66_4  Erdos23Certificate89H8Core.tags66_6
    Erdos23Certificate89H8Core.tagsOK66_2 Erdos23Certificate89H8Core.labelsOK66_2 Erdos23Certificate89H8Core.tagsOK66_3 Erdos23Certificate89H8Core.labelsOK66_3 Erdos23Certificate89H8Core.tagsOK66_4 Erdos23Certificate89H8Core.labelsOK66_4 Erdos23Certificate89H8Core.tagsOK66_6 Erdos23Certificate89H8Core.labelsOK66_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score66_0, Erdos23Certificate89H8Core.score66_1, Erdos23Certificate89H8Core.score66_2, Erdos23Certificate89H8Core.score66_3, Erdos23Certificate89H8Core.score66_4, Erdos23Certificate89H8Core.score66_5, Erdos23Certificate89H8Core.score66_6, Erdos23Certificate89H8Core.score66_7, Erdos23Certificate89H8Core.score66_8, Erdos23Certificate89H8Core.score66_9, Erdos23Certificate89H8Core.score66_10, Erdos23Certificate89H8Core.score66_11, Erdos23Certificate89H8Core.score66_12, Erdos23Certificate89H8Core.score66_13, Erdos23Certificate89H8Core.score66_14, Erdos23Certificate89H8Core.score66_15, Erdos23Certificate89H8Core.score66_16, Erdos23Certificate89H8Core.score66_17, Erdos23Certificate89H8Core.score66_18, Erdos23Certificate89H8Core.score66_19, Erdos23Certificate89H8Core.score66_20, Erdos23Certificate89H8Core.score66_21, Erdos23Certificate89H8Core.score66_22, Erdos23Certificate89H8Core.score66_23, Erdos23Certificate89H8Core.score66_24, Erdos23Certificate89H8Core.score66_25, Erdos23Certificate89H8Core.score66_26, Erdos23Certificate89H8Core.score66_27]
  decide +kernel

end Erdos23Certificate89H8

