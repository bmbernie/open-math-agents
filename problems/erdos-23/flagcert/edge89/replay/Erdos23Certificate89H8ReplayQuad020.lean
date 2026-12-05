import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B20 : Matrix 8 := fromRows 8 #[50, 1, 72, 4, 1, 1, 4, 0]

def tags20_2 : List (RootTag 8) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK20_2 : checkFootprintTags B20 2 tags20_2 = true := by decide +kernel
theorem labelsOK20_2 : checkTagLabels models2 tags20_2 = true := by decide +kernel

def tags20_3 : List (RootTag 8) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [2, 6, 0]), (0, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK20_3 : checkFootprintTags B20 3 tags20_3 = true := by decide +kernel
theorem labelsOK20_3 : checkTagLabels models3 tags20_3 = true := by decide +kernel

def tags20_4 : List (RootTag 8) := [(12, [0, 2, 3, 1]), (3, [0, 1, 4, 2]), (3, [0, 1, 5, 2]), (12, [0, 2, 6, 1]), (1, [0, 1, 2, 7]), (3, [0, 1, 4, 3]), (3, [0, 1, 5, 3]), (1, [0, 1, 3, 6]), (1, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (12, [0, 2, 3, 4]), (12, [0, 2, 3, 5]), (3, [2, 3, 6, 0]), (1, [2, 3, 0, 7]), (3, [0, 4, 5, 2]), (12, [0, 2, 6, 4]), (1, [0, 4, 2, 7]), (12, [0, 2, 6, 5]), (1, [0, 5, 2, 7]), (1, [2, 6, 0, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (1, [2, 3, 1, 4]), (1, [2, 3, 1, 5]), (3, [2, 3, 6, 1]), (1, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (1, [2, 6, 1, 7]), (0, [1, 3, 4, 5]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (1, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (1, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK20_4 : checkFootprintTags B20 4 tags20_4 = true := by decide +kernel
theorem labelsOK20_4 : checkTagLabels models4 tags20_4 = true := by decide +kernel

def tags20_6 : List (RootTag 8) := [(1100, [0, 2, 3, 1, 4, 5]), (1108, [0, 2, 3, 6, 1, 4]), (76, [0, 2, 3, 1, 4, 7]), (1108, [0, 2, 3, 6, 1, 5]), (76, [0, 2, 3, 1, 5, 7]), (76, [2, 0, 1, 3, 6, 7]), (1100, [0, 2, 6, 1, 4, 5]), (11, [0, 1, 4, 5, 2, 7]), (76, [0, 2, 6, 1, 4, 7]), (76, [0, 2, 6, 1, 5, 7]), (11, [0, 1, 4, 5, 3, 6]), (11, [0, 1, 4, 5, 3, 7]), (3, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 5, 3, 6, 7]), (11, [0, 1, 4, 5, 6, 7]), (1108, [0, 2, 3, 6, 4, 5]), (76, [0, 2, 3, 4, 5, 7]), (76, [2, 0, 4, 3, 6, 7]), (76, [2, 0, 5, 3, 6, 7]), (76, [0, 2, 6, 4, 5, 7]), (3, [0, 4, 5, 3, 6, 7]), (3, [2, 3, 6, 1, 4, 5]), (1, [2, 3, 1, 4, 5, 7]), (3, [2, 3, 6, 1, 4, 7]), (3, [2, 3, 6, 1, 5, 7]), (1, [2, 6, 1, 4, 5, 7]), (0, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 6, 4, 5, 7])]
theorem tagsOK20_6 : checkFootprintTags B20 6 tags20_6 = true := by decide +kernel
theorem labelsOK20_6 : checkTagLabels models6 tags20_6 = true := by decide +kernel


theorem score20_0 : Erdos23Certificate89H8.block0 B20 = (42563601283046215680000000000000) := by decide +kernel


theorem score20_1 : fastTagged1 B20 tags20_4 + 0 = (11402275496610952579635219893760) := by decide +kernel


theorem score20_2 : Erdos23Certificate89H8.independentPairScore B20 + (tg3 B20 tags20_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score20_3 : fastTagged4 B20 tags20_4 + 0 = (4376300483467026471956741936640) := by decide +kernel


theorem score20_4 : taggedBlock4 B20 tags20_6 = (0) := by decide +kernel


theorem score20_5 : Erdos23Certificate89H8.block5 B20 = (161649085893039360000000000000) := by decide +kernel


theorem score20_6 : taggedBlock6 B20 tags20_6 = (-33240722103798168960000000000000) := by decide +kernel


theorem score20_7 : taggedBlock7 B20 tags20_6 = (0) := by decide +kernel


theorem score20_8 : fastTagged15 B20 tags20_4 + 0 = (0) := by decide +kernel


theorem score20_9 : taggedBlock9 B20 tags20_6 = (0) := by decide +kernel


theorem score20_10 : fastTagged21 B20 tags20_4 + 0 = (0) := by decide +kernel


theorem score20_11 : taggedBlock11 B20 tags20_6 = (-28104178446800485144945353216000) := by decide +kernel


theorem score20_12 : taggedBlock12 B20 tags20_6 = (0) := by decide +kernel


theorem score20_13 : fastTagged29 B20 tags20_3 + 0 = (0) := by decide +kernel


theorem score20_14 : fastTagged30 B20 tags20_4 + 0 = (77559617146900047821484395569920) := by decide +kernel


theorem score20_15 : fastTagged31 B20 tags20_4 + 0 = (12475420478165018696496154928640) := by decide +kernel


theorem score20_16 : taggedBlock16 B20 tags20_6 = (-23978428631824585273894344960000) := by decide +kernel


theorem score20_17 : fastTagged37 B20 tags20_3 + 0 = (15967974875267119980896184009600) := by decide +kernel


theorem score20_18 : taggedBlock18 B20 tags20_6 = (0) := by decide +kernel


theorem score20_19 : fastTagged43 B20 tags20_4 + 0 = (-2032667145948166897579309025280) := by decide +kernel


theorem score20_20 : taggedBlock20 B20 tags20_6 = (0) := by decide +kernel


theorem score20_21 : fastTagged48 B20 tags20_3 + 0 = (-7807890955449791240390901283200) := by decide +kernel


theorem score20_22 : quadFast49 B20 tags20_2 + 0 = (-4313288811894613419900943296000) := by decide +kernel


theorem score20_23 : taggedBlock23 B20 tags20_6 = (0) := by decide +kernel


theorem score20_24 : fastTagged51 B20 tags20_2 + 0 = (2713507213014864118122780787200) := by decide +kernel


theorem score20_25 : Erdos23Certificate89H8.block25 B20 = (-22389854059704523392000000000000) := by decide +kernel


theorem score20_26 : taggedBlock26 B20 tags20_6 = (0) := by decide +kernel


theorem score20_27 : Erdos23Certificate89H8.compressedBlock27 B20 = (11644232053233225600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked20 : score (Erdos23Enumeration.matrix 8 0x20461) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B20 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B20 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B20 x y = Erdos23Certificate89H8Core.B20 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B20 symmetric Erdos23Certificate89H8Core.tags20_2  Erdos23Certificate89H8Core.tags20_3  Erdos23Certificate89H8Core.tags20_4  Erdos23Certificate89H8Core.tags20_6
    Erdos23Certificate89H8Core.tagsOK20_2 Erdos23Certificate89H8Core.labelsOK20_2 Erdos23Certificate89H8Core.tagsOK20_3 Erdos23Certificate89H8Core.labelsOK20_3 Erdos23Certificate89H8Core.tagsOK20_4 Erdos23Certificate89H8Core.labelsOK20_4 Erdos23Certificate89H8Core.tagsOK20_6 Erdos23Certificate89H8Core.labelsOK20_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score20_0, Erdos23Certificate89H8Core.score20_1, Erdos23Certificate89H8Core.score20_2, Erdos23Certificate89H8Core.score20_3, Erdos23Certificate89H8Core.score20_4, Erdos23Certificate89H8Core.score20_5, Erdos23Certificate89H8Core.score20_6, Erdos23Certificate89H8Core.score20_7, Erdos23Certificate89H8Core.score20_8, Erdos23Certificate89H8Core.score20_9, Erdos23Certificate89H8Core.score20_10, Erdos23Certificate89H8Core.score20_11, Erdos23Certificate89H8Core.score20_12, Erdos23Certificate89H8Core.score20_13, Erdos23Certificate89H8Core.score20_14, Erdos23Certificate89H8Core.score20_15, Erdos23Certificate89H8Core.score20_16, Erdos23Certificate89H8Core.score20_17, Erdos23Certificate89H8Core.score20_18, Erdos23Certificate89H8Core.score20_19, Erdos23Certificate89H8Core.score20_20, Erdos23Certificate89H8Core.score20_21, Erdos23Certificate89H8Core.score20_22, Erdos23Certificate89H8Core.score20_23, Erdos23Certificate89H8Core.score20_24, Erdos23Certificate89H8Core.score20_25, Erdos23Certificate89H8Core.score20_26, Erdos23Certificate89H8Core.score20_27]
  decide +kernel

end Erdos23Certificate89H8

