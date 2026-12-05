import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B44 : Matrix 8 := fromRows 8 #[30, 97, 129, 1, 1, 2, 2, 4]

def tags44_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK44_2 : checkFootprintTags B44 2 tags44_2 = true := by decide +kernel
theorem labelsOK44_2 : checkTagLabels models2 tags44_2 = true := by decide +kernel

def tags44_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [1, 6, 2]), (1, [2, 7, 1]), (0, [1, 3, 4]), (1, [1, 5, 3]), (1, [1, 6, 3]), (0, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK44_3 : checkFootprintTags B44 3 tags44_3 = true := by decide +kernel
theorem labelsOK44_3 : checkTagLabels models3 tags44_3 = true := by decide +kernel

def tags44_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (13, [0, 2, 7, 3]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (13, [0, 2, 7, 4]), (1, [0, 2, 5, 6]), (3, [2, 0, 7, 5]), (3, [2, 0, 7, 6]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [1, 6, 2, 3]), (1, [2, 7, 1, 3]), (1, [1, 5, 2, 4]), (1, [1, 6, 2, 4]), (1, [2, 7, 1, 4]), (3, [1, 5, 6, 2]), (12, [1, 2, 7, 5]), (12, [1, 2, 7, 6]), (1, [1, 5, 3, 4]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (3, [1, 5, 6, 3]), (1, [1, 5, 3, 7]), (1, [1, 6, 3, 7]), (3, [1, 5, 6, 4]), (1, [1, 5, 4, 7]), (1, [1, 6, 4, 7]), (3, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (1, [2, 7, 3, 4]), (0, [2, 3, 5, 6]), (1, [2, 7, 3, 5]), (1, [2, 7, 3, 6]), (0, [2, 4, 5, 6]), (1, [2, 7, 4, 5]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK44_4 : checkFootprintTags B44 4 tags44_4 = true := by decide +kernel
theorem labelsOK44_4 : checkTagLabels models4 tags44_4 = true := by decide +kernel

def tags44_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1109, [0, 1, 5, 6, 2, 3]), (1187, [0, 1, 2, 7, 5, 3]), (1187, [0, 1, 2, 7, 6, 3]), (1109, [0, 1, 5, 6, 2, 4]), (1187, [0, 1, 2, 7, 5, 4]), (1187, [0, 1, 2, 7, 6, 4]), (1110, [1, 2, 0, 7, 5, 6]), (1109, [0, 1, 5, 6, 3, 4]), (77, [0, 1, 5, 3, 4, 7]), (77, [0, 1, 6, 3, 4, 7]), (77, [1, 0, 3, 5, 6, 7]), (77, [1, 0, 4, 5, 6, 7]), (11, [0, 2, 3, 4, 5, 6]), (77, [0, 2, 7, 3, 4, 5]), (77, [0, 2, 7, 3, 4, 6]), (13, [0, 2, 7, 3, 5, 6]), (13, [0, 2, 7, 4, 5, 6]), (3, [0, 3, 4, 5, 6, 7]), (3, [1, 5, 6, 2, 3, 4]), (12, [1, 2, 7, 5, 3, 4]), (12, [1, 2, 7, 6, 3, 4]), (76, [1, 2, 7, 5, 6, 3]), (76, [1, 2, 7, 5, 6, 4]), (3, [1, 5, 6, 3, 4, 7]), (1, [2, 7, 3, 4, 5, 6])]
theorem tagsOK44_6 : checkFootprintTags B44 6 tags44_6 = true := by decide +kernel
theorem labelsOK44_6 : checkTagLabels models6 tags44_6 = true := by decide +kernel


theorem score44_0 : Erdos23Certificate89H8.block0 B44 = (16819487603784391680000000000000) := by decide +kernel


theorem score44_1 : fastTagged1 B44 tags44_4 + 0 = (-10097307082265818861001725868160) := by decide +kernel


theorem score44_2 : Erdos23Certificate89H8.independentPairScore B44 + (tg3 B44 tags44_6 + 0) = (0) := by decide +kernel


theorem score44_3 : fastTagged4 B44 tags44_4 + 0 = (-4166741890318282041187039967040) := by decide +kernel


theorem score44_4 : taggedBlock4 B44 tags44_6 = (0) := by decide +kernel


theorem score44_5 : Erdos23Certificate89H8.block5 B44 = (-694140192364227840000000000000) := by decide +kernel


theorem score44_6 : taggedBlock6 B44 tags44_6 = (-27183822891530892573461916672000) := by decide +kernel


theorem score44_7 : taggedBlock7 B44 tags44_6 = (0) := by decide +kernel


theorem score44_8 : fastTagged15 B44 tags44_4 + 0 = (0) := by decide +kernel


theorem score44_9 : taggedBlock9 B44 tags44_6 = (-8919049945063547520000000000000) := by decide +kernel


theorem score44_10 : fastTagged21 B44 tags44_4 + 0 = (-4994814631256638361821123660800) := by decide +kernel


theorem score44_11 : taggedBlock11 B44 tags44_6 = (149912886818716781760000000000000) := by decide +kernel


theorem score44_12 : taggedBlock12 B44 tags44_6 = (0) := by decide +kernel


theorem score44_13 : fastTagged29 B44 tags44_3 + 0 = (-6306948090496127762910981158400) := by decide +kernel


theorem score44_14 : fastTagged30 B44 tags44_4 + 0 = (-33699291147749270932074652435200) := by decide +kernel


theorem score44_15 : fastTagged31 B44 tags44_4 + 0 = (-9135862687525010436820455022080) := by decide +kernel


theorem score44_16 : taggedBlock16 B44 tags44_6 = (-4056722920265621760000000000000) := by decide +kernel


theorem score44_17 : fastTagged37 B44 tags44_3 + 0 = (-19282107346653853505604714883200) := by decide +kernel


theorem score44_18 : taggedBlock18 B44 tags44_6 = (-12786947480682144000000000000000) := by decide +kernel


theorem score44_19 : fastTagged43 B44 tags44_4 + 0 = (-1478641448691140321813353793280) := by decide +kernel


theorem score44_20 : taggedBlock20 B44 tags44_6 = (-14655127257662411520000000000000) := by decide +kernel


theorem score44_21 : fastTagged48 B44 tags44_3 + 0 = (-8743524189691968286210807113600) := by decide +kernel


theorem score44_22 : quadFast49 B44 tags44_2 + 0 = (-8109456062236475538350981376000) := by decide +kernel


theorem score44_23 : taggedBlock23 B44 tags44_6 = (0) := by decide +kernel


theorem score44_24 : fastTagged51 B44 tags44_2 + 0 = (2360338586408309817617458905600) := by decide +kernel


theorem score44_25 : Erdos23Certificate89H8.block25 B44 = (12081314590054351488000000000000) := by decide +kernel


theorem score44_26 : taggedBlock26 B44 tags44_6 = (0) := by decide +kernel


theorem score44_27 : Erdos23Certificate89H8.compressedBlock27 B44 = (-7015134020009734080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked44 : score (Erdos23Enumeration.matrix 8 0x81084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B44 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B44 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B44 x y = Erdos23Certificate89H8Core.B44 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B44 symmetric Erdos23Certificate89H8Core.tags44_2  Erdos23Certificate89H8Core.tags44_3  Erdos23Certificate89H8Core.tags44_4  Erdos23Certificate89H8Core.tags44_6
    Erdos23Certificate89H8Core.tagsOK44_2 Erdos23Certificate89H8Core.labelsOK44_2 Erdos23Certificate89H8Core.tagsOK44_3 Erdos23Certificate89H8Core.labelsOK44_3 Erdos23Certificate89H8Core.tagsOK44_4 Erdos23Certificate89H8Core.labelsOK44_4 Erdos23Certificate89H8Core.tagsOK44_6 Erdos23Certificate89H8Core.labelsOK44_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score44_0, Erdos23Certificate89H8Core.score44_1, Erdos23Certificate89H8Core.score44_2, Erdos23Certificate89H8Core.score44_3, Erdos23Certificate89H8Core.score44_4, Erdos23Certificate89H8Core.score44_5, Erdos23Certificate89H8Core.score44_6, Erdos23Certificate89H8Core.score44_7, Erdos23Certificate89H8Core.score44_8, Erdos23Certificate89H8Core.score44_9, Erdos23Certificate89H8Core.score44_10, Erdos23Certificate89H8Core.score44_11, Erdos23Certificate89H8Core.score44_12, Erdos23Certificate89H8Core.score44_13, Erdos23Certificate89H8Core.score44_14, Erdos23Certificate89H8Core.score44_15, Erdos23Certificate89H8Core.score44_16, Erdos23Certificate89H8Core.score44_17, Erdos23Certificate89H8Core.score44_18, Erdos23Certificate89H8Core.score44_19, Erdos23Certificate89H8Core.score44_20, Erdos23Certificate89H8Core.score44_21, Erdos23Certificate89H8Core.score44_22, Erdos23Certificate89H8Core.score44_23, Erdos23Certificate89H8Core.score44_24, Erdos23Certificate89H8Core.score44_25, Erdos23Certificate89H8Core.score44_26, Erdos23Certificate89H8Core.score44_27]
  decide +kernel

end Erdos23Certificate89H8

