import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B73 : Matrix 8 := fromRows 8 #[6, 9, 17, 34, 4, 8, 0, 0]

def tags73_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK73_2 : checkFootprintTags B73 2 tags73_2 = true := by decide +kernel
theorem labelsOK73_2 : checkTagLabels models2 tags73_2 = true := by decide +kernel

def tags73_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK73_3 : checkFootprintTags B73 3 tags73_3 = true := by decide +kernel
theorem labelsOK73_3 : checkTagLabels models3 tags73_3 = true := by decide +kernel

def tags73_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 5, 0, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 5, 4]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (12, [2, 3, 5, 4]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (1, [3, 5, 2, 6]), (1, [3, 5, 2, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK73_4 : checkFootprintTags B73 4 tags73_4 = true := by decide +kernel
theorem labelsOK73_4 : checkTagLabels models4 tags73_4 = true := by decide +kernel

def tags73_6 : List (RootTag 8) := [(1196, [2, 3, 1, 0, 5, 4]), (86, [1, 2, 0, 4, 3, 6]), (86, [1, 2, 0, 4, 3, 7]), (86, [0, 3, 1, 5, 2, 6]), (86, [0, 3, 1, 5, 2, 7]), (13, [0, 1, 3, 2, 6, 7]), (13, [0, 2, 4, 1, 5, 6]), (13, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (13, [1, 3, 5, 0, 4, 6]), (13, [1, 3, 5, 0, 4, 7]), (3, [1, 0, 3, 4, 6, 7]), (13, [1, 3, 5, 0, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (76, [2, 3, 5, 0, 4, 6]), (76, [2, 3, 5, 0, 4, 7]), (3, [2, 0, 4, 3, 6, 7]), (12, [0, 3, 5, 2, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (1, [3, 5, 0, 4, 6, 7]), (76, [3, 2, 4, 1, 5, 6]), (76, [3, 2, 4, 1, 5, 7]), (12, [1, 2, 4, 3, 6, 7]), (3, [3, 1, 5, 2, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (3, [3, 1, 5, 4, 6, 7]), (12, [2, 3, 5, 4, 6, 7])]
theorem tagsOK73_6 : checkFootprintTags B73 6 tags73_6 = true := by decide +kernel
theorem labelsOK73_6 : checkTagLabels models6 tags73_6 = true := by decide +kernel


theorem score73_0 : Erdos23Certificate89H8.block0 B73 = (42563601283046215680000000000000) := by decide +kernel


theorem score73_1 : fastTagged1 B73 tags73_4 + 0 = (703513528684508475928941408000) := by decide +kernel


theorem score73_2 : Erdos23Certificate89H8.independentPairScore B73 + (tg3 B73 tags73_6 + 0) = (0) := by decide +kernel


theorem score73_3 : fastTagged4 B73 tags73_4 + 0 = (5525555230165926833920632374400) := by decide +kernel


theorem score73_4 : taggedBlock4 B73 tags73_6 = (0) := by decide +kernel


theorem score73_5 : Erdos23Certificate89H8.block5 B73 = (0) := by decide +kernel


theorem score73_6 : taggedBlock6 B73 tags73_6 = (113861478464806154234547225600000) := by decide +kernel


theorem score73_7 : taggedBlock7 B73 tags73_6 = (0) := by decide +kernel


theorem score73_8 : fastTagged15 B73 tags73_4 + 0 = (0) := by decide +kernel


theorem score73_9 : taggedBlock9 B73 tags73_6 = (9943062273491276160000000000000) := by decide +kernel


theorem score73_10 : fastTagged21 B73 tags73_4 + 0 = (-220311450747651832468535623680) := by decide +kernel


theorem score73_11 : taggedBlock11 B73 tags73_6 = (-93027464136484416000000000000000) := by decide +kernel


theorem score73_12 : taggedBlock12 B73 tags73_6 = (2866872049088959237031310528000) := by decide +kernel


theorem score73_13 : fastTagged29 B73 tags73_3 + 0 = (-661294743496916309244982425600) := by decide +kernel


theorem score73_14 : fastTagged30 B73 tags73_4 + 0 = (-15776707818015995873187091449600) := by decide +kernel


theorem score73_15 : fastTagged31 B73 tags73_4 + 0 = (0) := by decide +kernel


theorem score73_16 : taggedBlock16 B73 tags73_6 = (-17521493074837678080000000000000) := by decide +kernel


theorem score73_17 : fastTagged37 B73 tags73_3 + 0 = (-11642345937539872577315860089600) := by decide +kernel


theorem score73_18 : taggedBlock18 B73 tags73_6 = (0) := by decide +kernel


theorem score73_19 : fastTagged43 B73 tags73_4 + 0 = (-35374999231469922954559616448000) := by decide +kernel


theorem score73_20 : taggedBlock20 B73 tags73_6 = (0) := by decide +kernel


theorem score73_21 : fastTagged48 B73 tags73_3 + 0 = (7425286573244688621341974828800) := by decide +kernel


theorem score73_22 : quadFast49 B73 tags73_2 + 0 = (4703782019906388212058057408000) := by decide +kernel


theorem score73_23 : taggedBlock23 B73 tags73_6 = (0) := by decide +kernel


theorem score73_24 : fastTagged51 B73 tags73_2 + 0 = (-2057799827184832831945991731200) := by decide +kernel


theorem score73_25 : Erdos23Certificate89H8.block25 B73 = (-23950454483054905344000000000000) := by decide +kernel


theorem score73_26 : taggedBlock26 B73 tags73_6 = (0) := by decide +kernel


theorem score73_27 : Erdos23Certificate89H8.compressedBlock27 B73 = (12507867044809678080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked73 : score (Erdos23Enumeration.matrix 8 0x2113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B73 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B73 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B73 x y = Erdos23Certificate89H8Core.B73 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B73 symmetric Erdos23Certificate89H8Core.tags73_2  Erdos23Certificate89H8Core.tags73_3  Erdos23Certificate89H8Core.tags73_4  Erdos23Certificate89H8Core.tags73_6
    Erdos23Certificate89H8Core.tagsOK73_2 Erdos23Certificate89H8Core.labelsOK73_2 Erdos23Certificate89H8Core.tagsOK73_3 Erdos23Certificate89H8Core.labelsOK73_3 Erdos23Certificate89H8Core.tagsOK73_4 Erdos23Certificate89H8Core.labelsOK73_4 Erdos23Certificate89H8Core.tagsOK73_6 Erdos23Certificate89H8Core.labelsOK73_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score73_0, Erdos23Certificate89H8Core.score73_1, Erdos23Certificate89H8Core.score73_2, Erdos23Certificate89H8Core.score73_3, Erdos23Certificate89H8Core.score73_4, Erdos23Certificate89H8Core.score73_5, Erdos23Certificate89H8Core.score73_6, Erdos23Certificate89H8Core.score73_7, Erdos23Certificate89H8Core.score73_8, Erdos23Certificate89H8Core.score73_9, Erdos23Certificate89H8Core.score73_10, Erdos23Certificate89H8Core.score73_11, Erdos23Certificate89H8Core.score73_12, Erdos23Certificate89H8Core.score73_13, Erdos23Certificate89H8Core.score73_14, Erdos23Certificate89H8Core.score73_15, Erdos23Certificate89H8Core.score73_16, Erdos23Certificate89H8Core.score73_17, Erdos23Certificate89H8Core.score73_18, Erdos23Certificate89H8Core.score73_19, Erdos23Certificate89H8Core.score73_20, Erdos23Certificate89H8Core.score73_21, Erdos23Certificate89H8Core.score73_22, Erdos23Certificate89H8Core.score73_23, Erdos23Certificate89H8Core.score73_24, Erdos23Certificate89H8Core.score73_25, Erdos23Certificate89H8Core.score73_26, Erdos23Certificate89H8Core.score73_27]
  decide +kernel

end Erdos23Certificate89H8

