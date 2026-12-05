import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B51 : Matrix 8 := fromRows 8 #[30, 33, 1, 1, 1, 66, 160, 64]

def tags51_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK51_2 : checkFootprintTags B51 2 tags51_2 = true := by decide +kernel
theorem labelsOK51_2 : checkTagLabels models2 tags51_2 = true := by decide +kernel

def tags51_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (1, [6, 7, 0]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [5, 6, 4]), (0, [4, 5, 7]), (1, [6, 7, 4]), (3, [6, 5, 7])]
theorem tagsOK51_3 : checkFootprintTags B51 3 tags51_3 = true := by decide +kernel
theorem labelsOK51_3 : checkTagLabels models3 tags51_3 = true := by decide +kernel

def tags51_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (13, [1, 5, 6, 0]), (3, [1, 0, 5, 7]), (12, [0, 6, 7, 1]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (3, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (12, [0, 5, 6, 3]), (1, [0, 3, 5, 7]), (12, [0, 6, 7, 3]), (12, [0, 5, 6, 4]), (1, [0, 4, 5, 7]), (12, [0, 6, 7, 4]), (3, [6, 5, 7, 0]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (1, [1, 5, 2, 4]), (0, [1, 2, 4, 6]), (0, [1, 2, 4, 7]), (3, [5, 1, 6, 2]), (1, [1, 5, 2, 7]), (1, [6, 7, 1, 2]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (0, [1, 3, 4, 7]), (3, [5, 1, 6, 3]), (1, [1, 5, 3, 7]), (1, [6, 7, 1, 3]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (1, [6, 7, 1, 4]), (13, [5, 6, 7, 1]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (1, [6, 7, 2, 3]), (1, [5, 6, 2, 4]), (0, [2, 4, 5, 7]), (1, [6, 7, 2, 4]), (3, [6, 5, 7, 2]), (1, [5, 6, 3, 4]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (3, [6, 5, 7, 3]), (3, [6, 5, 7, 4])]
theorem tagsOK51_4 : checkFootprintTags B51 4 tags51_4 = true := by decide +kernel
theorem labelsOK51_4 : checkTagLabels models4 tags51_4 = true := by decide +kernel

def tags51_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 6]), (75, [0, 1, 2, 3, 4, 7]), (1110, [0, 5, 1, 6, 2, 3]), (77, [0, 1, 5, 2, 3, 7]), (1100, [0, 6, 7, 1, 2, 3]), (1110, [0, 5, 1, 6, 2, 4]), (77, [0, 1, 5, 2, 4, 7]), (1100, [0, 6, 7, 1, 2, 4]), (1196, [0, 6, 5, 1, 7, 2]), (1110, [0, 5, 1, 6, 3, 4]), (77, [0, 1, 5, 3, 4, 7]), (1100, [0, 6, 7, 1, 3, 4]), (1196, [0, 6, 5, 1, 7, 3]), (1196, [0, 6, 5, 1, 7, 4]), (1100, [0, 5, 6, 2, 3, 4]), (11, [0, 2, 3, 4, 5, 7]), (1100, [0, 6, 7, 2, 3, 4]), (1108, [0, 6, 5, 7, 2, 3]), (1108, [0, 6, 5, 7, 2, 4]), (1108, [0, 6, 5, 7, 3, 4]), (3, [5, 1, 6, 2, 3, 4]), (1, [1, 5, 2, 3, 4, 7]), (1, [6, 7, 1, 2, 3, 4]), (13, [5, 6, 7, 1, 2, 3]), (13, [5, 6, 7, 1, 2, 4]), (13, [5, 6, 7, 1, 3, 4]), (3, [6, 5, 7, 2, 3, 4])]
theorem tagsOK51_6 : checkFootprintTags B51 6 tags51_6 = true := by decide +kernel
theorem labelsOK51_6 : checkTagLabels models6 tags51_6 = true := by decide +kernel


theorem score51_0 : Erdos23Certificate89H8.block0 B51 = (16819487603784391680000000000000) := by decide +kernel


theorem score51_1 : fastTagged1 B51 tags51_4 + 0 = (-1418079116849615094057397663680) := by decide +kernel


theorem score51_2 : Erdos23Certificate89H8.independentPairScore B51 + (tg3 B51 tags51_6 + 0) = (0) := by decide +kernel


theorem score51_3 : fastTagged4 B51 tags51_4 + 0 = (-1312532080484704400484150926400) := by decide +kernel


theorem score51_4 : taggedBlock4 B51 tags51_6 = (0) := by decide +kernel


theorem score51_5 : Erdos23Certificate89H8.block5 B51 = (-1074490982700791040000000000000) := by decide +kernel


theorem score51_6 : taggedBlock6 B51 tags51_6 = (-8108574063432796800000000000000) := by decide +kernel


theorem score51_7 : taggedBlock7 B51 tags51_6 = (0) := by decide +kernel


theorem score51_8 : fastTagged15 B51 tags51_4 + 0 = (0) := by decide +kernel


theorem score51_9 : taggedBlock9 B51 tags51_6 = (15928774140303319680000000000000) := by decide +kernel


theorem score51_10 : fastTagged21 B51 tags51_4 + 0 = (8724971580394910453079553658880) := by decide +kernel


theorem score51_11 : taggedBlock11 B51 tags51_6 = (-28610583104790201093773749632000) := by decide +kernel


theorem score51_12 : taggedBlock12 B51 tags51_6 = (4975048730783468211996312576000) := by decide +kernel


theorem score51_13 : fastTagged29 B51 tags51_3 + 0 = (6442596469568762743620465993600) := by decide +kernel


theorem score51_14 : fastTagged30 B51 tags51_4 + 0 = (3155380903710789774822137064960) := by decide +kernel


theorem score51_15 : fastTagged31 B51 tags51_4 + 0 = (3150721886477064686880983366400) := by decide +kernel


theorem score51_16 : taggedBlock16 B51 tags51_6 = (-5482053851959386461986712640000) := by decide +kernel


theorem score51_17 : fastTagged37 B51 tags51_3 + 0 = (-20296474795958333026302620064000) := by decide +kernel


theorem score51_18 : taggedBlock18 B51 tags51_6 = (-21038263145696689200000000000000) := by decide +kernel


theorem score51_19 : fastTagged43 B51 tags51_4 + 0 = (18963971738876427931078700002560) := by decide +kernel


theorem score51_20 : taggedBlock20 B51 tags51_6 = (-4258167968480912640000000000000) := by decide +kernel


theorem score51_21 : fastTagged48 B51 tags51_3 + 0 = (-9210675679747769077403219251200) := by decide +kernel


theorem score51_22 : quadFast49 B51 tags51_2 + 0 = (624088503055574875063601856000) := by decide +kernel


theorem score51_23 : taggedBlock23 B51 tags51_6 = (0) := by decide +kernel


theorem score51_24 : fastTagged51 B51 tags51_2 + 0 = (-1134426518857373418347520326400) := by decide +kernel


theorem score51_25 : Erdos23Certificate89H8.block25 B51 = (22159589221665891072000000000000) := by decide +kernel


theorem score51_26 : taggedBlock26 B51 tags51_6 = (0) := by decide +kernel


theorem score51_27 : Erdos23Certificate89H8.compressedBlock27 B51 = (878113365282679680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked51 : score (Erdos23Enumeration.matrix 8 0x810084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B51 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B51 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B51 x y = Erdos23Certificate89H8Core.B51 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B51 symmetric Erdos23Certificate89H8Core.tags51_2  Erdos23Certificate89H8Core.tags51_3  Erdos23Certificate89H8Core.tags51_4  Erdos23Certificate89H8Core.tags51_6
    Erdos23Certificate89H8Core.tagsOK51_2 Erdos23Certificate89H8Core.labelsOK51_2 Erdos23Certificate89H8Core.tagsOK51_3 Erdos23Certificate89H8Core.labelsOK51_3 Erdos23Certificate89H8Core.tagsOK51_4 Erdos23Certificate89H8Core.labelsOK51_4 Erdos23Certificate89H8Core.tagsOK51_6 Erdos23Certificate89H8Core.labelsOK51_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score51_0, Erdos23Certificate89H8Core.score51_1, Erdos23Certificate89H8Core.score51_2, Erdos23Certificate89H8Core.score51_3, Erdos23Certificate89H8Core.score51_4, Erdos23Certificate89H8Core.score51_5, Erdos23Certificate89H8Core.score51_6, Erdos23Certificate89H8Core.score51_7, Erdos23Certificate89H8Core.score51_8, Erdos23Certificate89H8Core.score51_9, Erdos23Certificate89H8Core.score51_10, Erdos23Certificate89H8Core.score51_11, Erdos23Certificate89H8Core.score51_12, Erdos23Certificate89H8Core.score51_13, Erdos23Certificate89H8Core.score51_14, Erdos23Certificate89H8Core.score51_15, Erdos23Certificate89H8Core.score51_16, Erdos23Certificate89H8Core.score51_17, Erdos23Certificate89H8Core.score51_18, Erdos23Certificate89H8Core.score51_19, Erdos23Certificate89H8Core.score51_20, Erdos23Certificate89H8Core.score51_21, Erdos23Certificate89H8Core.score51_22, Erdos23Certificate89H8Core.score51_23, Erdos23Certificate89H8Core.score51_24, Erdos23Certificate89H8Core.score51_25, Erdos23Certificate89H8Core.score51_26, Erdos23Certificate89H8Core.score51_27]
  decide +kernel

end Erdos23Certificate89H8

