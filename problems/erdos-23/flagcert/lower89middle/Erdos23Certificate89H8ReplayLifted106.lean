import Erdos23Certificate89H7SmallLookup106
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B106 : Matrix 8 := fromRows 8 #[134, 9, 81, 98, 36, 24, 12, 1]

def tags106_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK106_2 : checkFootprintTags B106 2 tags106_2 = true := by decide +kernel
theorem labelsOK106_2 : checkTagLabels models2 tags106_2 = true := by decide +kernel

def tags106_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (1, [0, 7, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK106_3 : checkFootprintTags B106 3 tags106_3 = true := by decide +kernel
theorem labelsOK106_3 : checkTagLabels models3 tags106_3 = true := by decide +kernel

def tags106_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (13, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (3, [0, 1, 7, 4]), (1, [0, 1, 5, 6]), (3, [0, 1, 7, 5]), (3, [0, 1, 7, 6]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (3, [0, 2, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (13, [0, 2, 6, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (1, [0, 7, 3, 4]), (3, [3, 5, 6, 0]), (12, [0, 3, 5, 7]), (12, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (12, [0, 4, 5, 7]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (1, [2, 6, 1, 7]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (1, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (3, [3, 1, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (1, [2, 4, 3, 7]), (13, [3, 6, 2, 5]), (1, [3, 5, 2, 7]), (3, [6, 2, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (13, [3, 5, 4, 6]), (3, [5, 3, 4, 7]), (1, [3, 6, 4, 7]), (3, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK106_4 : checkFootprintTags B106 4 tags106_4 = true := by decide +kernel
theorem labelsOK106_4 : checkTagLabels models4 tags106_4 = true := by decide +kernel

def tags106_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (1187, [0, 1, 2, 4, 3, 7]), (1260, [3, 0, 2, 6, 1, 5]), (1110, [0, 3, 1, 5, 2, 7]), (1260, [0, 3, 6, 2, 1, 7]), (1187, [2, 0, 4, 5, 1, 6]), (1110, [0, 4, 2, 5, 1, 7]), (1109, [0, 2, 4, 6, 1, 7]), (77, [0, 2, 6, 1, 7, 5]), (1187, [3, 1, 5, 4, 0, 6]), (1196, [0, 5, 3, 1, 4, 7]), (86, [0, 3, 1, 6, 7, 4]), (1110, [3, 0, 1, 7, 5, 6]), (76, [0, 4, 5, 1, 7, 6]), (1260, [2, 3, 5, 4, 6, 0]), (1196, [0, 5, 4, 2, 3, 7]), (1187, [2, 0, 6, 3, 7, 4]), (1196, [0, 3, 6, 2, 5, 7]), (1187, [2, 0, 4, 5, 7, 6]), (1185, [3, 5, 0, 7, 4, 6]), (1260, [3, 2, 4, 5, 6, 1]), (86, [3, 4, 5, 2, 1, 7]), (86, [2, 3, 6, 1, 4, 7]), (77, [3, 6, 2, 1, 5, 7]), (13, [2, 4, 5, 6, 1, 7]), (77, [3, 5, 4, 1, 6, 7]), (236, [2, 3, 5, 4, 6, 7])]
theorem tagsOK106_6 : checkFootprintTags B106 6 tags106_6 = true := by decide +kernel
theorem labelsOK106_6 : checkTagLabels models6 tags106_6 = true := by decide +kernel


theorem score106_0 : Erdos23Certificate89H8.block0 B106 = (-8924626075477432320000000000000) := by decide +kernel


theorem score106_1 : fastTagged1 B106 tags106_4 + 0 = (729512749935605877057449519040) := by decide +kernel


theorem score106_2 : Erdos23Certificate89H8.independentPairScore B106 + (tg3 B106 tags106_6 + 0) = (0) := by decide +kernel


theorem score106_3 : fastTagged4 B106 tags106_4 + 0 = (113235291912096081703727283840) := by decide +kernel


theorem score106_4 : taggedBlock4 B106 tags106_6 = (0) := by decide +kernel


theorem score106_5 : Erdos23Certificate89H8.block5 B106 = (223456089322730880000000000000) := by decide +kernel


theorem score106_6 : taggedBlock6 B106 tags106_6 = (0) := by decide +kernel


theorem score106_7 : taggedBlock7 B106 tags106_6 = (-5436722815121358623723946624000) := by decide +kernel


theorem score106_8 : fastTagged15 B106 tags106_4 + 0 = (0) := by decide +kernel


theorem score106_9 : taggedBlock9 B106 tags106_6 = (40693775080191111648000000000000) := by decide +kernel


theorem score106_10 : fastTagged21 B106 tags106_4 + 0 = (492896390367877616553386849280) := by decide +kernel


theorem score106_11 : taggedBlock11 B106 tags106_6 = (0) := by decide +kernel


theorem score106_12 : taggedBlock12 B106 tags106_6 = (-7210739949641396651201862528000) := by decide +kernel


theorem score106_13 : memoGram29 B106 tags106_3 + 0 = (-1841726612153675348757625939200) := by
  have symm : Symmetric B106 := by
    change ∀ a b : Fin 8, B106 a b = B106 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B106 tags106_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B106 symm tags106_3 tagsOK106_3 labelsOK106_3,
    ← Erdos23Certificate89H8.coreBlock13 B106 symm]
  have same : B106 = Erdos23Enumeration.matrix 8 0x266113 := packedMatrix_eq 8 0x266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_106


theorem score106_14 : fusedGram30 B106 tags106_4 + 0 = (-8163011529387967942752587078400) := by decide +kernel


theorem score106_15 : fastTagged31 B106 tags106_4 + 0 = (-3799954643890928751269216609280) := by decide +kernel


theorem score106_16 : taggedBlock16 B106 tags106_6 = (-5167666254879559341982963584000) := by decide +kernel


theorem score106_17 : memoGram37 B106 tags106_3 + 0 = (1734208576329979730370306470400) := by
  have symm : Symmetric B106 := by
    change ∀ a b : Fin 8, B106 a b = B106 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B106 tags106_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B106 symm tags106_3 tagsOK106_3 labelsOK106_3,
    ← Erdos23Certificate89H8.coreBlock17 B106 symm]
  have same : B106 = Erdos23Enumeration.matrix 8 0x266113 := packedMatrix_eq 8 0x266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_106


theorem score106_18 : taggedBlock18 B106 tags106_6 = (16873942919484198240000000000000) := by decide +kernel


theorem score106_19 : fastTagged43 B106 tags106_4 + 0 = (-10408464575785886027316741722880) := by decide +kernel


theorem score106_20 : taggedBlock20 B106 tags106_6 = (5124258413976461760000000000000) := by decide +kernel


theorem score106_21 : memoGram48 B106 tags106_3 + 0 = (-1368097067917978360225490304000) := by
  have symm : Symmetric B106 := by
    change ∀ a b : Fin 8, B106 a b = B106 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B106 tags106_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B106 symm tags106_3 tagsOK106_3 labelsOK106_3,
    ← Erdos23Certificate89H8.coreBlock21 B106 symm]
  have same : B106 = Erdos23Enumeration.matrix 8 0x266113 := packedMatrix_eq 8 0x266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_106


theorem score106_22 : quadFast49 B106 tags106_2 + 0 = (704637466577048708729182080000) := by
  have symm : Symmetric B106 := by
    change ∀ a b : Fin 8, B106 a b = B106 b a
    decide +kernel
  rw [quadFast_eq49 B106 symm tags106_2 tagsOK106_2]
  change taggedBlock22 B106 tags106_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B106 symm tags106_2 tagsOK106_2 labelsOK106_2,
    ← Erdos23Certificate89H8.coreBlock22 B106 symm]
  have same : B106 = Erdos23Enumeration.matrix 8 0x266113 := packedMatrix_eq 8 0x266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_106


theorem score106_23 : taggedBlock23 B106 tags106_6 = (0) := by decide +kernel


theorem score106_24 : memoGram51 B106 tags106_2 + 0 = (-272948775162981052735894694400) := by
  have symm : Symmetric B106 := by
    change ∀ a b : Fin 8, B106 a b = B106 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B106 tags106_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B106 symm tags106_2 tagsOK106_2 labelsOK106_2,
    ← Erdos23Certificate89H8.coreBlock24 B106 symm]
  have same : B106 = Erdos23Enumeration.matrix 8 0x266113 := packedMatrix_eq 8 0x266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_106


theorem score106_25 : Erdos23Certificate89H8.block25 B106 = (-9346079794843782144000000000000) := by decide +kernel


theorem score106_26 : taggedBlock26 B106 tags106_6 = (0) := by decide +kernel


theorem score106_27 : Erdos23Certificate89H8.compressedBlock27 B106 = (-4872540147871777920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked106 : score (Erdos23Enumeration.matrix 8 0x266113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B106 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B106 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B106 x y = Erdos23Certificate89H8Core.B106 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B106 symmetric Erdos23Certificate89H8Core.tags106_2  Erdos23Certificate89H8Core.tags106_3  Erdos23Certificate89H8Core.tags106_4  Erdos23Certificate89H8Core.tags106_6
    Erdos23Certificate89H8Core.tagsOK106_2 Erdos23Certificate89H8Core.labelsOK106_2 Erdos23Certificate89H8Core.tagsOK106_3 Erdos23Certificate89H8Core.labelsOK106_3 Erdos23Certificate89H8Core.tagsOK106_4 Erdos23Certificate89H8Core.labelsOK106_4 Erdos23Certificate89H8Core.tagsOK106_6 Erdos23Certificate89H8Core.labelsOK106_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score106_0, Erdos23Certificate89H8Core.score106_1, Erdos23Certificate89H8Core.score106_2, Erdos23Certificate89H8Core.score106_3, Erdos23Certificate89H8Core.score106_4, Erdos23Certificate89H8Core.score106_5, Erdos23Certificate89H8Core.score106_6, Erdos23Certificate89H8Core.score106_7, Erdos23Certificate89H8Core.score106_8, Erdos23Certificate89H8Core.score106_9, Erdos23Certificate89H8Core.score106_10, Erdos23Certificate89H8Core.score106_11, Erdos23Certificate89H8Core.score106_12, Erdos23Certificate89H8Core.score106_13, Erdos23Certificate89H8Core.score106_14, Erdos23Certificate89H8Core.score106_15, Erdos23Certificate89H8Core.score106_16, Erdos23Certificate89H8Core.score106_17, Erdos23Certificate89H8Core.score106_18, Erdos23Certificate89H8Core.score106_19, Erdos23Certificate89H8Core.score106_20, Erdos23Certificate89H8Core.score106_21, Erdos23Certificate89H8Core.score106_22, Erdos23Certificate89H8Core.score106_23, Erdos23Certificate89H8Core.score106_24, Erdos23Certificate89H8Core.score106_25, Erdos23Certificate89H8Core.score106_26, Erdos23Certificate89H8Core.score106_27]
  decide +kernel

end Erdos23Certificate89H8
