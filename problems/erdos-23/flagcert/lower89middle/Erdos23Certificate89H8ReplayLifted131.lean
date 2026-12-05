import Erdos23Certificate89H7SmallLookup131
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B131 : Matrix 8 := fromRows 8 #[38, 9, 17, 18, 12, 193, 32, 32]

def tags131_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK131_2 : checkFootprintTags B131 2 tags131_2 = true := by decide +kernel
theorem labelsOK131_2 : checkTagLabels models2 tags131_2 = true := by decide +kernel

def tags131_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK131_3 : checkFootprintTags B131 3 tags131_3 = true := by decide +kernel
theorem labelsOK131_3 : checkTagLabels models3 tags131_3 = true := by decide +kernel

def tags131_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (13, [0, 5, 6, 1]), (13, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (3, [5, 0, 7, 3]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (11, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (12, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (1, [5, 6, 1, 4]), (1, [5, 7, 1, 4]), (0, [1, 4, 6, 7]), (3, [5, 6, 7, 1]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK131_4 : checkFootprintTags B131 4 tags131_4 = true := by decide +kernel
theorem labelsOK131_4 : checkTagLabels models4 tags131_4 = true := by decide +kernel

def tags131_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1187, [0, 1, 5, 6, 3, 2]), (1187, [0, 1, 5, 7, 3, 2]), (13, [0, 1, 3, 2, 6, 7]), (1187, [0, 2, 5, 6, 4, 1]), (1187, [0, 2, 5, 7, 4, 1]), (13, [0, 2, 4, 1, 6, 7]), (1109, [0, 5, 6, 7, 1, 2]), (1196, [3, 5, 0, 1, 6, 4]), (1196, [3, 5, 0, 1, 7, 4]), (13, [1, 3, 4, 0, 6, 7]), (1110, [5, 1, 0, 3, 6, 7]), (77, [5, 0, 1, 6, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (1196, [4, 5, 0, 2, 7, 3]), (13, [2, 4, 3, 0, 6, 7]), (77, [5, 0, 2, 6, 7, 3]), (1110, [5, 2, 0, 4, 6, 7]), (1100, [5, 3, 4, 0, 6, 7]), (1185, [3, 4, 5, 6, 2, 1]), (1185, [3, 4, 5, 7, 2, 1]), (13, [3, 4, 2, 1, 6, 7]), (76, [5, 1, 3, 6, 7, 2]), (76, [5, 2, 4, 6, 7, 1]), (1108, [3, 5, 6, 7, 1, 4]), (1108, [4, 5, 6, 7, 2, 3])]
theorem tagsOK131_6 : checkFootprintTags B131 6 tags131_6 = true := by decide +kernel
theorem labelsOK131_6 : checkTagLabels models6 tags131_6 = true := by decide +kernel


theorem score131_0 : Erdos23Certificate89H8.block0 B131 = (3947430764153479680000000000000) := by decide +kernel


theorem score131_1 : fastTagged1 B131 tags131_4 + 0 = (-9250815352036796660602855267200) := by decide +kernel


theorem score131_2 : Erdos23Certificate89H8.independentPairScore B131 + (tg3 B131 tags131_6 + 0) = (0) := by decide +kernel


theorem score131_3 : fastTagged4 B131 tags131_4 + 0 = (-338683632842344473724777080960) := by decide +kernel


theorem score131_4 : taggedBlock4 B131 tags131_6 = (0) := by decide +kernel


theorem score131_5 : Erdos23Certificate89H8.block5 B131 = (-275754322994008320000000000000) := by decide +kernel


theorem score131_6 : taggedBlock6 B131 tags131_6 = (0) := by decide +kernel


theorem score131_7 : taggedBlock7 B131 tags131_6 = (0) := by decide +kernel


theorem score131_8 : fastTagged15 B131 tags131_4 + 0 = (0) := by decide +kernel


theorem score131_9 : taggedBlock9 B131 tags131_6 = (50717535699993224832000000000000) := by decide +kernel


theorem score131_10 : fastTagged21 B131 tags131_4 + 0 = (-1363423239876875163127253925120) := by decide +kernel


theorem score131_11 : taggedBlock11 B131 tags131_6 = (-10759132252954382232409512192000) := by decide +kernel


theorem score131_12 : taggedBlock12 B131 tags131_6 = (932073266977988996725780608000) := by decide +kernel


theorem score131_13 : memoGram29 B131 tags131_3 + 0 = (451331844499156941905224147200) := by
  have symm : Symmetric B131 := by
    change ∀ a b : Fin 8, B131 a b = B131 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B131 tags131_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B131 symm tags131_3 tagsOK131_3 labelsOK131_3,
    ← Erdos23Certificate89H8.coreBlock13 B131 symm]
  have same : B131 = Erdos23Enumeration.matrix 8 0x4100713 := packedMatrix_eq 8 0x4100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_131


theorem score131_14 : fusedGram30 B131 tags131_4 + 0 = (-8804963863999776746007122572800) := by decide +kernel


theorem score131_15 : fastTagged31 B131 tags131_4 + 0 = (5692753036456315570474234744320) := by decide +kernel


theorem score131_16 : taggedBlock16 B131 tags131_6 = (-14134503370161594545844143040000) := by decide +kernel


theorem score131_17 : memoGram37 B131 tags131_3 + 0 = (2805662389452969430893298204800) := by
  have symm : Symmetric B131 := by
    change ∀ a b : Fin 8, B131 a b = B131 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B131 tags131_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B131 symm tags131_3 tagsOK131_3 labelsOK131_3,
    ← Erdos23Certificate89H8.coreBlock17 B131 symm]
  have same : B131 = Erdos23Enumeration.matrix 8 0x4100713 := packedMatrix_eq 8 0x4100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_131


theorem score131_18 : taggedBlock18 B131 tags131_6 = (5285467279047352320000000000000) := by decide +kernel


theorem score131_19 : fastTagged43 B131 tags131_4 + 0 = (3234217871955222765115770516480) := by decide +kernel


theorem score131_20 : taggedBlock20 B131 tags131_6 = (-8072886828783934080000000000000) := by decide +kernel


theorem score131_21 : memoGram48 B131 tags131_3 + 0 = (-3530733689333539203688253203200) := by
  have symm : Symmetric B131 := by
    change ∀ a b : Fin 8, B131 a b = B131 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B131 tags131_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B131 symm tags131_3 tagsOK131_3 labelsOK131_3,
    ← Erdos23Certificate89H8.coreBlock21 B131 symm]
  have same : B131 = Erdos23Enumeration.matrix 8 0x4100713 := packedMatrix_eq 8 0x4100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_131


theorem score131_22 : quadFast49 B131 tags131_2 + 0 = (338927531246036801644891392000) := by
  have symm : Symmetric B131 := by
    change ∀ a b : Fin 8, B131 a b = B131 b a
    decide +kernel
  rw [quadFast_eq49 B131 symm tags131_2 tagsOK131_2]
  change taggedBlock22 B131 tags131_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B131 symm tags131_2 tagsOK131_2 labelsOK131_2,
    ← Erdos23Certificate89H8.coreBlock22 B131 symm]
  have same : B131 = Erdos23Enumeration.matrix 8 0x4100713 := packedMatrix_eq 8 0x4100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_131


theorem score131_23 : taggedBlock23 B131 tags131_6 = (0) := by decide +kernel


theorem score131_24 : memoGram51 B131 tags131_2 + 0 = (-429404421502232602128445881600) := by
  have symm : Symmetric B131 := by
    change ∀ a b : Fin 8, B131 a b = B131 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B131 tags131_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B131 symm tags131_2 tagsOK131_2 labelsOK131_2,
    ← Erdos23Certificate89H8.coreBlock24 B131 symm]
  have same : B131 = Erdos23Enumeration.matrix 8 0x4100713 := packedMatrix_eq 8 0x4100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_131


theorem score131_25 : Erdos23Certificate89H8.block25 B131 = (-11060037500334907392000000000000) := by decide +kernel


theorem score131_26 : taggedBlock26 B131 tags131_6 = (0) := by decide +kernel


theorem score131_27 : Erdos23Certificate89H8.compressedBlock27 B131 = (-5513364707331317760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked131 : score (Erdos23Enumeration.matrix 8 0x4100713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B131 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B131 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B131 x y = Erdos23Certificate89H8Core.B131 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B131 symmetric Erdos23Certificate89H8Core.tags131_2  Erdos23Certificate89H8Core.tags131_3  Erdos23Certificate89H8Core.tags131_4  Erdos23Certificate89H8Core.tags131_6
    Erdos23Certificate89H8Core.tagsOK131_2 Erdos23Certificate89H8Core.labelsOK131_2 Erdos23Certificate89H8Core.tagsOK131_3 Erdos23Certificate89H8Core.labelsOK131_3 Erdos23Certificate89H8Core.tagsOK131_4 Erdos23Certificate89H8Core.labelsOK131_4 Erdos23Certificate89H8Core.tagsOK131_6 Erdos23Certificate89H8Core.labelsOK131_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score131_0, Erdos23Certificate89H8Core.score131_1, Erdos23Certificate89H8Core.score131_2, Erdos23Certificate89H8Core.score131_3, Erdos23Certificate89H8Core.score131_4, Erdos23Certificate89H8Core.score131_5, Erdos23Certificate89H8Core.score131_6, Erdos23Certificate89H8Core.score131_7, Erdos23Certificate89H8Core.score131_8, Erdos23Certificate89H8Core.score131_9, Erdos23Certificate89H8Core.score131_10, Erdos23Certificate89H8Core.score131_11, Erdos23Certificate89H8Core.score131_12, Erdos23Certificate89H8Core.score131_13, Erdos23Certificate89H8Core.score131_14, Erdos23Certificate89H8Core.score131_15, Erdos23Certificate89H8Core.score131_16, Erdos23Certificate89H8Core.score131_17, Erdos23Certificate89H8Core.score131_18, Erdos23Certificate89H8Core.score131_19, Erdos23Certificate89H8Core.score131_20, Erdos23Certificate89H8Core.score131_21, Erdos23Certificate89H8Core.score131_22, Erdos23Certificate89H8Core.score131_23, Erdos23Certificate89H8Core.score131_24, Erdos23Certificate89H8Core.score131_25, Erdos23Certificate89H8Core.score131_26, Erdos23Certificate89H8Core.score131_27]
  decide +kernel

end Erdos23Certificate89H8
