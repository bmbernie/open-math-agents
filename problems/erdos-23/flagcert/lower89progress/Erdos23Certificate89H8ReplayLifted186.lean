import Erdos23Certificate89H7SmallLookup186
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B186 : Matrix 8 := fromRows 8 #[134, 41, 113, 82, 12, 6, 12, 1]

def tags186_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK186_2 : checkFootprintTags B186 2 tags186_2 = true := by decide +kernel
theorem labelsOK186_2 : checkTagLabels models2 tags186_2 = true := by decide +kernel

def tags186_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK186_3 : checkFootprintTags B186 3 tags186_3 = true := by decide +kernel
theorem labelsOK186_3 : checkTagLabels models3 tags186_3 = true := by decide +kernel

def tags186_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 2, 6, 1]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (3, [0, 1, 7, 4]), (3, [1, 0, 5, 6]), (13, [0, 1, 5, 7]), (3, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [2, 6, 3, 0]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (13, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (12, [0, 3, 4, 7]), (1, [3, 6, 0, 5]), (1, [0, 7, 3, 5]), (12, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (1, [0, 7, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (13, [2, 5, 1, 6]), (3, [5, 1, 2, 7]), (1, [2, 6, 1, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (30, [2, 3, 4, 6]), (3, [4, 2, 3, 7]), (13, [2, 6, 3, 5]), (1, [2, 5, 3, 7]), (3, [6, 2, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (1, [3, 4, 5, 7]), (3, [3, 4, 6, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK186_4 : checkFootprintTags B186 4 tags186_4 = true := by decide +kernel
theorem labelsOK186_4 : checkTagLabels models4 tags186_4 = true := by decide +kernel

def tags186_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [2, 3, 1, 0, 4, 6]), (1260, [0, 3, 4, 2, 1, 7]), (3308, [1, 2, 6, 3, 0, 5]), (1197, [0, 1, 5, 2, 3, 7]), (1260, [0, 3, 6, 2, 1, 7]), (1118, [2, 1, 0, 5, 4, 6]), (1197, [0, 2, 5, 1, 4, 7]), (1109, [0, 2, 4, 6, 1, 7]), (1197, [0, 2, 5, 1, 6, 7]), (1109, [1, 3, 4, 6, 0, 5]), (1187, [1, 0, 3, 4, 7, 5]), (1110, [3, 0, 1, 7, 4, 6]), (1187, [1, 0, 3, 6, 7, 5]), (13, [0, 1, 5, 7, 4, 6]), (1118, [2, 3, 4, 6, 0, 5]), (1187, [2, 0, 4, 3, 7, 5]), (3298, [2, 3, 0, 7, 4, 6]), (1187, [2, 0, 6, 3, 7, 5]), (1101, [2, 0, 7, 4, 5, 6]), (76, [3, 0, 7, 4, 6, 5]), (3308, [2, 3, 1, 5, 4, 6]), (236, [1, 2, 4, 3, 5, 7]), (94, [3, 2, 4, 6, 1, 7]), (236, [1, 2, 6, 3, 5, 7]), (77, [2, 5, 1, 4, 6, 7]), (77, [3, 1, 5, 4, 6, 7]), (94, [2, 3, 4, 6, 5, 7])]
theorem tagsOK186_6 : checkFootprintTags B186 6 tags186_6 = true := by decide +kernel
theorem labelsOK186_6 : checkTagLabels models6 tags186_6 = true := by decide +kernel


theorem score186_0 : Erdos23Certificate89H8.block0 B186 = (-21796682915108344320000000000000) := by decide +kernel


theorem score186_1 : fastTagged1 B186 tags186_4 + 0 = (-828709082596366164723561736320) := by decide +kernel


theorem score186_2 : Erdos23Certificate89H8.independentPairScore B186 + (tg3 B186 tags186_6 + 0) = (0) := by decide +kernel


theorem score186_3 : fastTagged4 B186 tags186_4 + 0 = (-1270883824482361783536622570560) := by decide +kernel


theorem score186_4 : taggedBlock4 B186 tags186_6 = (0) := by decide +kernel


theorem score186_5 : Erdos23Certificate89H8.block5 B186 = (580034955263258880000000000000) := by decide +kernel


theorem score186_6 : taggedBlock6 B186 tags186_6 = (-1608200033446591200000000000000) := by decide +kernel


theorem score186_7 : taggedBlock7 B186 tags186_6 = (0) := by decide +kernel


theorem score186_8 : fastTagged15 B186 tags186_4 + 0 = (1046998355582829788617958519040) := by decide +kernel


theorem score186_9 : taggedBlock9 B186 tags186_6 = (-16618453428336439680000000000000) := by decide +kernel


theorem score186_10 : fastTagged21 B186 tags186_4 + 0 = (-2884129729834651640982669173760) := by decide +kernel


theorem score186_11 : taggedBlock11 B186 tags186_6 = (11834856046985757557058302400000) := by decide +kernel


theorem score186_12 : taggedBlock12 B186 tags186_6 = (0) := by decide +kernel


theorem score186_13 : memoGram29 B186 tags186_3 + 0 = (-2455037401669206782283839491200) := by
  have symm : Symmetric B186 := by
    change ∀ a b : Fin 8, B186 a b = B186 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B186 tags186_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B186 symm tags186_3 tagsOK186_3 labelsOK186_3,
    ← Erdos23Certificate89H8.coreBlock13 B186 symm]
  have same : B186 = Erdos23Enumeration.matrix 8 0x261b13 := packedMatrix_eq 8 0x261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_186


theorem score186_14 : fusedGram30 B186 tags186_4 + 0 = (2554612337849198007230871436800) := by decide +kernel


theorem score186_15 : fastTagged31 B186 tags186_4 + 0 = (-2066717433341547301069249461120) := by decide +kernel


theorem score186_16 : taggedBlock16 B186 tags186_6 = (-4116064687091280000000000000000) := by decide +kernel


theorem score186_17 : memoGram37 B186 tags186_3 + 0 = (3906924462981435597891312816000) := by
  have symm : Symmetric B186 := by
    change ∀ a b : Fin 8, B186 a b = B186 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B186 tags186_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B186 symm tags186_3 tagsOK186_3 labelsOK186_3,
    ← Erdos23Certificate89H8.coreBlock17 B186 symm]
  have same : B186 = Erdos23Enumeration.matrix 8 0x261b13 := packedMatrix_eq 8 0x261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_186


theorem score186_18 : taggedBlock18 B186 tags186_6 = (7199430021531095040000000000000) := by decide +kernel


theorem score186_19 : fastTagged43 B186 tags186_4 + 0 = (-1996659185215225911336013559040) := by decide +kernel


theorem score186_20 : taggedBlock20 B186 tags186_6 = (24108487888595362560000000000000) := by decide +kernel


theorem score186_21 : memoGram48 B186 tags186_3 + 0 = (6394820916575414479654932403200) := by
  have symm : Symmetric B186 := by
    change ∀ a b : Fin 8, B186 a b = B186 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B186 tags186_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B186 symm tags186_3 tagsOK186_3 labelsOK186_3,
    ← Erdos23Certificate89H8.coreBlock21 B186 symm]
  have same : B186 = Erdos23Enumeration.matrix 8 0x261b13 := packedMatrix_eq 8 0x261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_186


theorem score186_22 : quadFast49 B186 tags186_2 + 0 = (697884025662720300774230784000) := by
  have symm : Symmetric B186 := by
    change ∀ a b : Fin 8, B186 a b = B186 b a
    decide +kernel
  rw [quadFast_eq49 B186 symm tags186_2 tagsOK186_2]
  change taggedBlock22 B186 tags186_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B186 symm tags186_2 tagsOK186_2 labelsOK186_2,
    ← Erdos23Certificate89H8.coreBlock22 B186 symm]
  have same : B186 = Erdos23Enumeration.matrix 8 0x261b13 := packedMatrix_eq 8 0x261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_186


theorem score186_23 : taggedBlock23 B186 tags186_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score186_24 : memoGram51 B186 tags186_2 + 0 = (1246164760583764406240672678400) := by
  have symm : Symmetric B186 := by
    change ∀ a b : Fin 8, B186 a b = B186 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B186 tags186_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B186 symm tags186_2 tagsOK186_2 labelsOK186_2,
    ← Erdos23Certificate89H8.coreBlock24 B186 symm]
  have same : B186 = Erdos23Enumeration.matrix 8 0x261b13 := packedMatrix_eq 8 0x261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_186


theorem score186_25 : Erdos23Certificate89H8.block25 B186 = (-9155442656946491136000000000000) := by decide +kernel


theorem score186_26 : taggedBlock26 B186 tags186_6 = (0) := by decide +kernel


theorem score186_27 : Erdos23Certificate89H8.compressedBlock27 B186 = (7346610516402843840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked186 : score (Erdos23Enumeration.matrix 8 0x261b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B186 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B186 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B186 x y = Erdos23Certificate89H8Core.B186 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B186 symmetric Erdos23Certificate89H8Core.tags186_2  Erdos23Certificate89H8Core.tags186_3  Erdos23Certificate89H8Core.tags186_4  Erdos23Certificate89H8Core.tags186_6
    Erdos23Certificate89H8Core.tagsOK186_2 Erdos23Certificate89H8Core.labelsOK186_2 Erdos23Certificate89H8Core.tagsOK186_3 Erdos23Certificate89H8Core.labelsOK186_3 Erdos23Certificate89H8Core.tagsOK186_4 Erdos23Certificate89H8Core.labelsOK186_4 Erdos23Certificate89H8Core.tagsOK186_6 Erdos23Certificate89H8Core.labelsOK186_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score186_0, Erdos23Certificate89H8Core.score186_1, Erdos23Certificate89H8Core.score186_2, Erdos23Certificate89H8Core.score186_3, Erdos23Certificate89H8Core.score186_4, Erdos23Certificate89H8Core.score186_5, Erdos23Certificate89H8Core.score186_6, Erdos23Certificate89H8Core.score186_7, Erdos23Certificate89H8Core.score186_8, Erdos23Certificate89H8Core.score186_9, Erdos23Certificate89H8Core.score186_10, Erdos23Certificate89H8Core.score186_11, Erdos23Certificate89H8Core.score186_12, Erdos23Certificate89H8Core.score186_13, Erdos23Certificate89H8Core.score186_14, Erdos23Certificate89H8Core.score186_15, Erdos23Certificate89H8Core.score186_16, Erdos23Certificate89H8Core.score186_17, Erdos23Certificate89H8Core.score186_18, Erdos23Certificate89H8Core.score186_19, Erdos23Certificate89H8Core.score186_20, Erdos23Certificate89H8Core.score186_21, Erdos23Certificate89H8Core.score186_22, Erdos23Certificate89H8Core.score186_23, Erdos23Certificate89H8Core.score186_24, Erdos23Certificate89H8Core.score186_25, Erdos23Certificate89H8Core.score186_26, Erdos23Certificate89H8Core.score186_27]
  decide +kernel

end Erdos23Certificate89H8
