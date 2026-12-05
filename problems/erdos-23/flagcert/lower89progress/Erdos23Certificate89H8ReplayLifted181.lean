import Erdos23Certificate89H7SmallLookup181
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B181 : Matrix 8 := fromRows 8 #[70, 41, 49, 82, 12, 134, 137, 96]

def tags181_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK181_2 : checkFootprintTags B181 2 tags181_2 = true := by decide +kernel
theorem labelsOK181_2 : checkTagLabels models2 tags181_2 = true := by decide +kernel

def tags181_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (1, [5, 7, 0]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (3, [6, 3, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (1, [6, 7, 4]), (3, [7, 5, 6])]
theorem tagsOK181_3 : checkFootprintTags B181 3 tags181_3 = true := by decide +kernel
theorem labelsOK181_3 : checkTagLabels models3 tags181_3 = true := by decide +kernel

def tags181_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (13, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (13, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (1, [3, 4, 0, 7]), (3, [6, 0, 3, 5]), (1, [5, 7, 0, 3]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (1, [5, 7, 0, 4]), (3, [6, 0, 7, 4]), (13, [6, 7, 5, 0]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (13, [3, 6, 7, 1]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (1, [6, 7, 1, 4]), (13, [5, 7, 6, 1]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (3, [4, 2, 3, 7]), (12, [2, 3, 6, 5]), (3, [5, 2, 7, 3]), (3, [6, 3, 7, 2]), (3, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (12, [2, 6, 7, 4]), (13, [5, 7, 6, 2]), (3, [3, 4, 6, 5]), (12, [3, 5, 7, 4]), (13, [3, 6, 7, 4]), (13, [6, 7, 5, 3]), (3, [7, 5, 6, 4])]
theorem tagsOK181_4 : checkFootprintTags B181 4 tags181_4 = true := by decide +kernel
theorem labelsOK181_4 : checkTagLabels models4 tags181_4 = true := by decide +kernel

def tags181_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (3448, [0, 3, 5, 1, 2, 6]), (1197, [1, 5, 2, 0, 7, 3]), (1197, [0, 6, 3, 1, 7, 2]), (1197, [0, 2, 5, 1, 4, 6]), (1197, [2, 5, 1, 0, 7, 4]), (1187, [0, 2, 6, 7, 4, 1]), (3308, [0, 5, 7, 6, 1, 2]), (1197, [1, 3, 6, 0, 4, 5]), (1187, [1, 3, 5, 7, 4, 0]), (1197, [3, 6, 0, 1, 7, 4]), (3308, [1, 6, 7, 5, 0, 3]), (236, [0, 5, 7, 6, 1, 4]), (1260, [2, 3, 6, 0, 4, 5]), (1187, [2, 4, 5, 7, 3, 0]), (1260, [6, 2, 4, 3, 0, 7]), (1260, [6, 2, 5, 7, 0, 3]), (1260, [2, 6, 7, 5, 0, 4]), (1187, [6, 3, 7, 5, 4, 0]), (1260, [3, 2, 5, 1, 4, 6]), (1260, [5, 3, 4, 2, 1, 7]), (1187, [3, 4, 6, 7, 2, 1]), (1260, [5, 3, 6, 7, 1, 2]), (1187, [5, 2, 7, 6, 4, 1]), (1260, [3, 5, 7, 6, 1, 4]), (3440, [2, 3, 7, 6, 5, 4])]
theorem tagsOK181_6 : checkFootprintTags B181 6 tags181_6 = true := by decide +kernel
theorem labelsOK181_6 : checkTagLabels models6 tags181_6 = true := by decide +kernel


theorem score181_0 : Erdos23Certificate89H8.block0 B181 = (-34668739754739256320000000000000) := by decide +kernel


theorem score181_1 : fastTagged1 B181 tags181_4 + 0 = (15606377179225438747567836453120) := by decide +kernel


theorem score181_2 : Erdos23Certificate89H8.independentPairScore B181 + (tg3 B181 tags181_6 + 0) = (0) := by decide +kernel


theorem score181_3 : fastTagged4 B181 tags181_4 + 0 = (0) := by decide +kernel


theorem score181_4 : taggedBlock4 B181 tags181_6 = (0) := by decide +kernel


theorem score181_5 : Erdos23Certificate89H8.block5 B181 = (0) := by decide +kernel


theorem score181_6 : taggedBlock6 B181 tags181_6 = (64717567417410526080000000000000) := by decide +kernel


theorem score181_7 : taggedBlock7 B181 tags181_6 = (8815791283030120488746834880000) := by decide +kernel


theorem score181_8 : fastTagged15 B181 tags181_4 + 0 = (-7138213711105670489914104453120) := by decide +kernel


theorem score181_9 : taggedBlock9 B181 tags181_6 = (10621331037814299264000000000000) := by decide +kernel


theorem score181_10 : fastTagged21 B181 tags181_4 + 0 = (-24812032852781521882101652377600) := by decide +kernel


theorem score181_11 : taggedBlock11 B181 tags181_6 = (0) := by decide +kernel


theorem score181_12 : taggedBlock12 B181 tags181_6 = (0) := by decide +kernel


theorem score181_13 : memoGram29 B181 tags181_3 + 0 = (2834787826623484007839788825600) := by
  have symm : Symmetric B181 := by
    change ∀ a b : Fin 8, B181 a b = B181 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B181 tags181_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B181 symm tags181_3 tagsOK181_3 labelsOK181_3,
    ← Erdos23Certificate89H8.coreBlock13 B181 symm]
  have same : B181 = Erdos23Enumeration.matrix 8 0xc049b13 := packedMatrix_eq 8 0xc049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_181


theorem score181_14 : fusedGram30 B181 tags181_4 + 0 = (2452610441741694128228035215360) := by decide +kernel


theorem score181_15 : fastTagged31 B181 tags181_4 + 0 = (-3632934403128634198890385305600) := by decide +kernel


theorem score181_16 : taggedBlock16 B181 tags181_6 = (0) := by decide +kernel


theorem score181_17 : memoGram37 B181 tags181_3 + 0 = (-3293332671420173191442548608000) := by
  have symm : Symmetric B181 := by
    change ∀ a b : Fin 8, B181 a b = B181 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B181 tags181_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B181 symm tags181_3 tagsOK181_3 labelsOK181_3,
    ← Erdos23Certificate89H8.coreBlock17 B181 symm]
  have same : B181 = Erdos23Enumeration.matrix 8 0xc049b13 := packedMatrix_eq 8 0xc049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_181


theorem score181_18 : taggedBlock18 B181 tags181_6 = (10551799626358636800000000000000) := by decide +kernel


theorem score181_19 : fastTagged43 B181 tags181_4 + 0 = (6672528619202160836671190699520) := by decide +kernel


theorem score181_20 : taggedBlock20 B181 tags181_6 = (0) := by decide +kernel


theorem score181_21 : memoGram48 B181 tags181_3 + 0 = (-3123459243627659543262401222400) := by
  have symm : Symmetric B181 := by
    change ∀ a b : Fin 8, B181 a b = B181 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B181 tags181_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B181 symm tags181_3 tagsOK181_3 labelsOK181_3,
    ← Erdos23Certificate89H8.coreBlock21 B181 symm]
  have same : B181 = Erdos23Enumeration.matrix 8 0xc049b13 := packedMatrix_eq 8 0xc049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_181


theorem score181_22 : quadFast49 B181 tags181_2 + 0 = (2405701783081414918059664320000) := by
  have symm : Symmetric B181 := by
    change ∀ a b : Fin 8, B181 a b = B181 b a
    decide +kernel
  rw [quadFast_eq49 B181 symm tags181_2 tagsOK181_2]
  change taggedBlock22 B181 tags181_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B181 symm tags181_2 tagsOK181_2 labelsOK181_2,
    ← Erdos23Certificate89H8.coreBlock22 B181 symm]
  have same : B181 = Erdos23Enumeration.matrix 8 0xc049b13 := packedMatrix_eq 8 0xc049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_181


theorem score181_23 : taggedBlock23 B181 tags181_6 = (0) := by decide +kernel


theorem score181_24 : memoGram51 B181 tags181_2 + 0 = (2089999067274408123421511616000) := by
  have symm : Symmetric B181 := by
    change ∀ a b : Fin 8, B181 a b = B181 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B181 tags181_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B181 symm tags181_2 tagsOK181_2 labelsOK181_2,
    ← Erdos23Certificate89H8.coreBlock24 B181 symm]
  have same : B181 = Erdos23Enumeration.matrix 8 0xc049b13 := packedMatrix_eq 8 0xc049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_181


theorem score181_25 : Erdos23Certificate89H8.block25 B181 = (-15950785181410759680000000000000) := by decide +kernel


theorem score181_26 : taggedBlock26 B181 tags181_6 = (0) := by decide +kernel


theorem score181_27 : Erdos23Certificate89H8.compressedBlock27 B181 = (-34270075778201303040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked181 : score (Erdos23Enumeration.matrix 8 0xc049b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B181 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B181 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B181 x y = Erdos23Certificate89H8Core.B181 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B181 symmetric Erdos23Certificate89H8Core.tags181_2  Erdos23Certificate89H8Core.tags181_3  Erdos23Certificate89H8Core.tags181_4  Erdos23Certificate89H8Core.tags181_6
    Erdos23Certificate89H8Core.tagsOK181_2 Erdos23Certificate89H8Core.labelsOK181_2 Erdos23Certificate89H8Core.tagsOK181_3 Erdos23Certificate89H8Core.labelsOK181_3 Erdos23Certificate89H8Core.tagsOK181_4 Erdos23Certificate89H8Core.labelsOK181_4 Erdos23Certificate89H8Core.tagsOK181_6 Erdos23Certificate89H8Core.labelsOK181_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score181_0, Erdos23Certificate89H8Core.score181_1, Erdos23Certificate89H8Core.score181_2, Erdos23Certificate89H8Core.score181_3, Erdos23Certificate89H8Core.score181_4, Erdos23Certificate89H8Core.score181_5, Erdos23Certificate89H8Core.score181_6, Erdos23Certificate89H8Core.score181_7, Erdos23Certificate89H8Core.score181_8, Erdos23Certificate89H8Core.score181_9, Erdos23Certificate89H8Core.score181_10, Erdos23Certificate89H8Core.score181_11, Erdos23Certificate89H8Core.score181_12, Erdos23Certificate89H8Core.score181_13, Erdos23Certificate89H8Core.score181_14, Erdos23Certificate89H8Core.score181_15, Erdos23Certificate89H8Core.score181_16, Erdos23Certificate89H8Core.score181_17, Erdos23Certificate89H8Core.score181_18, Erdos23Certificate89H8Core.score181_19, Erdos23Certificate89H8Core.score181_20, Erdos23Certificate89H8Core.score181_21, Erdos23Certificate89H8Core.score181_22, Erdos23Certificate89H8Core.score181_23, Erdos23Certificate89H8Core.score181_24, Erdos23Certificate89H8Core.score181_25, Erdos23Certificate89H8Core.score181_26, Erdos23Certificate89H8Core.score181_27]
  decide +kernel

end Erdos23Certificate89H8
