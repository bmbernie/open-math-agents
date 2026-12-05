import Erdos23Certificate89H7SmallLookup184
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B184 : Matrix 8 := fromRows 8 #[22, 41, 73, 134, 97, 146, 148, 104]

def tags184_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK184_2 : checkFootprintTags B184 2 tags184_2 = true := by decide +kernel
theorem labelsOK184_2 : checkTagLabels models2 tags184_2 = true := by decide +kernel

def tags184_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [4, 0, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (1, [6, 7, 0]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [5, 1, 4]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (1, [6, 7, 1]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (1, [4, 5, 2]), (3, [6, 2, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (3, [6, 2, 7]), (1, [4, 5, 3]), (1, [4, 6, 3]), (1, [3, 7, 4]), (0, [3, 5, 6]), (3, [7, 3, 5]), (3, [7, 3, 6]), (3, [4, 5, 6]), (3, [5, 4, 7]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK184_3 : checkFootprintTags B184 3 tags184_3 = true := by decide +kernel
theorem labelsOK184_3 : checkTagLabels models3 tags184_3 = true := by decide +kernel

def tags184_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 5, 1, 4]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (12, [0, 6, 7, 1]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 4, 5, 2]), (30, [0, 6, 2, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (13, [2, 6, 7, 0]), (3, [4, 0, 5, 3]), (3, [4, 0, 6, 3]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (3, [7, 3, 5, 0]), (3, [7, 3, 6, 0]), (11, [4, 0, 5, 6]), (13, [4, 5, 7, 0]), (13, [4, 6, 7, 0]), (3, [7, 5, 6, 0]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (11, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (3, [6, 2, 4, 1]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (3, [5, 1, 7, 2]), (3, [6, 2, 7, 1]), (13, [1, 5, 4, 3]), (12, [1, 4, 6, 3]), (3, [3, 1, 7, 4]), (3, [1, 3, 5, 6]), (30, [1, 7, 3, 5]), (13, [3, 7, 6, 1]), (13, [4, 5, 1, 6]), (11, [5, 1, 4, 7]), (3, [6, 4, 7, 1]), (13, [5, 7, 6, 1]), (12, [2, 4, 5, 3]), (13, [2, 6, 4, 3]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (13, [3, 7, 5, 2]), (30, [2, 7, 3, 6]), (13, [4, 6, 2, 5]), (3, [5, 4, 7, 2]), (11, [6, 2, 4, 7]), (13, [6, 7, 5, 2]), (3, [4, 5, 6, 3]), (13, [5, 7, 3, 4]), (13, [6, 7, 3, 4]), (11, [7, 3, 5, 6]), (30, [4, 7, 5, 6])]
theorem tagsOK184_4 : checkFootprintTags B184 4 tags184_4 = true := by decide +kernel
theorem labelsOK184_4 : checkTagLabels models4 tags184_4 = true := by decide +kernel

def tags184_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (3448, [0, 3, 6, 2, 4, 1]), (1182, [0, 3, 1, 2, 7, 4]), (1182, [1, 2, 0, 3, 6, 5]), (3448, [1, 2, 7, 3, 5, 0]), (3448, [2, 1, 7, 3, 6, 0]), (3448, [0, 5, 6, 4, 2, 1]), (1182, [0, 5, 1, 4, 7, 2]), (1182, [0, 6, 2, 4, 7, 1]), (3440, [0, 5, 6, 7, 2, 1]), (1182, [1, 4, 0, 5, 6, 3]), (3448, [1, 4, 7, 5, 3, 0]), (3440, [0, 3, 6, 7, 4, 1]), (1182, [1, 7, 3, 5, 6, 0]), (3448, [4, 1, 7, 5, 6, 0]), (1182, [2, 4, 0, 6, 5, 3]), (3440, [0, 3, 5, 7, 4, 2]), (3448, [2, 4, 7, 6, 3, 0]), (1182, [2, 7, 3, 6, 5, 0]), (3448, [4, 2, 7, 6, 5, 0]), (1182, [4, 7, 5, 6, 3, 0]), (3440, [1, 2, 4, 6, 5, 3]), (1182, [3, 5, 1, 7, 4, 2]), (1182, [3, 6, 2, 7, 4, 1]), (3448, [3, 5, 6, 7, 2, 1]), (1182, [5, 6, 4, 7, 2, 1]), (3448, [5, 3, 6, 7, 4, 1]), (3448, [6, 3, 5, 7, 4, 2])]
theorem tagsOK184_6 : checkFootprintTags B184 6 tags184_6 = true := by decide +kernel
theorem labelsOK184_6 : checkTagLabels models6 tags184_6 = true := by decide +kernel


theorem score184_0 : Erdos23Certificate89H8.block0 B184 = (-47540796594370168320000000000000) := by decide +kernel


theorem score184_1 : fastTagged1 B184 tags184_4 + 0 = (47356906622223485664716134118400) := by decide +kernel


theorem score184_2 : Erdos23Certificate89H8.independentPairScore B184 + (tg3 B184 tags184_6 + 0) = (0) := by decide +kernel


theorem score184_3 : fastTagged4 B184 tags184_4 + 0 = (-1368545588627257192356220262400) := by decide +kernel


theorem score184_4 : taggedBlock4 B184 tags184_6 = (0) := by decide +kernel


theorem score184_5 : Erdos23Certificate89H8.block5 B184 = (798736659706782720000000000000) := by decide +kernel


theorem score184_6 : taggedBlock6 B184 tags184_6 = (333643369974142798389093120000000) := by decide +kernel


theorem score184_7 : taggedBlock7 B184 tags184_6 = (-137606586149910571211932710912000) := by decide +kernel


theorem score184_8 : fastTagged15 B184 tags184_4 + 0 = (-35855755716769383852616429670400) := by decide +kernel


theorem score184_9 : taggedBlock9 B184 tags184_6 = (0) := by decide +kernel


theorem score184_10 : fastTagged21 B184 tags184_4 + 0 = (-7514402261709599855014104944640) := by decide +kernel


theorem score184_11 : taggedBlock11 B184 tags184_6 = (0) := by decide +kernel


theorem score184_12 : taggedBlock12 B184 tags184_6 = (0) := by decide +kernel


theorem score184_13 : memoGram29 B184 tags184_3 + 0 = (-485923198361622455807989862400) := by
  have symm : Symmetric B184 := by
    change ∀ a b : Fin 8, B184 a b = B184 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B184 tags184_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B184 symm tags184_3 tagsOK184_3 labelsOK184_3,
    ← Erdos23Certificate89H8.coreBlock13 B184 symm]
  have same : B184 = Erdos23Enumeration.matrix 8 0xd0a4873 := packedMatrix_eq 8 0xd0a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_184


theorem score184_14 : fusedGram30 B184 tags184_4 + 0 = (0) := by decide +kernel


theorem score184_15 : fastTagged31 B184 tags184_4 + 0 = (-61596496029823132712621693091840) := by decide +kernel


theorem score184_16 : taggedBlock16 B184 tags184_6 = (-2337748653938987520000000000000) := by decide +kernel


theorem score184_17 : memoGram37 B184 tags184_3 + 0 = (-8161682176027109714001583104000) := by
  have symm : Symmetric B184 := by
    change ∀ a b : Fin 8, B184 a b = B184 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B184 tags184_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B184 symm tags184_3 tagsOK184_3 labelsOK184_3,
    ← Erdos23Certificate89H8.coreBlock17 B184 symm]
  have same : B184 = Erdos23Enumeration.matrix 8 0xd0a4873 := packedMatrix_eq 8 0xd0a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_184


theorem score184_18 : taggedBlock18 B184 tags184_6 = (0) := by decide +kernel


theorem score184_19 : fastTagged43 B184 tags184_4 + 0 = (-20867819713825338890448426915840) := by decide +kernel


theorem score184_20 : taggedBlock20 B184 tags184_6 = (0) := by decide +kernel


theorem score184_21 : memoGram48 B184 tags184_3 + 0 = (-7703773320080328890766182323200) := by
  have symm : Symmetric B184 := by
    change ∀ a b : Fin 8, B184 a b = B184 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B184 tags184_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B184 symm tags184_3 tagsOK184_3 labelsOK184_3,
    ← Erdos23Certificate89H8.coreBlock21 B184 symm]
  have same : B184 = Erdos23Enumeration.matrix 8 0xd0a4873 := packedMatrix_eq 8 0xd0a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_184


theorem score184_22 : quadFast49 B184 tags184_2 + 0 = (-31528473121660886647764542208000) := by
  have symm : Symmetric B184 := by
    change ∀ a b : Fin 8, B184 a b = B184 b a
    decide +kernel
  rw [quadFast_eq49 B184 symm tags184_2 tagsOK184_2]
  change taggedBlock22 B184 tags184_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B184 symm tags184_2 tagsOK184_2 labelsOK184_2,
    ← Erdos23Certificate89H8.coreBlock22 B184 symm]
  have same : B184 = Erdos23Enumeration.matrix 8 0xd0a4873 := packedMatrix_eq 8 0xd0a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_184


theorem score184_23 : taggedBlock23 B184 tags184_6 = (0) := by decide +kernel


theorem score184_24 : memoGram51 B184 tags184_2 + 0 = (4373525747943695156489538508800) := by
  have symm : Symmetric B184 := by
    change ∀ a b : Fin 8, B184 a b = B184 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B184 tags184_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B184 symm tags184_2 tagsOK184_2 labelsOK184_2,
    ← Erdos23Certificate89H8.coreBlock24 B184 symm]
  have same : B184 = Erdos23Enumeration.matrix 8 0xd0a4873 := packedMatrix_eq 8 0xd0a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_184


theorem score184_25 : Erdos23Certificate89H8.block25 B184 = (-23750887710347449344000000000000) := by decide +kernel


theorem score184_26 : taggedBlock26 B184 tags184_6 = (0) := by decide +kernel


theorem score184_27 : Erdos23Certificate89H8.compressedBlock27 B184 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked184 : score (Erdos23Enumeration.matrix 8 0xd0a4873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B184 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B184 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B184 x y = Erdos23Certificate89H8Core.B184 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B184 symmetric Erdos23Certificate89H8Core.tags184_2  Erdos23Certificate89H8Core.tags184_3  Erdos23Certificate89H8Core.tags184_4  Erdos23Certificate89H8Core.tags184_6
    Erdos23Certificate89H8Core.tagsOK184_2 Erdos23Certificate89H8Core.labelsOK184_2 Erdos23Certificate89H8Core.tagsOK184_3 Erdos23Certificate89H8Core.labelsOK184_3 Erdos23Certificate89H8Core.tagsOK184_4 Erdos23Certificate89H8Core.labelsOK184_4 Erdos23Certificate89H8Core.tagsOK184_6 Erdos23Certificate89H8Core.labelsOK184_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score184_0, Erdos23Certificate89H8Core.score184_1, Erdos23Certificate89H8Core.score184_2, Erdos23Certificate89H8Core.score184_3, Erdos23Certificate89H8Core.score184_4, Erdos23Certificate89H8Core.score184_5, Erdos23Certificate89H8Core.score184_6, Erdos23Certificate89H8Core.score184_7, Erdos23Certificate89H8Core.score184_8, Erdos23Certificate89H8Core.score184_9, Erdos23Certificate89H8Core.score184_10, Erdos23Certificate89H8Core.score184_11, Erdos23Certificate89H8Core.score184_12, Erdos23Certificate89H8Core.score184_13, Erdos23Certificate89H8Core.score184_14, Erdos23Certificate89H8Core.score184_15, Erdos23Certificate89H8Core.score184_16, Erdos23Certificate89H8Core.score184_17, Erdos23Certificate89H8Core.score184_18, Erdos23Certificate89H8Core.score184_19, Erdos23Certificate89H8Core.score184_20, Erdos23Certificate89H8Core.score184_21, Erdos23Certificate89H8Core.score184_22, Erdos23Certificate89H8Core.score184_23, Erdos23Certificate89H8Core.score184_24, Erdos23Certificate89H8Core.score184_25, Erdos23Certificate89H8Core.score184_26, Erdos23Certificate89H8Core.score184_27]
  decide +kernel

end Erdos23Certificate89H8
