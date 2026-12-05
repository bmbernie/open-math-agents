import Erdos23Certificate89H7SmallLookup245
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B245 : Matrix 8 := fromRows 8 #[22, 41, 9, 6, 65, 130, 16, 32]

def tags245_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK245_2 : checkFootprintTags B245 2 tags245_2 = true := by decide +kernel
theorem labelsOK245_2 : checkTagLabels models2 tags245_2 = true := by decide +kernel

def tags245_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [5, 7, 4]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK245_3 : checkFootprintTags B245 3 tags245_3 = true := by decide +kernel
theorem labelsOK245_3 : checkTagLabels models3 tags245_3 = true := by decide +kernel

def tags245_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 5, 4]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [0, 2, 4, 5]), (13, [0, 4, 6, 2]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (1, [0, 4, 3, 5]), (3, [4, 0, 6, 3]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (3, [4, 0, 6, 5]), (12, [0, 5, 7, 4]), (3, [4, 0, 6, 7]), (1, [5, 7, 0, 6]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (1, [1, 5, 2, 4]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (1, [1, 5, 2, 6]), (3, [5, 1, 7, 2]), (0, [1, 2, 6, 7]), (3, [1, 3, 5, 4]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (12, [1, 4, 6, 5]), (3, [5, 1, 7, 4]), (1, [4, 6, 1, 7]), (3, [5, 1, 7, 6]), (1, [2, 3, 4, 5]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (12, [2, 5, 7, 3]), (1, [2, 3, 6, 7]), (1, [4, 6, 2, 5]), (1, [5, 7, 2, 4]), (1, [4, 6, 2, 7]), (1, [5, 7, 2, 6]), (1, [4, 6, 3, 5]), (1, [5, 7, 3, 4]), (1, [4, 6, 3, 7]), (1, [5, 7, 3, 6]), (12, [4, 5, 7, 6])]
theorem tagsOK245_4 : checkFootprintTags B245 4 tags245_4 = true := by decide +kernel
theorem labelsOK245_4 : checkTagLabels models4 tags245_4 = true := by decide +kernel

def tags245_6 : List (RootTag 8) := [(1197, [0, 1, 3, 2, 5, 4]), (3298, [0, 3, 4, 6, 1, 2]), (94, [0, 3, 1, 2, 4, 7]), (94, [1, 2, 0, 3, 5, 6]), (3298, [1, 2, 5, 7, 0, 3]), (30, [0, 3, 1, 2, 6, 7]), (1187, [0, 1, 4, 6, 5, 2]), (1110, [0, 5, 1, 7, 2, 4]), (77, [0, 4, 6, 1, 2, 7]), (86, [0, 5, 1, 7, 2, 6]), (1110, [1, 4, 0, 6, 3, 5]), (1187, [1, 0, 5, 7, 4, 3]), (86, [1, 4, 0, 6, 3, 7]), (77, [1, 5, 7, 0, 3, 6]), (1196, [4, 5, 1, 0, 7, 6]), (86, [2, 4, 0, 6, 3, 5]), (1185, [0, 2, 5, 7, 3, 4]), (86, [2, 4, 0, 6, 3, 7]), (76, [2, 5, 7, 0, 3, 6]), (1185, [0, 4, 5, 7, 6, 2]), (76, [4, 5, 7, 0, 6, 3]), (1185, [1, 3, 4, 6, 2, 5]), (86, [3, 5, 1, 7, 2, 4]), (76, [3, 4, 6, 1, 2, 7]), (86, [3, 5, 1, 7, 2, 6]), (76, [5, 4, 6, 1, 7, 2]), (1185, [1, 5, 4, 6, 7, 3]), (1184, [2, 4, 5, 7, 6, 3])]
theorem tagsOK245_6 : checkFootprintTags B245 6 tags245_6 = true := by decide +kernel
theorem labelsOK245_6 : checkTagLabels models6 tags245_6 = true := by decide +kernel


theorem score245_0 : Erdos23Certificate89H8.block0 B245 = (3947430764153479680000000000000) := by decide +kernel


theorem score245_1 : fastTagged1 B245 tags245_4 + 0 = (11485497123482084317314874500480) := by decide +kernel


theorem score245_2 : Erdos23Certificate89H8.independentPairScore B245 + (tg3 B245 tags245_6 + 0) = (19331354161273368288208470336000) := by decide +kernel


theorem score245_3 : fastTagged4 B245 tags245_4 + 0 = (-601096972794692750129290373760) := by decide +kernel


theorem score245_4 : taggedBlock4 B245 tags245_6 = (0) := by decide +kernel


theorem score245_5 : Erdos23Certificate89H8.block5 B245 = (-275754322994008320000000000000) := by decide +kernel


theorem score245_6 : taggedBlock6 B245 tags245_6 = (0) := by decide +kernel


theorem score245_7 : taggedBlock7 B245 tags245_6 = (0) := by decide +kernel


theorem score245_8 : fastTagged15 B245 tags245_4 + 0 = (-5493925679019451460052046260480) := by decide +kernel


theorem score245_9 : taggedBlock9 B245 tags245_6 = (-9477161903383796160000000000000) := by decide +kernel


theorem score245_10 : fastTagged21 B245 tags245_4 + 0 = (-19711986026820423685321625452800) := by decide +kernel


theorem score245_11 : taggedBlock11 B245 tags245_6 = (24702439097830432748873285376000) := by decide +kernel


theorem score245_12 : taggedBlock12 B245 tags245_6 = (7094590909896840981152594688000) := by decide +kernel


theorem score245_13 : memoGram29 B245 tags245_3 + 0 = (-453388024691258552575020633600) := by
  have symm : Symmetric B245 := by
    change ∀ a b : Fin 8, B245 a b = B245 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B245 tags245_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B245 symm tags245_3 tagsOK245_3 labelsOK245_3,
    ← Erdos23Certificate89H8.coreBlock13 B245 symm]
  have same : B245 = Erdos23Enumeration.matrix 8 0x4080873 := packedMatrix_eq 8 0x4080873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_245


theorem score245_14 : fusedGram30 B245 tags245_4 + 0 = (1952401024172147995393066183680) := by decide +kernel


theorem score245_15 : fastTagged31 B245 tags245_4 + 0 = (101445803063763739889994766080) := by decide +kernel


theorem score245_16 : taggedBlock16 B245 tags245_6 = (-11169320249722232645689473216000) := by decide +kernel


theorem score245_17 : memoGram37 B245 tags245_3 + 0 = (-14426425243837538048040060614400) := by
  have symm : Symmetric B245 := by
    change ∀ a b : Fin 8, B245 a b = B245 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B245 tags245_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B245 symm tags245_3 tagsOK245_3 labelsOK245_3,
    ← Erdos23Certificate89H8.coreBlock17 B245 symm]
  have same : B245 = Erdos23Enumeration.matrix 8 0x4080873 := packedMatrix_eq 8 0x4080873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_245


theorem score245_18 : taggedBlock18 B245 tags245_6 = (-10906558912900949760000000000000) := by decide +kernel


theorem score245_19 : fastTagged43 B245 tags245_4 + 0 = (8850496863087508729153849044480) := by decide +kernel


theorem score245_20 : taggedBlock20 B245 tags245_6 = (-18117845548575252480000000000000) := by decide +kernel


theorem score245_21 : memoGram48 B245 tags245_3 + 0 = (3123067081739903008079571417600) := by
  have symm : Symmetric B245 := by
    change ∀ a b : Fin 8, B245 a b = B245 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B245 tags245_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B245 symm tags245_3 tagsOK245_3 labelsOK245_3,
    ← Erdos23Certificate89H8.coreBlock21 B245 symm]
  have same : B245 = Erdos23Enumeration.matrix 8 0x4080873 := packedMatrix_eq 8 0x4080873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_245


theorem score245_22 : quadFast49 B245 tags245_2 + 0 = (1685888142475723714924393536000) := by
  have symm : Symmetric B245 := by
    change ∀ a b : Fin 8, B245 a b = B245 b a
    decide +kernel
  rw [quadFast_eq49 B245 symm tags245_2 tagsOK245_2]
  change taggedBlock22 B245 tags245_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B245 symm tags245_2 tagsOK245_2 labelsOK245_2,
    ← Erdos23Certificate89H8.coreBlock22 B245 symm]
  have same : B245 = Erdos23Enumeration.matrix 8 0x4080873 := packedMatrix_eq 8 0x4080873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_245


theorem score245_23 : taggedBlock23 B245 tags245_6 = (0) := by decide +kernel


theorem score245_24 : memoGram51 B245 tags245_2 + 0 = (-484437460578122612505244608000) := by
  have symm : Symmetric B245 := by
    change ∀ a b : Fin 8, B245 a b = B245 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B245 tags245_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B245 symm tags245_2 tagsOK245_2 labelsOK245_2,
    ← Erdos23Certificate89H8.coreBlock24 B245 symm]
  have same : B245 = Erdos23Enumeration.matrix 8 0x4080873 := packedMatrix_eq 8 0x4080873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_245


theorem score245_25 : Erdos23Certificate89H8.block25 B245 = (6859313457801944832000000000000) := by decide +kernel


theorem score245_26 : taggedBlock26 B245 tags245_6 = (0) := by decide +kernel


theorem score245_27 : Erdos23Certificate89H8.compressedBlock27 B245 = (1849612240970524800000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked245 : score (Erdos23Enumeration.matrix 8 0x4080873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B245 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B245 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B245 x y = Erdos23Certificate89H8Core.B245 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B245 symmetric Erdos23Certificate89H8Core.tags245_2  Erdos23Certificate89H8Core.tags245_3  Erdos23Certificate89H8Core.tags245_4  Erdos23Certificate89H8Core.tags245_6
    Erdos23Certificate89H8Core.tagsOK245_2 Erdos23Certificate89H8Core.labelsOK245_2 Erdos23Certificate89H8Core.tagsOK245_3 Erdos23Certificate89H8Core.labelsOK245_3 Erdos23Certificate89H8Core.tagsOK245_4 Erdos23Certificate89H8Core.labelsOK245_4 Erdos23Certificate89H8Core.tagsOK245_6 Erdos23Certificate89H8Core.labelsOK245_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score245_0, Erdos23Certificate89H8Core.score245_1, Erdos23Certificate89H8Core.score245_2, Erdos23Certificate89H8Core.score245_3, Erdos23Certificate89H8Core.score245_4, Erdos23Certificate89H8Core.score245_5, Erdos23Certificate89H8Core.score245_6, Erdos23Certificate89H8Core.score245_7, Erdos23Certificate89H8Core.score245_8, Erdos23Certificate89H8Core.score245_9, Erdos23Certificate89H8Core.score245_10, Erdos23Certificate89H8Core.score245_11, Erdos23Certificate89H8Core.score245_12, Erdos23Certificate89H8Core.score245_13, Erdos23Certificate89H8Core.score245_14, Erdos23Certificate89H8Core.score245_15, Erdos23Certificate89H8Core.score245_16, Erdos23Certificate89H8Core.score245_17, Erdos23Certificate89H8Core.score245_18, Erdos23Certificate89H8Core.score245_19, Erdos23Certificate89H8Core.score245_20, Erdos23Certificate89H8Core.score245_21, Erdos23Certificate89H8Core.score245_22, Erdos23Certificate89H8Core.score245_23, Erdos23Certificate89H8Core.score245_24, Erdos23Certificate89H8Core.score245_25, Erdos23Certificate89H8Core.score245_26, Erdos23Certificate89H8Core.score245_27]
  decide +kernel

end Erdos23Certificate89H8
