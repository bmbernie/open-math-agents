import Erdos23Certificate89H7SmallLookup250
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B250 : Matrix 8 := fromRows 8 #[22, 9, 9, 38, 65, 136, 16, 32]

def tags250_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK250_2 : checkFootprintTags B250 2 tags250_2 = true := by decide +kernel
theorem labelsOK250_2 : checkTagLabels models2 tags250_2 = true := by decide +kernel

def tags250_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (0, [1, 6, 7]), (1, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [5, 7, 4]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK250_3 : checkFootprintTags B250 3 tags250_3 = true := by decide +kernel
theorem labelsOK250_3 : checkTagLabels models3 tags250_3 = true := by decide +kernel

def tags250_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (13, [1, 3, 5, 0]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 4, 5]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (12, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (13, [2, 3, 5, 0]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [0, 2, 4, 5]), (13, [0, 4, 6, 2]), (3, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 5, 4]), (3, [4, 0, 6, 3]), (1, [0, 4, 3, 7]), (1, [3, 5, 0, 6]), (3, [5, 3, 7, 0]), (0, [0, 3, 6, 7]), (3, [4, 0, 6, 5]), (12, [0, 5, 7, 4]), (3, [4, 0, 6, 7]), (1, [5, 7, 0, 6]), (3, [3, 1, 2, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (0, [1, 2, 4, 5]), (1, [4, 6, 1, 2]), (0, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [3, 1, 5, 4]), (12, [1, 4, 6, 3]), (1, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (1, [1, 3, 6, 7]), (1, [4, 6, 1, 5]), (1, [5, 7, 1, 4]), (1, [4, 6, 1, 7]), (1, [5, 7, 1, 6]), (3, [3, 2, 5, 4]), (12, [2, 4, 6, 3]), (1, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (1, [2, 3, 6, 7]), (1, [4, 6, 2, 5]), (1, [5, 7, 2, 4]), (1, [4, 6, 2, 7]), (1, [5, 7, 2, 6]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (1, [4, 6, 3, 7]), (3, [5, 3, 7, 6]), (12, [4, 5, 7, 6])]
theorem tagsOK250_4 : checkFootprintTags B250 4 tags250_4 = true := by decide +kernel
theorem labelsOK250_4 : checkTagLabels models4 tags250_4 = true := by decide +kernel

def tags250_6 : List (RootTag 8) := [(1182, [0, 3, 1, 2, 5, 4]), (3298, [0, 3, 4, 6, 1, 2]), (94, [0, 3, 1, 2, 4, 7]), (94, [3, 0, 1, 2, 5, 6]), (3298, [3, 0, 5, 7, 1, 2]), (30, [0, 3, 1, 2, 6, 7]), (77, [0, 4, 6, 1, 2, 5]), (1100, [0, 5, 7, 1, 2, 4]), (77, [0, 4, 6, 1, 2, 7]), (76, [0, 5, 7, 1, 2, 6]), (1196, [3, 4, 0, 1, 6, 5]), (1196, [0, 5, 3, 1, 7, 4]), (86, [1, 4, 0, 6, 3, 7]), (86, [1, 5, 3, 7, 0, 6]), (1185, [0, 4, 5, 7, 6, 1]), (1196, [3, 4, 0, 2, 6, 5]), (1196, [0, 5, 3, 2, 7, 4]), (86, [2, 4, 0, 6, 3, 7]), (86, [2, 5, 3, 7, 0, 6]), (1185, [0, 4, 5, 7, 6, 2]), (1108, [4, 5, 3, 7, 0, 6]), (1100, [3, 4, 6, 1, 2, 5]), (77, [3, 5, 7, 1, 2, 4]), (76, [3, 4, 6, 1, 2, 7]), (77, [3, 5, 7, 1, 2, 6]), (12, [4, 5, 7, 6, 1, 2]), (1185, [3, 5, 4, 6, 7, 1]), (1185, [3, 5, 4, 6, 7, 2])]
theorem tagsOK250_6 : checkFootprintTags B250 6 tags250_6 = true := by decide +kernel
theorem labelsOK250_6 : checkTagLabels models6 tags250_6 = true := by decide +kernel


theorem score250_0 : Erdos23Certificate89H8.block0 B250 = (3947430764153479680000000000000) := by decide +kernel


theorem score250_1 : fastTagged1 B250 tags250_4 + 0 = (-3297100174611484597207626741120) := by decide +kernel


theorem score250_2 : Erdos23Certificate89H8.independentPairScore B250 + (tg3 B250 tags250_6 + 0) = (0) := by decide +kernel


theorem score250_3 : fastTagged4 B250 tags250_4 + 0 = (-541859205329698451741416442880) := by decide +kernel


theorem score250_4 : taggedBlock4 B250 tags250_6 = (0) := by decide +kernel


theorem score250_5 : Erdos23Certificate89H8.block5 B250 = (-551508645988016640000000000000) := by decide +kernel


theorem score250_6 : taggedBlock6 B250 tags250_6 = (-12061598375492487330876880128000) := by decide +kernel


theorem score250_7 : taggedBlock7 B250 tags250_6 = (0) := by decide +kernel


theorem score250_8 : fastTagged15 B250 tags250_4 + 0 = (-14459809235709767070546623877120) := by decide +kernel


theorem score250_9 : taggedBlock9 B250 tags250_6 = (-668313904131498240000000000000) := by decide +kernel


theorem score250_10 : fastTagged21 B250 tags250_4 + 0 = (-10899851576324447715956442178560) := by decide +kernel


theorem score250_11 : taggedBlock11 B250 tags250_6 = (69595678540930376081289651840000) := by decide +kernel


theorem score250_12 : taggedBlock12 B250 tags250_6 = (7152144648579310883593483008000) := by decide +kernel


theorem score250_13 : memoGram29 B250 tags250_3 + 0 = (-4712737460670774946257513004800) := by
  have symm : Symmetric B250 := by
    change ∀ a b : Fin 8, B250 a b = B250 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B250 tags250_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B250 symm tags250_3 tagsOK250_3 labelsOK250_3,
    ← Erdos23Certificate89H8.coreBlock13 B250 symm]
  have same : B250 = Erdos23Enumeration.matrix 8 0x4082073 := packedMatrix_eq 8 0x4082073
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_250


theorem score250_14 : fusedGram30 B250 tags250_4 + 0 = (-4212936184925716628570869916160) := by decide +kernel


theorem score250_15 : fastTagged31 B250 tags250_4 + 0 = (-2472609976901637707441733888000) := by decide +kernel


theorem score250_16 : taggedBlock16 B250 tags250_6 = (-21491461164961116974819978496000) := by decide +kernel


theorem score250_17 : memoGram37 B250 tags250_3 + 0 = (-4229343252211384185014607609600) := by
  have symm : Symmetric B250 := by
    change ∀ a b : Fin 8, B250 a b = B250 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B250 tags250_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B250 symm tags250_3 tagsOK250_3 labelsOK250_3,
    ← Erdos23Certificate89H8.coreBlock17 B250 symm]
  have same : B250 = Erdos23Enumeration.matrix 8 0x4082073 := packedMatrix_eq 8 0x4082073
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_250


theorem score250_18 : taggedBlock18 B250 tags250_6 = (0) := by decide +kernel


theorem score250_19 : fastTagged43 B250 tags250_4 + 0 = (-10175985746180298157008813603840) := by decide +kernel


theorem score250_20 : taggedBlock20 B250 tags250_6 = (-1034577628159299840000000000000) := by decide +kernel


theorem score250_21 : memoGram48 B250 tags250_3 + 0 = (222431960024051345383108339200) := by
  have symm : Symmetric B250 := by
    change ∀ a b : Fin 8, B250 a b = B250 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B250 tags250_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B250 symm tags250_3 tagsOK250_3 labelsOK250_3,
    ← Erdos23Certificate89H8.coreBlock21 B250 symm]
  have same : B250 = Erdos23Enumeration.matrix 8 0x4082073 := packedMatrix_eq 8 0x4082073
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_250


theorem score250_22 : quadFast49 B250 tags250_2 + 0 = (-2713297633821312477231910464000) := by
  have symm : Symmetric B250 := by
    change ∀ a b : Fin 8, B250 a b = B250 b a
    decide +kernel
  rw [quadFast_eq49 B250 symm tags250_2 tagsOK250_2]
  change taggedBlock22 B250 tags250_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B250 symm tags250_2 tagsOK250_2 labelsOK250_2,
    ← Erdos23Certificate89H8.coreBlock22 B250 symm]
  have same : B250 = Erdos23Enumeration.matrix 8 0x4082073 := packedMatrix_eq 8 0x4082073
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_250


theorem score250_23 : taggedBlock23 B250 tags250_6 = (0) := by decide +kernel


theorem score250_24 : memoGram51 B250 tags250_2 + 0 = (-340850821368785661281796940800) := by
  have symm : Symmetric B250 := by
    change ∀ a b : Fin 8, B250 a b = B250 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B250 tags250_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B250 symm tags250_2 tagsOK250_2 labelsOK250_2,
    ← Erdos23Certificate89H8.coreBlock24 B250 symm]
  have same : B250 = Erdos23Enumeration.matrix 8 0x4082073 := packedMatrix_eq 8 0x4082073
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_250


theorem score250_25 : Erdos23Certificate89H8.block25 B250 = (10791811931668137216000000000000) := by decide +kernel


theorem score250_26 : taggedBlock26 B250 tags250_6 = (0) := by decide +kernel


theorem score250_27 : Erdos23Certificate89H8.compressedBlock27 B250 = (1996567734088730880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked250 : score (Erdos23Enumeration.matrix 8 0x4082073) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B250 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B250 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B250 x y = Erdos23Certificate89H8Core.B250 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B250 symmetric Erdos23Certificate89H8Core.tags250_2  Erdos23Certificate89H8Core.tags250_3  Erdos23Certificate89H8Core.tags250_4  Erdos23Certificate89H8Core.tags250_6
    Erdos23Certificate89H8Core.tagsOK250_2 Erdos23Certificate89H8Core.labelsOK250_2 Erdos23Certificate89H8Core.tagsOK250_3 Erdos23Certificate89H8Core.labelsOK250_3 Erdos23Certificate89H8Core.tagsOK250_4 Erdos23Certificate89H8Core.labelsOK250_4 Erdos23Certificate89H8Core.tagsOK250_6 Erdos23Certificate89H8Core.labelsOK250_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score250_0, Erdos23Certificate89H8Core.score250_1, Erdos23Certificate89H8Core.score250_2, Erdos23Certificate89H8Core.score250_3, Erdos23Certificate89H8Core.score250_4, Erdos23Certificate89H8Core.score250_5, Erdos23Certificate89H8Core.score250_6, Erdos23Certificate89H8Core.score250_7, Erdos23Certificate89H8Core.score250_8, Erdos23Certificate89H8Core.score250_9, Erdos23Certificate89H8Core.score250_10, Erdos23Certificate89H8Core.score250_11, Erdos23Certificate89H8Core.score250_12, Erdos23Certificate89H8Core.score250_13, Erdos23Certificate89H8Core.score250_14, Erdos23Certificate89H8Core.score250_15, Erdos23Certificate89H8Core.score250_16, Erdos23Certificate89H8Core.score250_17, Erdos23Certificate89H8Core.score250_18, Erdos23Certificate89H8Core.score250_19, Erdos23Certificate89H8Core.score250_20, Erdos23Certificate89H8Core.score250_21, Erdos23Certificate89H8Core.score250_22, Erdos23Certificate89H8Core.score250_23, Erdos23Certificate89H8Core.score250_24, Erdos23Certificate89H8Core.score250_25, Erdos23Certificate89H8Core.score250_26, Erdos23Certificate89H8Core.score250_27]
  decide +kernel

end Erdos23Certificate89H8
