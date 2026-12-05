import Erdos23Certificate89H7SmallLookup112
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B112 : Matrix 8 := fromRows 8 #[6, 9, 17, 18, 12, 64, 32, 0]

def tags112_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK112_2 : checkFootprintTags B112 2 tags112_2 = true := by decide +kernel
theorem labelsOK112_2 : checkTagLabels models2 tags112_2 = true := by decide +kernel

def tags112_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK112_3 : checkFootprintTags B112 3 tags112_3 = true := by decide +kernel
theorem labelsOK112_3 : checkTagLabels models3 tags112_3 = true := by decide +kernel

def tags112_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (12, [0, 5, 6, 1]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [5, 6, 0, 3]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [5, 6, 0, 4]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (1, [5, 6, 0, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [5, 6, 1, 4]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (1, [5, 6, 1, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK112_4 : checkFootprintTags B112 4 tags112_4 = true := by decide +kernel
theorem labelsOK112_4 : checkTagLabels models4 tags112_4 = true := by decide +kernel

def tags112_6 : List (RootTag 8) := [(236, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1185, [0, 1, 5, 6, 3, 2]), (13, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (1185, [0, 2, 5, 6, 4, 1]), (13, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (76, [0, 5, 6, 1, 2, 7]), (1185, [1, 3, 5, 6, 4, 0]), (13, [1, 3, 4, 0, 5, 7]), (13, [1, 3, 4, 0, 6, 7]), (76, [1, 5, 6, 0, 3, 7]), (12, [0, 5, 6, 1, 4, 7]), (1185, [2, 4, 5, 6, 3, 0]), (13, [2, 4, 3, 0, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (12, [0, 5, 6, 2, 3, 7]), (76, [2, 5, 6, 0, 4, 7]), (12, [3, 5, 6, 4, 0, 7]), (1185, [3, 4, 5, 6, 2, 1]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (12, [1, 5, 6, 3, 2, 7]), (12, [2, 5, 6, 4, 1, 7]), (76, [3, 5, 6, 1, 4, 7]), (76, [4, 5, 6, 2, 3, 7])]
theorem tagsOK112_6 : checkFootprintTags B112 6 tags112_6 = true := by decide +kernel
theorem labelsOK112_6 : checkTagLabels models6 tags112_6 = true := by decide +kernel


theorem score112_0 : Erdos23Certificate89H8.block0 B112 = (29691544443415303680000000000000) := by decide +kernel


theorem score112_1 : fastTagged1 B112 tags112_4 + 0 = (26226393814565780715928951056000) := by decide +kernel


theorem score112_2 : Erdos23Certificate89H8.independentPairScore B112 + (tg3 B112 tags112_6 + 0) = (0) := by decide +kernel


theorem score112_3 : fastTagged4 B112 tags112_4 + 0 = (3426253964071259576200731139200) := by decide +kernel


theorem score112_4 : taggedBlock4 B112 tags112_6 = (0) := by decide +kernel


theorem score112_5 : Erdos23Certificate89H8.block5 B112 = (0) := by decide +kernel


theorem score112_6 : taggedBlock6 B112 tags112_6 = (-68087651870495620571952522240000) := by decide +kernel


theorem score112_7 : taggedBlock7 B112 tags112_6 = (0) := by decide +kernel


theorem score112_8 : fastTagged15 B112 tags112_4 + 0 = (0) := by decide +kernel


theorem score112_9 : taggedBlock9 B112 tags112_6 = (-4600307591454960000000000000000) := by decide +kernel


theorem score112_10 : fastTagged21 B112 tags112_4 + 0 = (-25572103519206546195472035072000) := by decide +kernel


theorem score112_11 : taggedBlock11 B112 tags112_6 = (0) := by decide +kernel


theorem score112_12 : taggedBlock12 B112 tags112_6 = (0) := by decide +kernel


theorem score112_13 : memoGram29 B112 tags112_3 + 0 = (-7239457404152168236510924224000) := by
  have symm : Symmetric B112 := by
    change ∀ a b : Fin 8, B112 a b = B112 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B112 tags112_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B112 symm tags112_3 tagsOK112_3 labelsOK112_3,
    ← Erdos23Certificate89H8.coreBlock13 B112 symm]
  have same : B112 = Erdos23Enumeration.matrix 8 0x100313 := packedMatrix_eq 8 0x100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_112


theorem score112_14 : fusedGram30 B112 tags112_4 + 0 = (20373022554820166609585634873600) := by decide +kernel


theorem score112_15 : fastTagged31 B112 tags112_4 + 0 = (0) := by decide +kernel


theorem score112_16 : taggedBlock16 B112 tags112_6 = (150753033583760361600000000000000) := by decide +kernel


theorem score112_17 : memoGram37 B112 tags112_3 + 0 = (-15853631447856916114686719280000) := by
  have symm : Symmetric B112 := by
    change ∀ a b : Fin 8, B112 a b = B112 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B112 tags112_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B112 symm tags112_3 tagsOK112_3 labelsOK112_3,
    ← Erdos23Certificate89H8.coreBlock17 B112 symm]
  have same : B112 = Erdos23Enumeration.matrix 8 0x100313 := packedMatrix_eq 8 0x100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_112


theorem score112_18 : taggedBlock18 B112 tags112_6 = (0) := by decide +kernel


theorem score112_19 : fastTagged43 B112 tags112_4 + 0 = (-90633110767521181007528930457600) := by decide +kernel


theorem score112_20 : taggedBlock20 B112 tags112_6 = (0) := by decide +kernel


theorem score112_21 : memoGram48 B112 tags112_3 + 0 = (-6398859896063908237666259712000) := by
  have symm : Symmetric B112 := by
    change ∀ a b : Fin 8, B112 a b = B112 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B112 tags112_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B112 symm tags112_3 tagsOK112_3 labelsOK112_3,
    ← Erdos23Certificate89H8.coreBlock21 B112 symm]
  have same : B112 = Erdos23Enumeration.matrix 8 0x100313 := packedMatrix_eq 8 0x100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_112


theorem score112_22 : quadFast49 B112 tags112_2 + 0 = (3934841706346669127196042240000) := by
  have symm : Symmetric B112 := by
    change ∀ a b : Fin 8, B112 a b = B112 b a
    decide +kernel
  rw [quadFast_eq49 B112 symm tags112_2 tagsOK112_2]
  change taggedBlock22 B112 tags112_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B112 symm tags112_2 tagsOK112_2 labelsOK112_2,
    ← Erdos23Certificate89H8.coreBlock22 B112 symm]
  have same : B112 = Erdos23Enumeration.matrix 8 0x100313 := packedMatrix_eq 8 0x100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_112


theorem score112_23 : taggedBlock23 B112 tags112_6 = (0) := by decide +kernel


theorem score112_24 : memoGram51 B112 tags112_2 + 0 = (-3912266030531927539011289056000) := by
  have symm : Symmetric B112 := by
    change ∀ a b : Fin 8, B112 a b = B112 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B112 tags112_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B112 symm tags112_2 tagsOK112_2 labelsOK112_2,
    ← Erdos23Certificate89H8.coreBlock24 B112 symm]
  have same : B112 = Erdos23Enumeration.matrix 8 0x100313 := packedMatrix_eq 8 0x100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_112


theorem score112_25 : Erdos23Certificate89H8.block25 B112 = (-14205984626851395840000000000000) := by decide +kernel


theorem score112_26 : taggedBlock26 B112 tags112_6 = (0) := by decide +kernel


theorem score112_27 : Erdos23Certificate89H8.compressedBlock27 B112 = (1981228484108079360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked112 : score (Erdos23Enumeration.matrix 8 0x100313) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B112 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B112 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B112 x y = Erdos23Certificate89H8Core.B112 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B112 symmetric Erdos23Certificate89H8Core.tags112_2  Erdos23Certificate89H8Core.tags112_3  Erdos23Certificate89H8Core.tags112_4  Erdos23Certificate89H8Core.tags112_6
    Erdos23Certificate89H8Core.tagsOK112_2 Erdos23Certificate89H8Core.labelsOK112_2 Erdos23Certificate89H8Core.tagsOK112_3 Erdos23Certificate89H8Core.labelsOK112_3 Erdos23Certificate89H8Core.tagsOK112_4 Erdos23Certificate89H8Core.labelsOK112_4 Erdos23Certificate89H8Core.tagsOK112_6 Erdos23Certificate89H8Core.labelsOK112_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score112_0, Erdos23Certificate89H8Core.score112_1, Erdos23Certificate89H8Core.score112_2, Erdos23Certificate89H8Core.score112_3, Erdos23Certificate89H8Core.score112_4, Erdos23Certificate89H8Core.score112_5, Erdos23Certificate89H8Core.score112_6, Erdos23Certificate89H8Core.score112_7, Erdos23Certificate89H8Core.score112_8, Erdos23Certificate89H8Core.score112_9, Erdos23Certificate89H8Core.score112_10, Erdos23Certificate89H8Core.score112_11, Erdos23Certificate89H8Core.score112_12, Erdos23Certificate89H8Core.score112_13, Erdos23Certificate89H8Core.score112_14, Erdos23Certificate89H8Core.score112_15, Erdos23Certificate89H8Core.score112_16, Erdos23Certificate89H8Core.score112_17, Erdos23Certificate89H8Core.score112_18, Erdos23Certificate89H8Core.score112_19, Erdos23Certificate89H8Core.score112_20, Erdos23Certificate89H8Core.score112_21, Erdos23Certificate89H8Core.score112_22, Erdos23Certificate89H8Core.score112_23, Erdos23Certificate89H8Core.score112_24, Erdos23Certificate89H8Core.score112_25, Erdos23Certificate89H8Core.score112_26, Erdos23Certificate89H8Core.score112_27]
  decide +kernel

end Erdos23Certificate89H8
