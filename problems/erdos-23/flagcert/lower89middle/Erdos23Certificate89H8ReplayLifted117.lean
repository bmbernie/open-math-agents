import Erdos23Certificate89H7SmallLookup117
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B117 : Matrix 8 := fromRows 8 #[230, 9, 17, 18, 12, 1, 1, 1]

def tags117_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK117_2 : checkFootprintTags B117 2 tags117_2 = true := by decide +kernel
theorem labelsOK117_2 : checkTagLabels models2 tags117_2 = true := by decide +kernel

def tags117_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (1, [0, 7, 3]), (1, [0, 5, 4]), (1, [0, 6, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK117_3 : checkFootprintTags B117 3 tags117_3 = true := by decide +kernel
theorem labelsOK117_3 : checkTagLabels models3 tags117_3 = true := by decide +kernel

def tags117_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (3, [0, 2, 7, 3]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (12, [0, 3, 4, 7]), (3, [0, 5, 6, 3]), (3, [0, 5, 7, 3]), (3, [0, 6, 7, 3]), (3, [0, 5, 6, 4]), (3, [0, 5, 7, 4]), (3, [0, 6, 7, 4]), (11, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK117_4 : checkFootprintTags B117 4 tags117_4 = true := by decide +kernel
theorem labelsOK117_4 : checkTagLabels models4 tags117_4 = true := by decide +kernel

def tags117_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1101, [0, 1, 3, 2, 5, 6]), (1101, [0, 1, 3, 2, 5, 7]), (1101, [0, 1, 3, 2, 6, 7]), (1101, [0, 2, 4, 1, 5, 6]), (1101, [0, 2, 4, 1, 5, 7]), (1101, [0, 2, 4, 1, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (1110, [0, 3, 1, 4, 5, 6]), (1110, [0, 3, 1, 4, 5, 7]), (1110, [0, 3, 1, 4, 6, 7]), (1101, [0, 1, 3, 5, 6, 7]), (75, [0, 1, 5, 6, 7, 4]), (1110, [0, 4, 2, 3, 5, 6]), (1110, [0, 4, 2, 3, 5, 7]), (1110, [0, 4, 2, 3, 6, 7]), (75, [0, 2, 5, 6, 7, 3]), (1101, [0, 2, 4, 5, 6, 7]), (1100, [0, 3, 4, 5, 6, 7]), (13, [3, 4, 2, 1, 5, 6]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (3, [3, 1, 4, 5, 6, 7]), (3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK117_6 : checkFootprintTags B117 6 tags117_6 = true := by decide +kernel
theorem labelsOK117_6 : checkTagLabels models6 tags117_6 = true := by decide +kernel


theorem score117_0 : Erdos23Certificate89H8.block0 B117 = (3947430764153479680000000000000) := by decide +kernel


theorem score117_1 : fastTagged1 B117 tags117_4 + 0 = (7478553219071379196161065483520) := by decide +kernel


theorem score117_2 : Erdos23Certificate89H8.independentPairScore B117 + (tg3 B117 tags117_6 + 0) = (0) := by decide +kernel


theorem score117_3 : fastTagged4 B117 tags117_4 + 0 = (-4782712922742672405240980895360) := by decide +kernel


theorem score117_4 : taggedBlock4 B117 tags117_6 = (0) := by decide +kernel


theorem score117_5 : Erdos23Certificate89H8.block5 B117 = (-294771862510836480000000000000) := by decide +kernel


theorem score117_6 : taggedBlock6 B117 tags117_6 = (-3446929037425104000000000000000) := by decide +kernel


theorem score117_7 : taggedBlock7 B117 tags117_6 = (0) := by decide +kernel


theorem score117_8 : fastTagged15 B117 tags117_4 + 0 = (0) := by decide +kernel


theorem score117_9 : taggedBlock9 B117 tags117_6 = (25107642414599088960000000000000) := by decide +kernel


theorem score117_10 : fastTagged21 B117 tags117_4 + 0 = (-12640167461475654224176676574720) := by decide +kernel


theorem score117_11 : taggedBlock11 B117 tags117_6 = (-51054521804542650240000000000000) := by decide +kernel


theorem score117_12 : taggedBlock12 B117 tags117_6 = (0) := by decide +kernel


theorem score117_13 : memoGram29 B117 tags117_3 + 0 = (11530762542959875730005696128000) := by
  have symm : Symmetric B117 := by
    change ∀ a b : Fin 8, B117 a b = B117 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B117 tags117_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B117 symm tags117_3 tagsOK117_3 labelsOK117_3,
    ← Erdos23Certificate89H8.coreBlock13 B117 symm]
  have same : B117 = Erdos23Enumeration.matrix 8 0x208713 := packedMatrix_eq 8 0x208713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_117


theorem score117_14 : fusedGram30 B117 tags117_4 + 0 = (-13453568326455840612588369000960) := by decide +kernel


theorem score117_15 : fastTagged31 B117 tags117_4 + 0 = (14357875038547459619364781478400) := by decide +kernel


theorem score117_16 : taggedBlock16 B117 tags117_6 = (1268812950569303062130444160000) := by decide +kernel


theorem score117_17 : memoGram37 B117 tags117_3 + 0 = (24554676854475675023836634006400) := by
  have symm : Symmetric B117 := by
    change ∀ a b : Fin 8, B117 a b = B117 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B117 tags117_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B117 symm tags117_3 tagsOK117_3 labelsOK117_3,
    ← Erdos23Certificate89H8.coreBlock17 B117 symm]
  have same : B117 = Erdos23Enumeration.matrix 8 0x208713 := packedMatrix_eq 8 0x208713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_117


theorem score117_18 : taggedBlock18 B117 tags117_6 = (-31072678576797543840000000000000) := by decide +kernel


theorem score117_19 : fastTagged43 B117 tags117_4 + 0 = (18610993589483926595560021493760) := by decide +kernel


theorem score117_20 : taggedBlock20 B117 tags117_6 = (-16223428610594916480000000000000) := by decide +kernel


theorem score117_21 : memoGram48 B117 tags117_3 + 0 = (4340300425398982761803811648000) := by
  have symm : Symmetric B117 := by
    change ∀ a b : Fin 8, B117 a b = B117 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B117 tags117_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B117 symm tags117_3 tagsOK117_3 labelsOK117_3,
    ← Erdos23Certificate89H8.coreBlock21 B117 symm]
  have same : B117 = Erdos23Enumeration.matrix 8 0x208713 := packedMatrix_eq 8 0x208713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_117


theorem score117_22 : quadFast49 B117 tags117_2 + 0 = (6695812237403315916584690688000) := by
  have symm : Symmetric B117 := by
    change ∀ a b : Fin 8, B117 a b = B117 b a
    decide +kernel
  rw [quadFast_eq49 B117 symm tags117_2 tagsOK117_2]
  change taggedBlock22 B117 tags117_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B117 symm tags117_2 tagsOK117_2 labelsOK117_2,
    ← Erdos23Certificate89H8.coreBlock22 B117 symm]
  have same : B117 = Erdos23Enumeration.matrix 8 0x208713 := packedMatrix_eq 8 0x208713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_117


theorem score117_23 : taggedBlock23 B117 tags117_6 = (0) := by decide +kernel


theorem score117_24 : memoGram51 B117 tags117_2 + 0 = (-6216344497016607445419910752000) := by
  have symm : Symmetric B117 := by
    change ∀ a b : Fin 8, B117 a b = B117 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B117 tags117_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B117 symm tags117_2 tagsOK117_2 labelsOK117_2,
    ← Erdos23Certificate89H8.coreBlock24 B117 symm]
  have same : B117 = Erdos23Enumeration.matrix 8 0x208713 := packedMatrix_eq 8 0x208713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_117


theorem score117_25 : Erdos23Certificate89H8.block25 B117 = (30583654874305327872000000000000) := by decide +kernel


theorem score117_26 : taggedBlock26 B117 tags117_6 = (-6675978115941361920000000000000) := by decide +kernel


theorem score117_27 : Erdos23Certificate89H8.compressedBlock27 B117 = (-2746889886044082240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked117 : score (Erdos23Enumeration.matrix 8 0x208713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B117 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B117 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B117 x y = Erdos23Certificate89H8Core.B117 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B117 symmetric Erdos23Certificate89H8Core.tags117_2  Erdos23Certificate89H8Core.tags117_3  Erdos23Certificate89H8Core.tags117_4  Erdos23Certificate89H8Core.tags117_6
    Erdos23Certificate89H8Core.tagsOK117_2 Erdos23Certificate89H8Core.labelsOK117_2 Erdos23Certificate89H8Core.tagsOK117_3 Erdos23Certificate89H8Core.labelsOK117_3 Erdos23Certificate89H8Core.tagsOK117_4 Erdos23Certificate89H8Core.labelsOK117_4 Erdos23Certificate89H8Core.tagsOK117_6 Erdos23Certificate89H8Core.labelsOK117_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score117_0, Erdos23Certificate89H8Core.score117_1, Erdos23Certificate89H8Core.score117_2, Erdos23Certificate89H8Core.score117_3, Erdos23Certificate89H8Core.score117_4, Erdos23Certificate89H8Core.score117_5, Erdos23Certificate89H8Core.score117_6, Erdos23Certificate89H8Core.score117_7, Erdos23Certificate89H8Core.score117_8, Erdos23Certificate89H8Core.score117_9, Erdos23Certificate89H8Core.score117_10, Erdos23Certificate89H8Core.score117_11, Erdos23Certificate89H8Core.score117_12, Erdos23Certificate89H8Core.score117_13, Erdos23Certificate89H8Core.score117_14, Erdos23Certificate89H8Core.score117_15, Erdos23Certificate89H8Core.score117_16, Erdos23Certificate89H8Core.score117_17, Erdos23Certificate89H8Core.score117_18, Erdos23Certificate89H8Core.score117_19, Erdos23Certificate89H8Core.score117_20, Erdos23Certificate89H8Core.score117_21, Erdos23Certificate89H8Core.score117_22, Erdos23Certificate89H8Core.score117_23, Erdos23Certificate89H8Core.score117_24, Erdos23Certificate89H8Core.score117_25, Erdos23Certificate89H8Core.score117_26, Erdos23Certificate89H8Core.score117_27]
  decide +kernel

end Erdos23Certificate89H8
