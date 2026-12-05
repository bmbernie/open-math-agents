import Erdos23Certificate89H7SmallLookup094
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B94 : Matrix 8 := fromRows 8 #[6, 201, 81, 34, 36, 24, 6, 2]

def tags94_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK94_2 : checkFootprintTags B94 2 tags94_2 = true := by decide +kernel
theorem labelsOK94_2 : checkTagLabels models2 tags94_2 = true := by decide +kernel

def tags94_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [1, 7, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (1, [1, 7, 4]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK94_3 : checkFootprintTags B94 3 tags94_3 = true := by decide +kernel
theorem labelsOK94_3 : checkTagLabels models3 tags94_3 = true := by decide +kernel

def tags94_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (3, [1, 0, 6, 5]), (3, [1, 0, 7, 5]), (11, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (3, [1, 3, 7, 2]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (12, [1, 2, 4, 7]), (3, [6, 1, 2, 5]), (1, [1, 7, 2, 5]), (13, [1, 6, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [1, 3, 7, 4]), (13, [1, 3, 5, 6]), (13, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (12, [1, 4, 5, 7]), (3, [1, 6, 7, 4]), (3, [1, 6, 7, 5]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (1, [3, 5, 2, 7]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK94_4 : checkFootprintTags B94 4 tags94_4 = true := by decide +kernel
theorem labelsOK94_4 : checkTagLabels models4 tags94_4 = true := by decide +kernel

def tags94_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1110, [1, 2, 0, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1187, [1, 0, 3, 5, 2, 7]), (1118, [1, 2, 0, 6, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1196, [1, 4, 2, 0, 5, 7]), (1182, [1, 2, 0, 6, 4, 7]), (94, [1, 2, 0, 6, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (1110, [1, 5, 3, 4, 0, 7]), (75, [1, 0, 3, 6, 7, 4]), (1101, [1, 3, 5, 0, 6, 7]), (1100, [1, 4, 5, 0, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (86, [2, 5, 4, 3, 0, 7]), (11, [2, 0, 4, 6, 3, 7]), (76, [2, 3, 5, 0, 6, 7]), (77, [2, 4, 5, 0, 6, 7]), (3, [5, 3, 4, 0, 6, 7]), (3440, [1, 2, 5, 4, 3, 6]), (1196, [1, 4, 5, 3, 2, 7]), (1110, [1, 2, 6, 4, 3, 7]), (1187, [1, 3, 6, 2, 5, 7]), (1196, [1, 4, 2, 6, 5, 7]), (1110, [1, 5, 3, 4, 6, 7]), (86, [2, 5, 4, 3, 6, 7])]
theorem tagsOK94_6 : checkFootprintTags B94 6 tags94_6 = true := by decide +kernel
theorem labelsOK94_6 : checkTagLabels models6 tags94_6 = true := by decide +kernel


theorem score94_0 : Erdos23Certificate89H8.block0 B94 = (-8924626075477432320000000000000) := by decide +kernel


theorem score94_1 : fastTagged1 B94 tags94_4 + 0 = (7329623331161997763505728908480) := by decide +kernel


theorem score94_2 : Erdos23Certificate89H8.independentPairScore B94 + (tg3 B94 tags94_6 + 0) = (0) := by decide +kernel


theorem score94_3 : fastTagged4 B94 tags94_4 + 0 = (803622243945962674402204284480) := by decide +kernel


theorem score94_4 : taggedBlock4 B94 tags94_6 = (0) := by decide +kernel


theorem score94_5 : Erdos23Certificate89H8.block5 B94 = (1174333065164138880000000000000) := by decide +kernel


theorem score94_6 : taggedBlock6 B94 tags94_6 = (-7056475646551974720000000000000) := by decide +kernel


theorem score94_7 : taggedBlock7 B94 tags94_6 = (7325372009625887403401358528000) := by decide +kernel


theorem score94_8 : fastTagged15 B94 tags94_4 + 0 = (-7593893555738921320326888971520) := by decide +kernel


theorem score94_9 : taggedBlock9 B94 tags94_6 = (2991447226775145600000000000000) := by decide +kernel


theorem score94_10 : fastTagged21 B94 tags94_4 + 0 = (-4190295439895129004412706469120) := by decide +kernel


theorem score94_11 : taggedBlock11 B94 tags94_6 = (-6562033866309060248104683072000) := by decide +kernel


theorem score94_12 : taggedBlock12 B94 tags94_6 = (6053161101332582332410993216000) := by decide +kernel


theorem score94_13 : memoGram29 B94 tags94_3 + 0 = (-7220198286509953234000235155200) := by
  have symm : Symmetric B94 := by
    change ∀ a b : Fin 8, B94 a b = B94 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B94 tags94_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B94 symm tags94_3 tagsOK94_3 labelsOK94_3,
    ← Erdos23Certificate89H8.coreBlock13 B94 symm]
  have same : B94 = Erdos23Enumeration.matrix 8 0x436113 := packedMatrix_eq 8 0x436113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_94


theorem score94_14 : fusedGram30 B94 tags94_4 + 0 = (-4751018783393331637880962744320) := by decide +kernel


theorem score94_15 : fastTagged31 B94 tags94_4 + 0 = (-2249764364298305634857511920640) := by decide +kernel


theorem score94_16 : taggedBlock16 B94 tags94_6 = (-6136601529654650860967367360000) := by decide +kernel


theorem score94_17 : memoGram37 B94 tags94_3 + 0 = (-7632757671061686266076595776000) := by
  have symm : Symmetric B94 := by
    change ∀ a b : Fin 8, B94 a b = B94 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B94 tags94_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B94 symm tags94_3 tagsOK94_3 labelsOK94_3,
    ← Erdos23Certificate89H8.coreBlock17 B94 symm]
  have same : B94 = Erdos23Enumeration.matrix 8 0x436113 := packedMatrix_eq 8 0x436113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_94


theorem score94_18 : taggedBlock18 B94 tags94_6 = (16622055902064357360000000000000) := by decide +kernel


theorem score94_19 : fastTagged43 B94 tags94_4 + 0 = (-715463767691165451948318362880) := by decide +kernel


theorem score94_20 : taggedBlock20 B94 tags94_6 = (13577906905864297920000000000000) := by decide +kernel


theorem score94_21 : memoGram48 B94 tags94_3 + 0 = (-949555275876848505956245123200) := by
  have symm : Symmetric B94 := by
    change ∀ a b : Fin 8, B94 a b = B94 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B94 tags94_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B94 symm tags94_3 tagsOK94_3 labelsOK94_3,
    ← Erdos23Certificate89H8.coreBlock21 B94 symm]
  have same : B94 = Erdos23Enumeration.matrix 8 0x436113 := packedMatrix_eq 8 0x436113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_94


theorem score94_22 : quadFast49 B94 tags94_2 + 0 = (-2156507465234567554507882176000) := by
  have symm : Symmetric B94 := by
    change ∀ a b : Fin 8, B94 a b = B94 b a
    decide +kernel
  rw [quadFast_eq49 B94 symm tags94_2 tagsOK94_2]
  change taggedBlock22 B94 tags94_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B94 symm tags94_2 tagsOK94_2 labelsOK94_2,
    ← Erdos23Certificate89H8.coreBlock22 B94 symm]
  have same : B94 = Erdos23Enumeration.matrix 8 0x436113 := packedMatrix_eq 8 0x436113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_94


theorem score94_23 : taggedBlock23 B94 tags94_6 = (5103039770348889600000000000000) := by decide +kernel


theorem score94_24 : memoGram51 B94 tags94_2 + 0 = (-2025786835311091899225259449600) := by
  have symm : Symmetric B94 := by
    change ∀ a b : Fin 8, B94 a b = B94 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B94 tags94_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B94 symm tags94_2 tagsOK94_2 labelsOK94_2,
    ← Erdos23Certificate89H8.coreBlock24 B94 symm]
  have same : B94 = Erdos23Enumeration.matrix 8 0x436113 := packedMatrix_eq 8 0x436113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_94


theorem score94_25 : Erdos23Certificate89H8.block25 B94 = (6491950159987264896000000000000) := by decide +kernel


theorem score94_26 : taggedBlock26 B94 tags94_6 = (0) := by decide +kernel


theorem score94_27 : Erdos23Certificate89H8.compressedBlock27 B94 = (568276167969417600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked94 : score (Erdos23Enumeration.matrix 8 0x436113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B94 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B94 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B94 x y = Erdos23Certificate89H8Core.B94 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B94 symmetric Erdos23Certificate89H8Core.tags94_2  Erdos23Certificate89H8Core.tags94_3  Erdos23Certificate89H8Core.tags94_4  Erdos23Certificate89H8Core.tags94_6
    Erdos23Certificate89H8Core.tagsOK94_2 Erdos23Certificate89H8Core.labelsOK94_2 Erdos23Certificate89H8Core.tagsOK94_3 Erdos23Certificate89H8Core.labelsOK94_3 Erdos23Certificate89H8Core.tagsOK94_4 Erdos23Certificate89H8Core.labelsOK94_4 Erdos23Certificate89H8Core.tagsOK94_6 Erdos23Certificate89H8Core.labelsOK94_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score94_0, Erdos23Certificate89H8Core.score94_1, Erdos23Certificate89H8Core.score94_2, Erdos23Certificate89H8Core.score94_3, Erdos23Certificate89H8Core.score94_4, Erdos23Certificate89H8Core.score94_5, Erdos23Certificate89H8Core.score94_6, Erdos23Certificate89H8Core.score94_7, Erdos23Certificate89H8Core.score94_8, Erdos23Certificate89H8Core.score94_9, Erdos23Certificate89H8Core.score94_10, Erdos23Certificate89H8Core.score94_11, Erdos23Certificate89H8Core.score94_12, Erdos23Certificate89H8Core.score94_13, Erdos23Certificate89H8Core.score94_14, Erdos23Certificate89H8Core.score94_15, Erdos23Certificate89H8Core.score94_16, Erdos23Certificate89H8Core.score94_17, Erdos23Certificate89H8Core.score94_18, Erdos23Certificate89H8Core.score94_19, Erdos23Certificate89H8Core.score94_20, Erdos23Certificate89H8Core.score94_21, Erdos23Certificate89H8Core.score94_22, Erdos23Certificate89H8Core.score94_23, Erdos23Certificate89H8Core.score94_24, Erdos23Certificate89H8Core.score94_25, Erdos23Certificate89H8Core.score94_26, Erdos23Certificate89H8Core.score94_27]
  decide +kernel

end Erdos23Certificate89H8
