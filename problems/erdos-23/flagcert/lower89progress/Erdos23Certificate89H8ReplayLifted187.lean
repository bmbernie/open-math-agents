import Erdos23Certificate89H7SmallLookup187
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B187 : Matrix 8 := fromRows 8 #[6, 169, 113, 82, 12, 6, 12, 2]

def tags187_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK187_2 : checkFootprintTags B187 2 tags187_2 = true := by decide +kernel
theorem labelsOK187_2 : checkTagLabels models2 tags187_2 = true := by decide +kernel

def tags187_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 7, 4]), (1, [1, 5, 6]), (3, [1, 5, 7]), (1, [1, 7, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK187_3 : checkFootprintTags B187 3 tags187_3 = true := by decide +kernel
theorem labelsOK187_3 : checkTagLabels models3 tags187_3 = true := by decide +kernel

def tags187_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 2, 6, 1]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (3, [1, 0, 7, 4]), (3, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (3, [1, 0, 7, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [2, 6, 3, 0]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (1, [3, 4, 0, 7]), (1, [3, 6, 0, 5]), (0, [0, 3, 5, 7]), (1, [3, 6, 0, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [3, 6, 2, 1]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (3, [2, 4, 6, 1]), (12, [1, 2, 4, 7]), (13, [2, 5, 1, 6]), (13, [1, 5, 2, 7]), (12, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (13, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (11, [1, 3, 5, 7]), (13, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (3, [1, 5, 7, 4]), (1, [1, 7, 4, 6]), (3, [1, 5, 7, 6]), (13, [2, 4, 3, 5]), (30, [2, 3, 4, 6]), (3, [4, 2, 3, 7]), (13, [2, 6, 3, 5]), (1, [2, 5, 3, 7]), (3, [6, 2, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (1, [3, 4, 5, 7]), (3, [3, 4, 6, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK187_4 : checkFootprintTags B187 4 tags187_4 = true := by decide +kernel
theorem labelsOK187_4 : checkTagLabels models4 tags187_4 = true := by decide +kernel

def tags187_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [2, 3, 1, 0, 4, 6]), (1260, [1, 2, 4, 3, 0, 7]), (3308, [1, 2, 6, 3, 0, 5]), (1118, [1, 2, 0, 5, 3, 7]), (1260, [1, 2, 6, 3, 0, 7]), (1118, [2, 1, 0, 5, 4, 6]), (1182, [1, 2, 0, 5, 4, 7]), (1110, [2, 1, 0, 7, 4, 6]), (1182, [1, 2, 0, 5, 6, 7]), (1109, [1, 3, 4, 6, 0, 5]), (1101, [1, 3, 4, 0, 5, 7]), (1109, [1, 3, 4, 6, 0, 7]), (1101, [1, 3, 6, 0, 5, 7]), (11, [1, 0, 5, 7, 4, 6]), (1118, [2, 3, 4, 6, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (94, [2, 3, 4, 6, 0, 7]), (77, [2, 6, 3, 0, 5, 7]), (75, [2, 0, 4, 5, 6, 7]), (3, [3, 4, 6, 0, 5, 7]), (3308, [2, 3, 1, 5, 4, 6]), (1260, [1, 2, 4, 3, 5, 7]), (3298, [3, 2, 1, 7, 4, 6]), (1260, [1, 2, 6, 3, 5, 7]), (1110, [2, 1, 5, 7, 4, 6]), (1109, [1, 3, 4, 6, 5, 7]), (94, [2, 3, 4, 6, 5, 7])]
theorem tagsOK187_6 : checkFootprintTags B187 6 tags187_6 = true := by decide +kernel
theorem labelsOK187_6 : checkTagLabels models6 tags187_6 = true := by decide +kernel


theorem score187_0 : Erdos23Certificate89H8.block0 B187 = (-21796682915108344320000000000000) := by decide +kernel


theorem score187_1 : fastTagged1 B187 tags187_4 + 0 = (1164792026412748131958219080960) := by decide +kernel


theorem score187_2 : Erdos23Certificate89H8.independentPairScore B187 + (tg3 B187 tags187_6 + 0) = (0) := by decide +kernel


theorem score187_3 : fastTagged4 B187 tags187_4 + 0 = (-113806447177080141729526585920) := by decide +kernel


theorem score187_4 : taggedBlock4 B187 tags187_6 = (0) := by decide +kernel


theorem score187_5 : Erdos23Certificate89H8.block5 B187 = (266245553235594240000000000000) := by decide +kernel


theorem score187_6 : taggedBlock6 B187 tags187_6 = (-31191963745572463680000000000000) := by decide +kernel


theorem score187_7 : taggedBlock7 B187 tags187_6 = (0) := by decide +kernel


theorem score187_8 : fastTagged15 B187 tags187_4 + 0 = (-17646558694569178813584236488320) := by decide +kernel


theorem score187_9 : taggedBlock9 B187 tags187_6 = (59228512682146758720000000000000) := by decide +kernel


theorem score187_10 : fastTagged21 B187 tags187_4 + 0 = (-9695899555775228249670550118400) := by decide +kernel


theorem score187_11 : taggedBlock11 B187 tags187_6 = (-5579700571731423767878765440000) := by decide +kernel


theorem score187_12 : taggedBlock12 B187 tags187_6 = (0) := by decide +kernel


theorem score187_13 : memoGram29 B187 tags187_3 + 0 = (-1325903674930822518911252611200) := by
  have symm : Symmetric B187 := by
    change ∀ a b : Fin 8, B187 a b = B187 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B187 tags187_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B187 symm tags187_3 tagsOK187_3 labelsOK187_3,
    ← Erdos23Certificate89H8.coreBlock13 B187 symm]
  have same : B187 = Erdos23Enumeration.matrix 8 0x461b13 := packedMatrix_eq 8 0x461b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_187


theorem score187_14 : fusedGram30 B187 tags187_4 + 0 = (-2415612112088789468570953628160) := by decide +kernel


theorem score187_15 : fastTagged31 B187 tags187_4 + 0 = (4059568102429672721138934647040) := by decide +kernel


theorem score187_16 : taggedBlock16 B187 tags187_6 = (4181129324604872640000000000000) := by decide +kernel


theorem score187_17 : memoGram37 B187 tags187_3 + 0 = (-17786876305523705878677301584000) := by
  have symm : Symmetric B187 := by
    change ∀ a b : Fin 8, B187 a b = B187 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B187 tags187_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B187 symm tags187_3 tagsOK187_3 labelsOK187_3,
    ← Erdos23Certificate89H8.coreBlock17 B187 symm]
  have same : B187 = Erdos23Enumeration.matrix 8 0x461b13 := packedMatrix_eq 8 0x461b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_187


theorem score187_18 : taggedBlock18 B187 tags187_6 = (-27431494764585579360000000000000) := by decide +kernel


theorem score187_19 : fastTagged43 B187 tags187_4 + 0 = (-4141735733753829626119188422400) := by decide +kernel


theorem score187_20 : taggedBlock20 B187 tags187_6 = (56809675352767962240000000000000) := by decide +kernel


theorem score187_21 : memoGram48 B187 tags187_3 + 0 = (7871961980539876633019649120000) := by
  have symm : Symmetric B187 := by
    change ∀ a b : Fin 8, B187 a b = B187 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B187 tags187_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B187 symm tags187_3 tagsOK187_3 labelsOK187_3,
    ← Erdos23Certificate89H8.coreBlock21 B187 symm]
  have same : B187 = Erdos23Enumeration.matrix 8 0x461b13 := packedMatrix_eq 8 0x461b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_187


theorem score187_22 : quadFast49 B187 tags187_2 + 0 = (2312846517866847022465663104000) := by
  have symm : Symmetric B187 := by
    change ∀ a b : Fin 8, B187 a b = B187 b a
    decide +kernel
  rw [quadFast_eq49 B187 symm tags187_2 tagsOK187_2]
  change taggedBlock22 B187 tags187_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B187 symm tags187_2 tagsOK187_2 labelsOK187_2,
    ← Erdos23Certificate89H8.coreBlock22 B187 symm]
  have same : B187 = Erdos23Enumeration.matrix 8 0x461b13 := packedMatrix_eq 8 0x461b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_187


theorem score187_23 : taggedBlock23 B187 tags187_6 = (-2697321021470127360000000000000) := by decide +kernel


theorem score187_24 : memoGram51 B187 tags187_2 + 0 = (-205312347761033587428304473600) := by
  have symm : Symmetric B187 := by
    change ∀ a b : Fin 8, B187 a b = B187 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B187 tags187_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B187 symm tags187_2 tagsOK187_2 labelsOK187_2,
    ← Erdos23Certificate89H8.coreBlock24 B187 symm]
  have same : B187 = Erdos23Enumeration.matrix 8 0x461b13 := packedMatrix_eq 8 0x461b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_187


theorem score187_25 : Erdos23Certificate89H8.block25 B187 = (-6727693301590415616000000000000) := by decide +kernel


theorem score187_26 : taggedBlock26 B187 tags187_6 = (0) := by decide +kernel


theorem score187_27 : Erdos23Certificate89H8.compressedBlock27 B187 = (12750321108279363840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked187 : score (Erdos23Enumeration.matrix 8 0x461b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B187 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B187 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B187 x y = Erdos23Certificate89H8Core.B187 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B187 symmetric Erdos23Certificate89H8Core.tags187_2  Erdos23Certificate89H8Core.tags187_3  Erdos23Certificate89H8Core.tags187_4  Erdos23Certificate89H8Core.tags187_6
    Erdos23Certificate89H8Core.tagsOK187_2 Erdos23Certificate89H8Core.labelsOK187_2 Erdos23Certificate89H8Core.tagsOK187_3 Erdos23Certificate89H8Core.labelsOK187_3 Erdos23Certificate89H8Core.tagsOK187_4 Erdos23Certificate89H8Core.labelsOK187_4 Erdos23Certificate89H8Core.tagsOK187_6 Erdos23Certificate89H8Core.labelsOK187_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score187_0, Erdos23Certificate89H8Core.score187_1, Erdos23Certificate89H8Core.score187_2, Erdos23Certificate89H8Core.score187_3, Erdos23Certificate89H8Core.score187_4, Erdos23Certificate89H8Core.score187_5, Erdos23Certificate89H8Core.score187_6, Erdos23Certificate89H8Core.score187_7, Erdos23Certificate89H8Core.score187_8, Erdos23Certificate89H8Core.score187_9, Erdos23Certificate89H8Core.score187_10, Erdos23Certificate89H8Core.score187_11, Erdos23Certificate89H8Core.score187_12, Erdos23Certificate89H8Core.score187_13, Erdos23Certificate89H8Core.score187_14, Erdos23Certificate89H8Core.score187_15, Erdos23Certificate89H8Core.score187_16, Erdos23Certificate89H8Core.score187_17, Erdos23Certificate89H8Core.score187_18, Erdos23Certificate89H8Core.score187_19, Erdos23Certificate89H8Core.score187_20, Erdos23Certificate89H8Core.score187_21, Erdos23Certificate89H8Core.score187_22, Erdos23Certificate89H8Core.score187_23, Erdos23Certificate89H8Core.score187_24, Erdos23Certificate89H8Core.score187_25, Erdos23Certificate89H8Core.score187_26, Erdos23Certificate89H8Core.score187_27]
  decide +kernel

end Erdos23Certificate89H8
