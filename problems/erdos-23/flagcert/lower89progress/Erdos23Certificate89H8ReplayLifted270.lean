import Erdos23Certificate89H7SmallLookup270
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B270 : Matrix 8 := fromRows 8 #[22, 41, 73, 134, 33, 18, 4, 8]

def tags270_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK270_2 : checkFootprintTags B270 2 tags270_2 = true := by decide +kernel
theorem labelsOK270_2 : checkTagLabels models2 tags270_2 = true := by decide +kernel

def tags270_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [4, 0, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [5, 1, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (1, [4, 5, 2]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK270_3 : checkFootprintTags B270 3 tags270_3 = true := by decide +kernel
theorem labelsOK270_3 : checkTagLabels models3 tags270_3 = true := by decide +kernel

def tags270_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 5, 1, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 4, 5, 2]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [4, 0, 5, 3]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (1, [3, 7, 0, 6]), (3, [4, 0, 5, 6]), (3, [4, 0, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (11, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (13, [1, 5, 4, 3]), (1, [1, 3, 4, 6]), (3, [3, 1, 7, 4]), (3, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (3, [3, 1, 7, 6]), (3, [5, 1, 4, 6]), (3, [5, 1, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (12, [2, 4, 5, 3]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (13, [2, 3, 7, 6]), (12, [2, 4, 5, 6]), (1, [4, 5, 2, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (1, [4, 5, 3, 6]), (12, [3, 4, 5, 7]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (1, [4, 5, 6, 7])]
theorem tagsOK270_4 : checkFootprintTags B270 4 tags270_4 = true := by decide +kernel
theorem labelsOK270_4 : checkTagLabels models4 tags270_4 = true := by decide +kernel

def tags270_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (1197, [0, 2, 3, 1, 6, 4]), (1182, [0, 3, 1, 2, 7, 4]), (1182, [1, 2, 0, 3, 6, 5]), (1197, [1, 3, 2, 0, 7, 5]), (1197, [2, 3, 1, 0, 7, 6]), (3298, [0, 5, 2, 6, 1, 4]), (94, [0, 5, 1, 4, 2, 7]), (77, [0, 2, 6, 1, 4, 7]), (86, [1, 2, 0, 6, 5, 7]), (94, [1, 4, 0, 5, 3, 6]), (3298, [1, 4, 3, 7, 0, 5]), (86, [0, 3, 1, 7, 4, 6]), (77, [1, 3, 7, 0, 5, 6]), (30, [0, 5, 1, 4, 6, 7]), (1110, [2, 4, 0, 5, 3, 6]), (1196, [3, 4, 0, 2, 5, 7]), (1187, [2, 0, 3, 7, 4, 6]), (77, [2, 3, 7, 0, 6, 5]), (86, [2, 4, 0, 5, 6, 7]), (76, [4, 3, 7, 0, 5, 6]), (1196, [2, 5, 1, 3, 4, 6]), (1110, [3, 5, 1, 4, 2, 7]), (77, [3, 2, 6, 1, 7, 4]), (1187, [3, 1, 2, 6, 5, 7]), (76, [5, 2, 6, 1, 4, 7]), (86, [3, 5, 1, 4, 7, 6]), (1185, [2, 3, 4, 5, 7, 6])]
theorem tagsOK270_6 : checkFootprintTags B270 6 tags270_6 = true := by decide +kernel
theorem labelsOK270_6 : checkTagLabels models6 tags270_6 = true := by decide +kernel


theorem score270_0 : Erdos23Certificate89H8.block0 B270 = (-8924626075477432320000000000000) := by decide +kernel


theorem score270_1 : fastTagged1 B270 tags270_4 + 0 = (-3025734446265281282177538520320) := by decide +kernel


theorem score270_2 : Erdos23Certificate89H8.independentPairScore B270 + (tg3 B270 tags270_6 + 0) = (0) := by decide +kernel


theorem score270_3 : fastTagged4 B270 tags270_4 + 0 = (391650886921992308682903881280) := by decide +kernel


theorem score270_4 : taggedBlock4 B270 tags270_6 = (0) := by decide +kernel


theorem score270_5 : Erdos23Certificate89H8.block5 B270 = (-266245553235594240000000000000) := by decide +kernel


theorem score270_6 : taggedBlock6 B270 tags270_6 = (-12891765371530440335140214784000) := by decide +kernel


theorem score270_7 : taggedBlock7 B270 tags270_6 = (0) := by decide +kernel


theorem score270_8 : fastTagged15 B270 tags270_4 + 0 = (-37962605945584464670067351040) := by decide +kernel


theorem score270_9 : taggedBlock9 B270 tags270_6 = (7531679350034199360000000000000) := by decide +kernel


theorem score270_10 : fastTagged21 B270 tags270_4 + 0 = (87667612402456564457704623360) := by decide +kernel


theorem score270_11 : taggedBlock11 B270 tags270_6 = (35618157876489301575750169728000) := by decide +kernel


theorem score270_12 : taggedBlock12 B270 tags270_6 = (1421478775313484941005533504000) := by decide +kernel


theorem score270_13 : memoGram29 B270 tags270_3 + 0 = (1371957649678813972347685728000) := by
  have symm : Symmetric B270 := by
    change ∀ a b : Fin 8, B270 a b = B270 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B270 tags270_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B270 symm tags270_3 tagsOK270_3 labelsOK270_3,
    ← Erdos23Certificate89H8.coreBlock13 B270 symm]
  have same : B270 = Erdos23Enumeration.matrix 8 0x1024873 := packedMatrix_eq 8 0x1024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_270


theorem score270_14 : fusedGram30 B270 tags270_4 + 0 = (-8556840400108928225878024220160) := by decide +kernel


theorem score270_15 : fastTagged31 B270 tags270_4 + 0 = (5000687349697677496230594647040) := by decide +kernel


theorem score270_16 : taggedBlock16 B270 tags270_6 = (-3413332172275960069588223232000) := by decide +kernel


theorem score270_17 : memoGram37 B270 tags270_3 + 0 = (2934866253108307823185216089600) := by
  have symm : Symmetric B270 := by
    change ∀ a b : Fin 8, B270 a b = B270 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B270 tags270_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B270 symm tags270_3 tagsOK270_3 labelsOK270_3,
    ← Erdos23Certificate89H8.coreBlock17 B270 symm]
  have same : B270 = Erdos23Enumeration.matrix 8 0x1024873 := packedMatrix_eq 8 0x1024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_270


theorem score270_18 : taggedBlock18 B270 tags270_6 = (799411664967410880000000000000) := by decide +kernel


theorem score270_19 : fastTagged43 B270 tags270_4 + 0 = (764335780819040511543011235840) := by decide +kernel


theorem score270_20 : taggedBlock20 B270 tags270_6 = (-21101955761647918080000000000000) := by decide +kernel


theorem score270_21 : memoGram48 B270 tags270_3 + 0 = (-628573199428922396182749600000) := by
  have symm : Symmetric B270 := by
    change ∀ a b : Fin 8, B270 a b = B270 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B270 tags270_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B270 symm tags270_3 tagsOK270_3 labelsOK270_3,
    ← Erdos23Certificate89H8.coreBlock21 B270 symm]
  have same : B270 = Erdos23Enumeration.matrix 8 0x1024873 := packedMatrix_eq 8 0x1024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_270


theorem score270_22 : quadFast49 B270 tags270_2 + 0 = (-1331806106507632891791296256000) := by
  have symm : Symmetric B270 := by
    change ∀ a b : Fin 8, B270 a b = B270 b a
    decide +kernel
  rw [quadFast_eq49 B270 symm tags270_2 tagsOK270_2]
  change taggedBlock22 B270 tags270_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B270 symm tags270_2 tagsOK270_2 labelsOK270_2,
    ← Erdos23Certificate89H8.coreBlock22 B270 symm]
  have same : B270 = Erdos23Enumeration.matrix 8 0x1024873 := packedMatrix_eq 8 0x1024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_270


theorem score270_23 : taggedBlock23 B270 tags270_6 = (0) := by decide +kernel


theorem score270_24 : memoGram51 B270 tags270_2 + 0 = (2513390344068994373994045235200) := by
  have symm : Symmetric B270 := by
    change ∀ a b : Fin 8, B270 a b = B270 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B270 tags270_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B270 symm tags270_2 tagsOK270_2 labelsOK270_2,
    ← Erdos23Certificate89H8.coreBlock24 B270 symm]
  have same : B270 = Erdos23Enumeration.matrix 8 0x1024873 := packedMatrix_eq 8 0x1024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_270


theorem score270_25 : Erdos23Certificate89H8.block25 B270 = (2650818050355315456000000000000) := by decide +kernel


theorem score270_26 : taggedBlock26 B270 tags270_6 = (0) := by decide +kernel


theorem score270_27 : Erdos23Certificate89H8.compressedBlock27 B270 = (-993216436247185920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked270 : score (Erdos23Enumeration.matrix 8 0x1024873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B270 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B270 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B270 x y = Erdos23Certificate89H8Core.B270 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B270 symmetric Erdos23Certificate89H8Core.tags270_2  Erdos23Certificate89H8Core.tags270_3  Erdos23Certificate89H8Core.tags270_4  Erdos23Certificate89H8Core.tags270_6
    Erdos23Certificate89H8Core.tagsOK270_2 Erdos23Certificate89H8Core.labelsOK270_2 Erdos23Certificate89H8Core.tagsOK270_3 Erdos23Certificate89H8Core.labelsOK270_3 Erdos23Certificate89H8Core.tagsOK270_4 Erdos23Certificate89H8Core.labelsOK270_4 Erdos23Certificate89H8Core.tagsOK270_6 Erdos23Certificate89H8Core.labelsOK270_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score270_0, Erdos23Certificate89H8Core.score270_1, Erdos23Certificate89H8Core.score270_2, Erdos23Certificate89H8Core.score270_3, Erdos23Certificate89H8Core.score270_4, Erdos23Certificate89H8Core.score270_5, Erdos23Certificate89H8Core.score270_6, Erdos23Certificate89H8Core.score270_7, Erdos23Certificate89H8Core.score270_8, Erdos23Certificate89H8Core.score270_9, Erdos23Certificate89H8Core.score270_10, Erdos23Certificate89H8Core.score270_11, Erdos23Certificate89H8Core.score270_12, Erdos23Certificate89H8Core.score270_13, Erdos23Certificate89H8Core.score270_14, Erdos23Certificate89H8Core.score270_15, Erdos23Certificate89H8Core.score270_16, Erdos23Certificate89H8Core.score270_17, Erdos23Certificate89H8Core.score270_18, Erdos23Certificate89H8Core.score270_19, Erdos23Certificate89H8Core.score270_20, Erdos23Certificate89H8Core.score270_21, Erdos23Certificate89H8Core.score270_22, Erdos23Certificate89H8Core.score270_23, Erdos23Certificate89H8Core.score270_24, Erdos23Certificate89H8Core.score270_25, Erdos23Certificate89H8Core.score270_26, Erdos23Certificate89H8Core.score270_27]
  decide +kernel

end Erdos23Certificate89H8
